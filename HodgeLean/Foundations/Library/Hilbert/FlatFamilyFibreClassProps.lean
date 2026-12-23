module

public import HodgeLean.Foundations.Library.Hilbert.RelativeFibreClassTransport
public import HodgeLean.Foundations.Library.Hilbert.RelativeFibreClassSupportedPullback
public import HodgeLean.Foundations.Library.Hilbert.RelativeFibreClassAssembly
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreCycleDefs
public import Other.AlgebraicGeometry.Cycle.ClassOnCycles
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.FundamentalClass
public import HodgeLean.RealDefs.Operations
public import HodgeLean.Foundations.SingularComparison
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
public import HodgeLean.Adapters.NormalConeB4Defs

/-! # Library units of P-d as named propositions (PD1, PD2, PD3, PD5)

Statements given as named `Prop`s so that `G34PDBridge` can take them as hypotheses:
- `PD1FibreGysinSmoothBase` (T1): the normalized class of a flat family over a smooth base
  restricts to the normalized class of a fibre;
- `PD2FlatFamilySupportedFibreClass` (T2): the restriction of the total supported class to a
  fibre, compared to sheaf cohomology, is the restricted Hilbert class of the fibre ideal;
- `PD3ComparisonEq`, `PD3ComparisonNatural`: the singular comparison used by the normalized-class
  lemmas agrees with the natural comparison, and is natural under homeomorphisms;
- `PD5RelativeHilbertClassTransport` (T3, bridge-first form with `hfibre` explicit): restricted
  Hilbert classes of the fibres transport along paths, given the cylinders.

Conventions: the ambient flat closed subscheme `K` is given by its ideal sheaf (`K.subschemeι`), so
the fibre ideal is `K.comap (fibre inclusion)`, the scheme-theoretic preimage.
`PD5RelativeHilbertClassTransport` combines the other statements; it is derived here
(`pd5_of_steps`) from the theorems. Assembly instrument: the propositions are hypotheses of the
bridge; nothing here asserts PD1–PD3.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps

/-- The complex points of a scheme over `ℂ`, with the analytic topology, as a `TopCat`. Source:
Serre, GAGA, Ann. Inst. Fourier 6 (1956), §2 (citation not checked against the text); upstream
`ComplexPoint`. -/
abbrev pts (X : Over (Spec (CommRingCat.of ℂ))) : TopCat.{0} := TopCat.of (ComplexPoint X)

/-- A homeomorphism of complex points as a morphism of `TopCat`.
Source: Mathlib `TopCat.ofHom`, `Homeomorph.continuous`. -/
abbrev homeoHom {X X' : Over (Spec (CommRingCat.of ℂ))} (f : ComplexPoint X ≃ₜ ComplexPoint X') :
    pts X ⟶ pts X' :=
  TopCat.ofHom ⟨f, f.continuous⟩

/-- The class of the retained codimension-`d` part of the subscheme of `J`, with its local
lengths: the library copy of `Top.restrictedHilbertClass` (same body).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, Lemma 6.1 (citation not checked against the text);
`codimensionFundamentalCycle`, `cycleComponentSheafClass`. -/
def slotClass (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsNoetherian X.left] (d : ℕ) (J : X.left.IdealSheafData) :
    HQ X (2 * d) :=
  cycleClassOnCyclesOfComponents (fun x hx ↦ AlgebraicGeometry.ComplexPoint.cycleComponentSheafClass X x hx)
    (codimensionFundamentalCycle J d)

/-- The singular-to-sheaf comparison of the normalized-class lemmas: the inverse of
`rationalCohomologyLinearEquivSingular`.
Source: upstream `ComplexPoint.rationalCohomologyLinearEquivSingularCohomology` at `2ead713`. -/
def comparisonSing (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (n : ℕ) : Cohomology ℚ (pts X) n ≃ₗ[ℚ] HQ X n :=
  (rationalCohomologyLinearEquivSingular X n).symm

/-- The continuous map of complex points of a morphism `g : X ⟶ Z` over `ℂ`.
Source: Serre, GAGA, §2 (citation not checked against the text); upstream `Point.continuousMap`. -/
def pointMap (X : Over (Spec (CommRingCat.of ℂ))) {Z : Scheme.{0}}
    (q : Z ⟶ Spec (CommRingCat.of ℂ)) (g : X.left ⟶ Z) (hg : g ≫ q = X.hom) :
    pts X ⟶ a3b4_an q :=
  TopCat.ofHom (Point.continuousMap (Over.homMk g hg : X ⟶ Over.mk q))

/-- **PD1 (T1): Gysin restriction over a smooth base.** For `h : Z ⟶ S` smooth over a smooth `S`, a
closed subscheme `K` flat over `S`, a normalized class `β` of its image cycle and a complex point
`s` of `S`, the restriction of `β` to the fibre `Z_s` is a normalized class of the image cycle of
the fibre `K_s` (the subscheme of `K.comap (pullback.fst h s)`). The fibre's finiteness instances
are taken as binders. This generalizes `a3b4a_hypersurfaceGysin` (base `𝔸¹`); Fulton, Intersection
Theory, 2nd ed., §10.1 and Example 19.2.1 (citation not checked against the text). -/
def PD1FibreGysinSmoothBase : Prop :=
  ∀ {Z S : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ)) [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS] (_hq : h ≫ qS = q)
    (K : Z.IdealSheafData) (_hflat : Flat (K.subschemeι ≫ h)) (c : ℕ)
    (_hc : ∀ ξ ∈ (a3b3_imageCycle K.subschemeι inferInstance).support,
      (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle K.subschemeι inferInstance))ᶜ) (2 * c))
    (_hβ : a3b4_IsCycleClass q (a3b3_imageCycle K.subschemeι inferInstance) c β)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (_hs : s ≫ qS = 𝟙 _)
    [IsNoetherian (pullback h s)] [LocallyOfFiniteType (pullback.fst h s ≫ q)]
    [QuasiCompact (pullback.fst h s ≫ q)] [IsSeparated (pullback.fst h s ≫ q)],
    ∃ hS, a3b4_IsCycleClass (pullback.fst h s ≫ q)
      (a3b3_imageCycle (K.comap (pullback.fst h s)).subschemeι inferInstance) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) (pullback.fst h s) rfl) _ _ hS) β)

/-- **PD2 (T2): supported fibre class of a flat family, in the consumer's terms.** Same ambient data
as PD1; for a smooth projective integral `X` with a scheme isomorphism `φ` onto the fibre `Z_s` over
`ℂ`, the total class `β`, pulled back along the complex points `j` of `X ≅ Z_s ⊂ Z`, with support
forgotten and compared to sheaf cohomology, is the restricted Hilbert class of the fibre ideal
`K.comap (φ ≫ fibre inclusion)` in codimension `c`. Source: Fulton, Intersection Theory, 2nd ed.,
Example 10.1.10 and §19.2 (citation not checked against the text). -/
def PD2FlatFamilySupportedFibreClass : Prop :=
  ∀ {Z S : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ)) [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS] (_hq : h ≫ qS = q)
    (K : Z.IdealSheafData) (_hflat : Flat (K.subschemeι ≫ h)) (c : ℕ)
    (_hc : ∀ ξ ∈ (a3b3_imageCycle K.subschemeι inferInstance).support,
      (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle K.subschemeι inferInstance))ᶜ) (2 * c))
    (_hβ : a3b4_IsCycleClass q (a3b3_imageCycle K.subschemeι inferInstance) c β)
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsNoetherian X.left]
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (_hs : s ≫ qS = 𝟙 _)
    (φ : X.left ≅ pullback h s) (hφ : (φ.hom ≫ pullback.fst h s) ≫ q = X.hom),
    comparisonSing X (2 * c)
        (forgetSupport ℚ (pts X)
          (pointMap X q (φ.hom ≫ pullback.fst h s) hφ ⁻¹'
            a3b4_cycleSupport q (a3b3_imageCycle K.subschemeι inferInstance)) (2 * c)
          (cohomologyWithSupportMap ℚ (2 * c) (pointMap X q (φ.hom ≫ pullback.fst h s) hφ)
            (a3b4_cycleSupport q (a3b3_imageCycle K.subschemeι inferInstance)) β)) =
      slotClass X c (K.comap (φ.hom ≫ pullback.fst h s))

/-- **PD3, first statement: the two comparisons agree.** On a smooth projective integral `X` (with
the local contractibility of `X(ℂ)` as a binder), the natural Bredon comparison
`RationalSheafComparison.comparison` is `comparisonSing`. Source: Bredon, Sheaf Theory, 2nd ed.,
III.1 (citation not checked against the text). -/
def PD3ComparisonEq : Prop :=
  ∀ (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ)
    (hX : ∀ (x : pts X) (U : TopologicalSpace.Opens (pts X)), x ∈ U →
      ∃ V : TopologicalSpace.Opens (pts X), x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (v : Cohomology ℚ (pts X) n),
    HodgeLean.Topology.RationalSheafComparison.comparison (pts X) hX n v = comparisonSing X n v

/-- **PD3, second statement: naturality under homeomorphisms of complex points.** For smooth
projective integral `X`, `X'` and a homeomorphism `f : X(ℂ) ≃ₜ X'(ℂ)` (not necessarily algebraic),
`comparisonSing` intertwines singular pullback and sheaf pullback along `f`. Source: Bredon, Sheaf
Theory, 2nd ed., III.1 (citation not checked against the text); `coefficient_comparison_square`. -/
def PD3ComparisonNatural : Prop :=
  ∀ (X X' : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    (f : ComplexPoint X ≃ₜ ComplexPoint X') (n : ℕ) (v : Cohomology ℚ (pts X') n),
    comparisonSing X n (cohomologyMap ℚ n (homeoHom f) v) =
      HodgeLean.Topology.RationalSheafComparison.sheafPullback (homeoHom f) n
        (comparisonSing X' n v)

/-- **PD5 (T3, bridge-first): transport of restricted Hilbert classes.** For a local system `L`
on `M`, a continuous `π : P → M`, smooth projective integral fibres `X m` marked by
`markH m : HQ (X m) (2k) ≃ L.fiber m`, slot ideals `J p` on `X (π p)`, an ambient space `T` with
a supported class `ct` whose fibre restrictions along `j p` are the slot classes (`hfibre`, the
output of PD2), and path cylinders `param γ` from `j p` to `j q ∘ e γ` compatible with the
singular marking `markH ∘ comparisonSing` (`hmark`), the marked slot classes transport along
every path.

Source: Hatcher, Algebraic Topology, Theorem 2.10 and §3.1 (citation not checked against the text).
-/
def PD5RelativeHilbertClassTransport : Prop :=
  ∀ {M P : Type} [TopologicalSpace M] [TopologicalSpace P] (L : d1_LocalSystem M) (π : P → M)
    (hπ : Continuous π) (X : M → Over (Spec (CommRingCat.of ℂ))) [∀ m, IsIntegral (X m).left]
    [∀ m, Smooth (X m).hom] [∀ m, IsProjective (X m).hom] [∀ m, IsNoetherian (X m).left]
    (k : ℕ) (markH : ∀ m, HQ (X m) (2 * k) ≃ₗ[ℚ] L.fiber m)
    (J : ∀ p, (X (π p)).left.IdealSheafData)
    (T : TopCat.{0}) (St : Set T) (ct : CohomologyWithSupport ℚ T St (2 * k))
    (j : ∀ p, pts (X (π p)) ⟶ T)
    (_hfibre : ∀ p, comparisonSing (X (π p)) (2 * k)
        (forgetSupport ℚ (pts (X (π p))) ((j p) ⁻¹' St) (2 * k)
          (cohomologyWithSupportMap ℚ (2 * k) (j p) St ct)) = slotClass (X (π p)) k (J p))
    (e : ∀ {p q : P}, Path p q → (pts (X (π q)) ⟶ pts (X (π p))))
    (param : ∀ {p q : P} (_ : Path p q), C(unitInterval × pts (X (π p)), T))
    (_hzero : ∀ {p q : P} (γ : Path p q) (x : pts (X (π p))), param γ (0, x) = j p x)
    (_hone : ∀ {p q : P} (γ : Path p q) (x : pts (X (π q))), param γ (1, e γ x) = j q x)
    (_hmark : ∀ {p q : P} (γ : Path p q) (v : Cohomology ℚ (pts (X (π p))) (2 * k)),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ))
          (markH (π p) (comparisonSing (X (π p)) (2 * k) v)) =
        markH (π q) (comparisonSing (X (π q)) (2 * k) (cohomologyMap ℚ (2 * k) (e γ) v))),
    ∀ {p q : P} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ))
          (markH (π p) (slotClass (X (π p)) k (J p))) =
        markH (π q) (slotClass (X (π q)) k (J q))

/-- The first projection of a fibre product of schemes over `ℂ` lies over `ℂ` through either
factor.
Source: Mathlib `CategoryTheory.Limits.pullback.condition`. -/
theorem pullbackFst_over {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) :
    pullback.fst f g ≫ f ≫ qS = pullback.snd f g ≫ g ≫ qS := by
  rw [← Category.assoc, pullback.condition, Category.assoc]

/-- **Complex points of a fibre product.** For morphisms `f : X ⟶ S`, `g : Y ⟶ S` of schemes over
`ℂ`, the complex points of `X ×_S Y` with the analytic topology are homeomorphic to the topological
fibre product `X(ℂ) ×_{S(ℂ)} Y(ℂ)`, compatibly with the two projections. The P-d bridge uses it at
`Z = A ×_M S` to build the path cylinders. Source: generalizes `complexPointProdHomeomorph`
(`HodgeLean/Foundations/ComplexPointGroup.lean`, the case `S = Spec ℂ`); upstream
`Point.analyticTopology` and `analyticTopology_eq_generateFrom` (HodgeConjecture
`Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean`; the affine case is evaluation of pure
tensors). -/
def ComplexPointsPullbackHomeomorph : Prop :=
  ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (qS : S ⟶ Spec (CommRingCat.of ℂ)),
    ∃ Ψ : ComplexPoint (Over.mk (pullback.snd f g ≫ g ≫ qS)) ≃ₜ
        {xy : ComplexPoint (Over.mk (f ≫ qS)) × ComplexPoint (Over.mk (g ≫ qS)) //
          Point.map (Over.homMk f rfl : Over.mk (f ≫ qS) ⟶ Over.mk qS) xy.1 =
            Point.map (Over.homMk g rfl : Over.mk (g ≫ qS) ⟶ Over.mk qS) xy.2},
      ∀ z, (Ψ z).1 =
        (Point.map (Over.homMk (pullback.fst f g) (pullbackFst_over f g qS) :
            Over.mk (pullback.snd f g ≫ g ≫ qS) ⟶ Over.mk (f ≫ qS)) z,
          Point.map (Over.homMk (pullback.snd f g) rfl :
            Over.mk (pullback.snd f g ≫ g ≫ qS) ⟶ Over.mk (g ≫ qS)) z)

/-- PD5 is wiring: steps c (`relativeFibreClass_pathPullback_of_supportedClass`), e
(`exists_pathCylinder_of_product_parametrization`) and b
(`relativeFibreClass_transport_of_pathPullback`) at the singular marking
`comparisonSing ≫ markH`. -/
theorem pd5_of_steps : PD5RelativeHilbertClassTransport := by
  intro M P _ _ L π hπ X _ _ _ _ k markH J T St ct j hfibre e param hzero hone hmark p q γ
  let mark : ∀ m, Cohomology ℚ (pts (X m)) (2 * k) ≃ₗ[ℚ] L.fiber m :=
    fun m ↦ (comparisonSing (X m) (2 * k)).trans (markH m)
  exact relativeFibreClass_transport_of_pathPullback L π hπ (fun m ↦ pts (X m)) (2 * k) mark
    (fun p ↦ markH (π p) (slotClass (X (π p)) k (J p)))
    (relativeFibreClass_pathPullback_of_supportedClass L π hπ (fun m ↦ pts (X m)) (2 * k) mark
      (fun p ↦ markH (π p) (slotClass (X (π p)) k (J p))) T St ct j
      (fun p ↦ congrArg (markH (π p)) (hfibre p))
      (exists_pathCylinder_of_product_parametrization L π hπ (fun m ↦ pts (X m)) (2 * k) mark T j
        e param hzero hone hmark)) γ

#print axioms pd5_of_steps

end HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps
