module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2W
public import HodgeLean.Foundations.Analytic.Analytification
public import Mathlib.Topology.Covering.Basic

/-! # A2-W, U4a and the steps of U4a and U4c (statements)

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (the moduli space over `ℂ` and its universal abelian
scheme) and §6 lem:locus l.354-360 (the family over `ℳ` and its pullback); checked against source.

- `g34HolomorphicThetaPoint_target`: carries the guard `3 ≤ n` (at `n = 0` no level-`0` object over `ℂ` exists,
  `no_polarisedAbelianScheme_level_zero` in `G34PaperModuliU4acChecks`, so without the guard the target fails at empty
  moduli).
- U4a's steps: `g34HolomorphicClassifyingMap_target` (U4a-1, the classifying map of the G34 fibres to a
  theta-type fine moduli `M` is holomorphic) and `forgetFrame_analyticCovering_target` (U4a-2, the forget-frame map
  `κ` is a surjective covering map on complex points along which holomorphy lifts). The body
  `g34HolomorphicThetaPoint_of_targets` (`G34PaperModuliU4acSteps`) obtains U4a from them, FLT's quasi-projective
  `M` and Mathlib's lifting criterion for covering maps over the simply connected `B`.
- U4c's steps: `comparisonLocallyConstant_of_transport_target` (U4c-1, one normalized trivializing transport
  with locally constant marked comparison gives `ComparisonLocallyConstant`). The U4c-2 target is in `G34PaperModuliU4acTarget`.
  U4c's own text names the glued family, so it is in `G34PaperModuliU4cDefs`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

namespace G34PaperModuliA2W

open G34HModFamilyIso

/-! ### U4a: the holomorphic theta point (binders 23, 25) -/

/-- U4a target (lattice-dependent): a holomorphic lift to the theta cover of the classifying points of the G34
fibres. The guard `(_hn : 3 ≤ n)` is added, mirroring U4c's `hn`; At `n = 0` FLT's `P_span` leaves no level-`0`
object over `ℂ`, while empty moduli satisfy the binders. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1
subsec:moduli l.148-150 (checked against source); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Ch. 8, §8.1-8.3 (moduli of polarized abelian varieties with level structure; citation not checked against the
text). -/
def g34HolomorphicThetaPoint_target (n : ℕ) (_hn : 3 ≤ n)
    (e : Fin (g34N + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i))) : Prop :=
  ∀ {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    ∀ [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
      [IsSeparated (Over.mk (ι ≫ πH)).hom],
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme 8 g34N n S),
      X.IsThetaAdapted g34Delta e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S →
          SchemeHomOver s πM}
      (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) M πM pt)
      (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
      (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
        (X : FramedPolarisedAbelianScheme 8 g34N n S)
        (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
        (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
          y ≫ κ.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1),
    ∃ q' : B → ComplexPoint (Over.mk (ι ≫ πH)),
      an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q' ∧
      ∀ m, ∃ X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
          (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ,
        (q' m).left ≫ κ.left = (pt ℂ (𝟙 _) X).1 ∧ Nonempty (Over.mk X.val.f ≅ ((F).univ m).X)

/-- U4a-1 target: the classifying map of the G34 fibres to a theta-type fine moduli `M` over `ℂ` (locally of
finite type, quasi-compact and separated, so that its analytification is defined) can be chosen holomorphic. Over
`B`, the level structure comes from the fixed integral marking and the polarization from the Riemann form, so the
classifying map is the composite of the identity of the period domain with the uniformization of `M(ℂ)`. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Ch. 8, §8.1-8.3 (the Siegel space, the moduli space
of polarized abelian varieties with level structure and its universal family; citation not checked against the
text); G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked against source). -/
def g34HolomorphicClassifyingMap_target (n : ℕ) (_hn : 3 ≤ n) : Prop :=
  ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S →
        SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) M πM pt →
    ∀ [LocallyOfFiniteType (Over.mk πM).hom] [QuasiCompact (Over.mk πM).hom] [IsSeparated (Over.mk πM).hom],
    ∃ c : B → ComplexPoint (Over.mk πM),
      an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk πM)) c ∧
      ∀ m, ∃ X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
          (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ,
        (c m).left = (pt ℂ (𝟙 _) X).1 ∧ Nonempty (Over.mk X.val.f ≅ ((F).univ m).X)

/-- U4a-2 target: the forget-frame map `κ` from the theta cover to the theta-type fine moduli is, on complex points,
a surjective covering map along which holomorphy lifts (a continuous map whose composite with `κ` is holomorphic is
holomorphic). `κ` is finite étale and surjective (every theta-type polarized abelian variety over `ℂ` has a
theta-adapted frame), so its analytification is a finite covering and a local isomorphism of reduced spaces. Source:
Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1 (theta structures exist over an
algebraically closed field and form a torsor under a finite group; citation not checked against the text); SGA 1
(1971), Exp. XII, Prop. 3.1 (étale passes to `f^an`, a local isomorphism) and §5 (finite étale covers and their
analytifications; citation not checked against the text); lift through the finite étale `κ` over contractible `B`.
-/
def forgetFrame_analyticCovering_target {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) : Prop :=
  ∀ {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    ∀ [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
      [IsSeparated (Over.mk (ι ≫ πH)).hom],
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt →
    ∀ [LocallyOfFiniteType (Over.mk πM).hom] [QuasiCompact (Over.mk πM).hom] [IsSeparated (Over.mk πM).hom]
      (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM),
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) →
    IsCoveringMap (Point.map κ) ∧ Function.Surjective (Point.map κ) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (SZ : an_ReducedSpace Z) (f : Z → ComplexPoint (Over.mk (ι ≫ πH))),
        Continuous f → an_IsHom SZ (f4_analytification (Over.mk πM)) (Point.map κ ∘ f) →
        an_IsHom SZ (f4_analytification (Over.mk (ι ≫ πH))) f

/-! ### U4c: the steps (binders 26, 28) -/

/-- U4c-1 target (lattice-generic): one normalized transport of a trivialization with locally constant marked
comparison gives `ComparisonLocallyConstant`. Another normalized trivializing transport `φ` differs from `φ₀` by
the homeomorphisms `φ₀ m⁻¹ ∘ φ m` of the fibre at `origin`, continuous in `m` (through the two trivializations) and
the identity at `origin`; a path from `origin` to `m` makes `φ₀ m⁻¹ ∘ φ m` homotopic to the identity, so it acts
trivially on `H¹`, and the two marked comparisons agree. Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), §II.11
(homotopy invariance of sheaf cohomology with constant coefficients; citation not checked against the text);
Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §9.1.1 (the local system `R¹f_*ℤ` and its
transport; citation not checked against the text); `ComparisonLocallyConstant`. -/
def comparisonLocallyConstant_of_transport_target : Prop :=
  ∀ (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ₀ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total),
    φ₀ origin = Homeomorph.refl _ →
    (∃ Φ₀ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
          Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
      ∀ m y, (Φ₀ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ₀ m y))) →
    IsLocallyConstant (markedComparison M relativeA q fibreIso φ₀) →
    ComparisonLocallyConstant M relativeA q fibreIso

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

end
