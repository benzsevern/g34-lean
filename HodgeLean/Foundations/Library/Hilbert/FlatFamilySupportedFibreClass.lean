module

public import HodgeLean.Foundations.Library.Hilbert.FlatFamilySupportedFibreClassProofs
public import HodgeLean.Foundations.Library.Hilbert.FlatFibreGysin
public import HodgeLean.Foundations.Motives.CorrespondenceSupportNaturality
public import Other.AlgebraicTopology.Singular.SupportNaturality

@[expose] public section

/-! # Supported fibre class of a flat family (P-d unit PD2)

The proposition `FlatFamilyFibreClassProps.PD2FlatFamilySupportedFibreClass` that
`G34PDBridge.g34_hCycleLocallyConstant_of_pd` takes, together with the three one-step statements it is
assembled from:

* `imageCycle_fibre_eq_codimensionFundamentalCycle`: the retained
  integral cycle `codimensionFundamentalCycle J c` has, at points of codimension `c`, the
  coefficients of the image cycle of the subscheme of `J`, and is zero elsewhere. Its body is in
  `FlatFamilySupportedFibreClassProofs` (no open step).
* `flatFibre_imageCycle_coheight`: for `K` flat over a smooth base, every component of the
  fibre `K_s`, carried to an abstract fibre `X ≅ Z_s`, has codimension at least `c` in `X` when
  every component of `K` has codimension at least `c` in `Z`.
* `normalizedClass_comparison_eq_cycleClassOnCycles`: on a smooth projective integral `X`,
  a normalized class of a cycle all of whose components have codimension at least `k`, with support
  forgotten and compared to sheaf cohomology, is the sum of the component classes of its
  codimension-`k` part. When every component has codimension exactly `k` this is
  `normalized_eq_weightedSupportedClass` with `weightedSupportedClass_forget` and
  `ccm16_supportedComparison_forget`; the components of larger codimension are handled by
  `MixedCodimensionCycleClass.normalized_eq_mixedWeightedClass`.
* `flatFamily_supportedFibreClass` (T2): assembled here from PD1
  (`fibreGysin_of_flat_smoothBase`), the isomorphism transport `a3b4a_transport`, the two
  one-step statements, the adapter, and naturality of forgetting support
  (`cohomologyMap_forgetSupport`, `relativeCohomologyToAbsolute_map`).

Scope: implication from PD1 and the two one-step statements (both with bodies); T2 adds no hypothesis
beyond the binders of `PD2FlatFamilySupportedFibreClass`. Not claimed here: transport of the
slot classes along paths (PD5), the G34 cylinder (PD4), or anything about the slot realization.
-/

noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps

universe u

/-- **Adapter (PD2, R4): the retained cycle has the image-cycle coefficients.** For an ideal `J` on
a Noetherian scheme and `c : ℕ`, the coefficient of `codimensionFundamentalCycle J c` at `x` is the
coefficient of the image cycle of `J.subschemeι` when `x` has codimension `c`, and zero otherwise.
Source: Fulton, *Intersection Theory*, 2nd ed. (1998), §1.5 (the cycle `[Z]` of a scheme and its
components of a given dimension), citation not checked against the text; Stacks Project, Tag 02QS
(citation not checked against the text); `codimensionFundamentalCycle_coefficients`,
`Scheme.IdealSheafData.ker_subschemeι`. -/
theorem imageCycle_fibre_eq_codimensionFundamentalCycle {Y : Scheme.{u}} [IsNoetherian Y]
    (J : Y.IdealSheafData) (c : ℕ) (x : Y) :
    (codimensionFundamentalCycle J c x : ℚ) =
      if Order.coheight x = c then a3b3_imageCycle J.subschemeι inferInstance x else 0 :=
  imageCycle_fibre_eq_codimensionFundamentalCycle_aux J c x

example {Y : Scheme.{u}} [IsNoetherian Y] (J : Y.IdealSheafData) (c : ℕ) (x : Y) :
    (codimensionFundamentalCycle J c x : ℚ) =
      if Order.coheight x = c then a3b3_imageCycle J.subschemeι inferInstance x else 0 :=
  imageCycle_fibre_eq_codimensionFundamentalCycle J c x

/-- **Fibre components keep their codimension.** For `h : Z ⟶ S` smooth over a smooth complex `S`, a
closed subscheme `K ⊆ Z` flat over `S` all of whose components have codimension at least `c`, a
complex point `s` of `S` and an isomorphism `φ : X ≅ Z_s`, every component of the subscheme of
`K.comap (φ.hom ≫ pullback.fst h s)` has codimension at least `c` in `X`. Source: Matsumura,
*Commutative Ring Theory* (1986), Theorem 15.1 (dimension of fibres of a flat local homomorphism),
and Hartshorne, *Algebraic Geometry* (GTM 52, 1977), Ch. III, Prop. 9.5 (dimension of fibres of a
flat morphism), neither citation checked against the text; the proof uses neither the Cohen–Macaulay
property nor catenarity. The base `𝔸¹` case is `lineFibre_coheight` in `FlatFibreGysin.lean`. -/
theorem flatFibre_imageCycle_coheight {Z S : Scheme.{0}} [IsNoetherian Z]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS]
    (K : Z.IdealSheafData) (hflat : Flat (K.subschemeι ≫ h)) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle K.subschemeι inferInstance).support,
      (c : ℕ∞) ≤ Order.coheight ξ)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _)
    {X : Scheme.{0}} [IsNoetherian X] (φ : X ≅ pullback h s) :
    ∀ ξ ∈ (a3b3_imageCycle (K.comap (φ.hom ≫ pullback.fst h s)).subschemeι
        inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ :=
  flatFibre_imageCycle_coheight_aux h qS K hflat c hc s hs φ

example {Z S : Scheme.{0}} [IsNoetherian Z]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS]
    (K : Z.IdealSheafData) (hflat : Flat (K.subschemeι ≫ h)) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle K.subschemeι inferInstance).support,
      (c : ℕ∞) ≤ Order.coheight ξ)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _)
    {X : Scheme.{0}} [IsNoetherian X] (φ : X ≅ pullback h s) :
    ∀ ξ ∈ (a3b3_imageCycle (K.comap (φ.hom ≫ pullback.fst h s)).subschemeι
        inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ :=
  flatFibre_imageCycle_coheight h qS K hflat c hc s hs φ

/-- **Normalized classes and component classes.** On a smooth projective integral `X`, let
`γ` be a cycle all of whose components have codimension at least `k`, `β` a normalized class of
`γ` in codimension `k`, and `Γ` an integral codimension-`k` cycle with the coefficients of `γ` at
the points of codimension `k`. Then `β`, with support forgotten and compared to sheaf cohomology,
is the class of `Γ` on its components.
Source: Fulton, *Intersection Theory*, 2nd ed. (1998), §19.1 (the cycle class is additive and
supported on the components; components of codimension larger than `k` carry no class in degree
`2k`, Lemma 19.1.1), citation not checked against the text; the pure case is
`AlgebraicGeometry.SingularCycles.normalized_eq_weightedSupportedClass` with
`weightedSupportedClass_forget`. -/
theorem normalizedClass_comparison_eq_cycleClassOnCycles
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsNoetherian X.left] (γ : AlgebraicCycle X.left ℚ) (k : ℕ)
    (hγ : ∀ ξ ∈ γ.support, (k : ℕ∞) ≤ Order.coheight ξ)
    (β : CohomologyWithSupport ℚ (pts X) (a3b4_cycleSupport X.hom γ) (2 * k))
    (hβ : a3b4_IsCycleClass X.hom γ k β)
    (Γ : codimensionCycleSubgroup X.left k)
    (hΓ : ∀ x, Order.coheight x = k → (Γ x : ℚ) = γ x) :
    comparisonSing X (2 * k) (forgetSupport ℚ (pts X) (a3b4_cycleSupport X.hom γ) (2 * k) β) =
      cycleClassOnCyclesOfComponents
        (fun x hx ↦ AlgebraicGeometry.ComplexPoint.cycleComponentSheafClass X x hx) Γ :=
  normalizedClass_comparison_eq_cycleClassOnCycles_aux X γ k hγ β hβ Γ hΓ

example
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsNoetherian X.left] (γ : AlgebraicCycle X.left ℚ) (k : ℕ)
    (hγ : ∀ ξ ∈ γ.support, (k : ℕ∞) ≤ Order.coheight ξ)
    (β : CohomologyWithSupport ℚ (pts X) (a3b4_cycleSupport X.hom γ) (2 * k))
    (hβ : a3b4_IsCycleClass X.hom γ k β)
    (Γ : codimensionCycleSubgroup X.left k)
    (hΓ : ∀ x, Order.coheight x = k → (Γ x : ℚ) = γ x) :
    comparisonSing X (2 * k) (forgetSupport ℚ (pts X) (a3b4_cycleSupport X.hom γ) (2 * k) β) =
      cycleClassOnCyclesOfComponents
        (fun x hx ↦ AlgebraicGeometry.ComplexPoint.cycleComponentSheafClass X x hx) Γ :=
  normalizedClass_comparison_eq_cycleClassOnCycles X γ k hγ β hβ Γ hΓ

set_option maxHeartbeats 400000 in
/-- **T2: supported fibre class of a flat family.** `PD2FlatFamilySupportedFibreClass` holds: for
`h : Z ⟶ S` smooth over a smooth complex `S`, `K ⊆ Z` flat over `S` of codimension at least `c` with
a normalized class `β`, and an isomorphism `φ : X ≅ Z_s` from a smooth projective integral `X`, the
pullback of `β` to `X(ℂ)`, with support forgotten and compared to sheaf cohomology, is
`slotClass X c (K.comap (φ.hom ≫ pullback.fst h s))`. Source: Fulton, *Intersection Theory*, 2nd ed.
(1998), Example 10.1.10 and §19.2 (citation not checked against the text); assembled from
`fibreGysin_of_flat_smoothBase`, `a3b4a_transport`, `flatFibre_imageCycle_coheight`,
`normalizedClass_comparison_eq_cycleClassOnCycles` and
`imageCycle_fibre_eq_codimensionFundamentalCycle`. -/
theorem flatFamily_supportedFibreClass : PD2FlatFamilySupportedFibreClass := by
  intro Z S q _ _ _ _ h _ qS _ hq K hflat c hc β hβ X _ _ _ _ s hs φ hφ
  haveI := flatFibre_point_locallyOfFiniteType qS s hs
  haveI := flatFibre_point_quasiCompact s
  haveI := flatFibre_point_isSeparated qS s hs
  haveI := flatFibre_isNoetherian h qS s hs
  have hφ' : φ.hom ≫ pullback.fst h s ≫ q = X.hom := (Category.assoc _ _ _).symm.trans hφ
  -- PD1: the restriction of `β` to the fibre `Z_s` is a normalized class of `[K_s]`
  have H1 := fibreGysin_of_flat_smoothBase (q := q) h qS hq K.subschemeι inferInstance _ rfl
    hflat c hc β hβ s hs
  -- the fibre cycle is the image cycle of the slot ideal pushed along `φ`
  have hcyc : a3b3_imageCycle (flatFibreMap K.subschemeι h _ rfl s)
      (flatFibre_isNoetherian h qS s hs) =
      a3b3_imageCycle ((K.comap (φ.hom ≫ pullback.fst h s)).subschemeι ≫ φ.hom)
        inferInstance := by
    apply FlatFamilySupportedFibreClassProofs.imageCycle_eq_of_ker_eq
    rw [FlatFamilySupportedFibreClassProofs.flatFibreMap_subschemeι_ker,
      Scheme.IdealSheafData.comap_comp,
      FlatFamilySupportedFibreClassProofs.ker_comap_subschemeι_comp_iso]
  obtain ⟨hS2, H2⟩ := FlatFibreGysinProofs.isCycleClass_congr_cycle
    (a3b4_anMap (q' := q) (pullback.fst h s) rfl) _ c β _ _ hcyc H1
  -- transport to `X` along `φ`
  obtain ⟨hS3, H3⟩ := a3b4a_transport φ hφ' (K.comap (φ.hom ≫ pullback.fst h s)).subschemeι c
    _ H2
  -- the class on `X` against the component classes of the retained cycle
  have H4 := normalizedClass_comparison_eq_cycleClassOnCycles X
    (a3b3_imageCycle (K.comap (φ.hom ≫ pullback.fst h s)).subschemeι inferInstance) c
    (flatFibre_imageCycle_coheight h qS K hflat c hc s hs φ) _ H3
    (codimensionFundamentalCycle (K.comap (φ.hom ≫ pullback.fst h s)) c)
    (fun x hx ↦ by
      have e := imageCycle_fibre_eq_codimensionFundamentalCycle
        (K.comap (φ.hom ≫ pullback.fst h s)) c x
      rw [ite_eq_left hx] at e
      exact e)
  refine (congrArg (comparisonSing X (2 * c)) ?_).trans H4
  -- both sides are the pullback of `forgetSupport β` along `X(ℂ) ⟶ Z(ℂ)`
  have hmap : a3b4_anMap (q' := pullback.fst h s ≫ q) φ.hom hφ' ≫
      a3b4_anMap (q' := q) (pullback.fst h s) rfl =
      a3b4_anMap (q := X.hom) (q' := q) (φ.hom ≫ pullback.fst h s) hφ :=
    FlatFibreGysinProofs.anMap_comp_eq _ _ _ rfl _ _ _
  rw [← cohomologyMap_forgetSupport ℚ (2 * c) (pointMap X q (φ.hom ≫ pullback.fst h s) hφ) _ β]
  rw [show pointMap X q (φ.hom ≫ pullback.fst h s) hφ =
      a3b4_anMap (q' := pullback.fst h s ≫ q) φ.hom hφ' ≫
        a3b4_anMap (q' := q) (pullback.fst h s) rfl from hmap,
    cohomologyMap_comp, LinearMap.comp_apply]
  symm
  show relativeCohomologyToAbsolute ℚ _ (2 * c) _ = _
  rw [HodgeLean.Foundations.Motives.relativeCohomologyToAbsolute_map,
    HodgeLean.Foundations.Motives.relativeCohomologyToAbsolute_map]
  rfl

end HodgeLean.Foundations.Library.Hilbert

#print axioms HodgeLean.Foundations.Library.Hilbert.imageCycle_fibre_eq_codimensionFundamentalCycle
#print axioms HodgeLean.Foundations.Library.Hilbert.flatFibre_imageCycle_coheight
#print axioms HodgeLean.Foundations.Library.Hilbert.normalizedClass_comparison_eq_cycleClassOnCycles
#print axioms HodgeLean.Foundations.Library.Hilbert.flatFamily_supportedFibreClass
