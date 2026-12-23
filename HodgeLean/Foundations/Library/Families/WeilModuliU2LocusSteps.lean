module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati

@[expose] public section

/-! # U2 (W2-A2), locus step: the closed Weil locus from the trace locus and the Rosati and symmetry locus

Reduction, with its body built, of `weilAction_exists_isClosedImmersion_iff_weilConditions` (`WeilModuliU2.lean`) to
three steps, taken here as the hypotheses `hA1`, `hA2`, `hA3` (in `WeilModuliU2.lean` they are the statements
`weilAction_exists_opens_isClosed_range_subset_iff_trace`,
`weilAction_exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric` and
`weilAction_trace_of_rosatiCompatible_of_not_conj`).

The argument is FLT's for
`PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`,
`F77B.mainF77`). When `star` is the conjugation, the trace locus is an open and closed `U ⊆ E` (`hA1`), the open
immersion `U.ι` is a closed immersion, and the Weil locus is the pullback of the Rosati and symmetry locus (`hA2`) to
`U`. When `star` is not the conjugation, Rosati compatibility implies the trace condition (`hA3`) and the Weil locus is
the Rosati and symmetry locus itself. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2LocusSteps

/-- Points through an open subscheme land in it.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
`P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`,
`F77B.mainF77`, step `hrangeU` (checked against source). -/
theorem range_comp_ι_subset {E T : Scheme.{0}} (U : E.Opens) (s₀ : T ⟶ (U : Scheme.{0})) :
    Set.range (s₀ ≫ U.ι).base ⊆ (U : Set E) := by
  rintro _ ⟨x, rfl⟩
  rw [← Scheme.Opens.range_ι U]
  exact ⟨s₀.base x, rfl⟩

/-- The closed Weil locus from the trace locus (`hA1`, when `star` is the conjugation), the Rosati and symmetry locus
(`hA2`) and the trace condition on the Rosati locus (`hA3`, when `star` is not the conjugation).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`),
its proof `F77B.mainF77` (`P2M/Sol` file; checked against source), with the Rosati and symmetry locus in place of the
canonical polarisation chart and a case split on `star`. -/
theorem exists_isClosedImmersion_of_loci
    (star : QuadraticAlgebra ℤ (-1) (-1) → QuadraticAlgebra ℤ (-1) (-1)) (sig : ℕ) {g d n : ℕ}
    (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R)
    (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hA1 : (∀ x : QuadraticAlgebra ℤ (-1) (-1), star x = Star.star x) →
      ∃ U : E.Opens, IsClosed (U : Set E) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
          (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
          (Set.range (cl R' φ L' g' hg i').1.base ⊆ (U : Set E) ↔
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k))))
    (hA2 : ∃ (Z₂ : Scheme.{0}) (ι₂ : Z₂ ⟶ E), IsClosedImmersion ι₂ ∧ LocallyOfFinitePresentation ι₂ ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z₂, y ≫ ι₂ = (cl R' φ L' g' hg i').1) ↔
          (Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))))
    (hA3 : (¬ ∀ x : QuadraticAlgebra ℤ (-1) (-1), star x = Star.star x) →
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (_hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star →
          (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k))) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ (-1) (-1)) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ (-1) (-1)) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) := by
  obtain ⟨Z₂, ι₂, hι₂c, hι₂l, hZ₂⟩ := hA2
  by_cases hconj : ∀ x : QuadraticAlgebra ℤ (-1) (-1), star x = Star.star x
  · obtain ⟨U, hUc, hU⟩ := hA1 hconj
    have hUι : IsClosedImmersion U.ι :=
      IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hUc)
    have hsndc : IsClosedImmersion (pullback.snd U.ι ι₂) := inferInstance
    have hsndl : LocallyOfFinitePresentation (pullback.snd U.ι ι₂) := inferInstance
    refine ⟨pullback U.ι ι₂, pullback.snd U.ι ι₂ ≫ ι₂, inferInstance, inferInstance,
      fun R' _ φ A' f' L' g' hg i' => ?_⟩
    have hU' := hU R' φ L' g' hg i'
    have hZ₂' := hZ₂ R' φ L' g' hg i'
    constructor
    · rintro ⟨y, hy⟩
      have hcl : (cl R' φ L' g' hg i').1 = (y ≫ pullback.fst U.ι ι₂) ≫ U.ι := by
        rw [← hy, Category.assoc, pullback.condition]
      have hsub : Set.range (cl R' φ L' g' hg i').1.base ⊆ (U : Set E) := by
        rw [hcl]
        exact range_comp_ι_subset U _
      exact ⟨hU'.mp hsub, hZ₂'.mp ⟨y ≫ pullback.snd U.ι ι₂, by rw [Category.assoc]; exact hy⟩⟩
    · rintro ⟨htr, hros, hsym⟩
      obtain ⟨y₂, hy₂⟩ := hZ₂'.mpr ⟨hros, hsym⟩
      have hsub : Set.range (cl R' φ L' g' hg i').1.base ⊆ Set.range U.ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hU'.mpr htr
      have hσ₀ : IsOpenImmersion.lift U.ι (cl R' φ L' g' hg i').1 hsub ≫ U.ι = (cl R' φ L' g' hg i').1 :=
        IsOpenImmersion.lift_fac _ _ _
      refine ⟨pullback.lift (IsOpenImmersion.lift U.ι (cl R' φ L' g' hg i').1 hsub) y₂ (hσ₀.trans hy₂.symm), ?_⟩
      rw [← Category.assoc, pullback.lift_snd, hy₂]
  · refine ⟨Z₂, ι₂, hι₂c, hι₂l, fun R' _ φ A' f' L' g' hg i' => ?_⟩
    rw [hZ₂ R' φ L' g' hg i']
    constructor
    · rintro ⟨hros, hsym⟩
      exact ⟨hA3 hconj R' φ L' g' hg i' hros, hros, hsym⟩
    · rintro ⟨-, hros, hsym⟩
      exact ⟨hros, hsym⟩

end HodgeLean.Foundations.Library.Families.WeilModuliU2LocusSteps

end
