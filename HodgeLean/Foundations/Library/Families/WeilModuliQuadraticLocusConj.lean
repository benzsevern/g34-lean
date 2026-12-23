module

public import HodgeLean.Foundations.Library.Families.WeilModuliQuadraticLocusSteps

/-! # The closed Weil locus at the conjugation over a Noetherian base, with no open input

 `weilAction_exists_isClosedImmersion_iff_weilConditions_quadraticAlgebra_conj`: for an order
`QuadraticAlgebra ℤ a b` with the conjugation as `star`, over a Noetherian base `R` with `πE` locally of finite
presentation, the Weil conditions cut a closed subscheme of `E`, locally of finite presentation. It is the general
lemma `WeilModuliQuadraticLocusSteps.exists_isClosedImmersion_iff_weilConditions_of_rosatiLocus` (the one behind the
canonical statement `WeilModuli.weilAction_exists_isClosedImmersion_iff_weilConditions_quadraticAlgebra`) with:
- the positivity input by `rfl` (at `star` equal to the conjugation the not-conjugation branch is empty);
- the Rosati and symmetry locus from
  `WeilModuliQuadraticLocusSteps.exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_isNoetherianRing`
  (the Rosati ideal is the supremum over all elements; no finite Rosati test, no theorem of the square).

Consumer: the chart representer `G34RelativeOrderLocusInputsProofs.exists_finite_affine_weil_representer_aux`
through `WeilModuli.weilStructure_exists_represents_of_representsWeilActions_conj` (`WeilModuliU3RepresenterConj.lean`);
G34's charts are finite type over `ℂ`, hence Noetherian, and G34 uses `star = Star.star`.

Scope. Claimed: closedness and finite presentation of the Weil locus at the conjugation over a Noetherian base. Not
claimed: anything for other `star` or over a non-Noetherian base (the canonical statement covers those, through its
two inputs). -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- The closed Weil locus at the conjugation over a Noetherian base: for an order `QuadraticAlgebra ℤ a b`, with `star`
the conjugation, `R` Noetherian, `πE` locally of finite presentation, `g = 2 * sig` and the discriminant `b² + 4a` and
every prime `p ≤ sig` units on `R`, the Weil conditions cut a closed subscheme of `E`, locally of finite presentation.
No open input. Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isClosedImmersion_iff_trace_and_exists_isCanonicalPolData_lfp_of_isUnit_two.lean`;
checked against source) with the Rosati ideals of
`GoodReductionJacobian.AbelianSchemePropertyBundle.exists_ideal_forall_rosatiCompatible_baseChange_iff_forall_map_eq_zero`
(Noetherian base, one ideal for each element; ported), adapted from lattice actions of a quaternion order to Weil
actions of a quadratic order. -/
theorem weilAction_exists_isClosedImmersion_iff_weilConditions_quadraticAlgebra_conj (a b : ℤ)
    (sig : ℕ) {g d n : ℕ} (hgsig : g = 2 * sig) (R : Type) [CommRing R] [IsNoetherianRing R]
    (hD : IsUnit ((b ^ 2 + 4 * a : ℤ) : R))
    (hsig : ∀ p : ℕ, p.Prime → p ≤ sig → IsUnit ((p : ℕ) : R)) (X : PolarisedAbelianScheme g d n R)
    (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R)) (hElfp : LocallyOfFinitePresentation πE)
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction (QuadraticAlgebra ℤ a b) f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions (QuadraticAlgebra ℤ a b) X.L E πE cl) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ E), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction (QuadraticAlgebra ℤ a b) f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : QuadraticAlgebra ℤ a b) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : QuadraticAlgebra ℤ a b) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol))) :=
  WeilModuliQuadraticLocusSteps.exists_isClosedImmersion_iff_weilConditions_of_rosatiLocus a b star sig hgsig R hD
    hsig X E πE cl hE (by intros; rfl)
    (WeilModuliQuadraticLocusSteps.exists_isClosedImmersion_iff_rosatiCompatible_and_isSymmetric_of_isNoetherianRing
      star R X E πE hElfp cl hE)

end HodgeLean.Foundations.Library.Families.WeilModuli

end
