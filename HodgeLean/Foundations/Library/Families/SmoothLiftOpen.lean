module

public import HodgeLean.Foundations.Library.Families.SmoothLiftOpenProofs

@[expose] public section

/-! # Unit S1-C1ab, C1a: existence of a smooth lift, and the Tor-vanishing step α

Paper: G34 v1.5, subsec:moduli (ℳ = Γ(ℓ)\ℋₙ smooth).

- `exists_smooth_lift_of_smooth` (W4-C1a, W4 route A.1 text, byte-identical): a smooth algebra over `T' ⧸ I`
  (`I² = 0`) lifts to a smooth `T'`-algebra. Body: assembled from α below and the steps
  `exists_fg_ideal_lift_of_smooth` (β), `quotient_reduction_algEquiv` (c2), `injective_lid_rTensor_quotient` (c3),
  `flat_of_flat_reduction_of_injective` (T1) and `smooth_of_flat_lift` (`SmoothLift.lean`).
- `exists_smooth_lift_of_smooth_target_holds`: the S1-C1a target Prop (`SmoothLiftDefs.lean`) holds.
- `map_inf_sq_le_mul_of_smooth` (α), with body in `SmoothLiftOpenProofs.lean`: from local flat lifts of the
  standard smooth localizations of `B₀` (`SmoothLiftLocal.lean`).

Claimed: the statements above, for every ring `T'` and square-zero `I`; no open input. Not claimed: lifts of
non-affine schemes (S1-A1).
-/

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.SmoothLift

/-- **Α, Tor vanishing for a presentation of a smooth algebra.** For a surjection `π : T'[x₁, …, xₙ] → B₀` onto a smooth
`T' ⧸ I`-algebra, compatible with the structure maps, with kernel `K`: `I P ∩ K² ⊆ I K` (`P = T'[x₁, …, xₙ]`).
Equivalently `I ⊗ B₀ → K / K²` is injective: the first homology of the cotangent complex of `B₀` over `T'` is `I ⊗ B₀`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(checked against source); Illusie, *Complexe cotangent et déformations I*, LNM 239 (1971), III.2.1 (transitivity
triangle; citation not checked against the text). -/
theorem map_inf_sq_le_mul_of_smooth {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    {n : ℕ} (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀]
    (π : MvPolynomial (Fin n) T' →+* B₀) (hπ : Function.Surjective π)
    (hπT : ∀ t : T', π (algebraMap T' (MvPolynomial (Fin n) T') t) =
      algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t)) :
    I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2 ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π :=
  map_inf_sq_le_mul_of_smooth_aux I hI B₀ π hπ hπT

/-- **W4-C1a: smooth algebras lift over a square-zero thickening.** A smooth algebra over `T' ⧸ I` (`I² = 0`)
lifts to a smooth `T'`-algebra.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(lifts of smooth schemes over a square-zero thickening, affine case; checked against source). -/
theorem exists_smooth_lift_of_smooth {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T' B), Algebra.Smooth T' B ∧
      Nonempty ((T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] B₀) :=
  exists_smooth_lift_of_smooth_aux I hI B₀

/-- The Prop `exists_smooth_lift_of_smooth_target` is `exists_smooth_lift_of_smooth` with its binders
quantified. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021),
Prop. 2.1.2.2 (checked against source). -/
theorem exists_smooth_lift_of_smooth_target_holds : exists_smooth_lift_of_smooth_target := by
  intro T' _ I hI B₀ _ _ _
  exact exists_smooth_lift_of_smooth I hI B₀

/- At `I = ⊥` the lift exists for the base ring itself. -/
example {T' : Type} [CommRing T'] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T' B), Algebra.Smooth T' B ∧
      Nonempty ((T' ⧸ (⊥ : Ideal T')) ⊗[T'] B ≃ₐ[T' ⧸ (⊥ : Ideal T')] (T' ⧸ (⊥ : Ideal T'))) :=
  exists_smooth_lift_of_smooth ⊥ (by rw [pow_two, Ideal.bot_mul]) (T' ⧸ (⊥ : Ideal T'))

end HodgeLean.Foundations.Library.Families.SmoothLift

end
