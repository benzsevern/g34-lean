module

public import HodgeLean.Foundations.Library.Families.SmoothLiftProofs
public import HodgeLean.Foundations.Library.Families.SmoothLiftDefs

@[expose] public section

/-! # Unit S1-C1ab: smooth lifts are unique up to isomorphism (C1b), and the finished steps of C1a

Paper: G34 v1.5, subsec:moduli (ℳ = Γ(ℓ)\ℋₙ smooth) and lem:locus. Generic library statements: W4 reuses them.

Throughout, `T'` is a ring and `I` an ideal with `I ^ 2 = ⊥`.
- `smoothLift_nonempty_algEquiv` (W4-C1b, text of the W4 route note A.1, byte-identical): two smooth `T'`-algebras
  with isomorphic reductions modulo `I` are isomorphic over `T'`, compatibly with the given isomorphism.
- `smoothLift_nonempty_algEquiv_target_holds`: the S1-C1b target Prop (`SmoothLiftDefs.lean`) holds.
- `smooth_of_flat_lift` (step of W4-C1a): a flat, finitely presented `T'`-algebra whose reduction modulo `I` is
  smooth over `T' ⧸ I` is smooth over `T'`.
- `injective_lid_rTensor_quotient` (step c3 of W4-C1a): for a flat `T'`-algebra `P` and an ideal `K'` with
  `K' ∩ I P ⊆ I K'`, the map `I ⊗[T'] (P ⧸ K') → P ⧸ K'` is injective (no square-zero hypothesis needed).
- `quotient_reduction_algEquiv` (step c2 of W4-C1a): the reduction of `P ⧸ K'` is `B₀` when `K' + I P = ker π`.
- `flat_of_flat_reduction_of_injective` (step T1 of W4-C1a, the local flatness criterion for `I ^ 2 = ⊥`): a
  `T'`-module with flat reduction over `T' ⧸ I` and injective `I ⊗[T'] M → M` is flat over `T'`.
- `exists_fg_ideal_lift_of_smooth` (step β of W4-C1a): for a presentation `π : T'[x₁, …, xₙ] → B₀` of a smooth
  `T' ⧸ I`-algebra satisfying the inclusion `I P ∩ (ker π)² ⊆ I ker π` (the statement α, `SmoothLiftOpen.lean`),
  there is a finitely generated `K' ⊆ ker π` with `K' + I P = ker π` and `K' ∩ I P ⊆ I K'`.
- `map_inf_sq_le_mul_of_ideal_lift` (converse of α): an ideal `K'` as in the conclusion of β gives the inclusion
  `I P ∩ (ker π)² ⊆ I ker π`, so α holds for a presentation exactly when the presentation lifts.

Claimed: the statements above, for every ring `T'` and square-zero `I`. The existence of a lift
(`exists_smooth_lift_of_smooth`, W4-C1a) and α are in `SmoothLiftOpen.lean`. Not claimed: anything about non-affine
schemes.
-/

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.SmoothLift

/-- **W4-C1b: smooth lifts are unique up to isomorphism.** Two smooth lifts of the same algebra over
`T' ⧸ I` (`I² = 0`) are isomorphic over `T'`, compatibly with the given identification of their reductions.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(local lifts of a smooth scheme are isomorphic; checked against source); Mathlib
`Algebra.FormallySmooth.liftOfSurjective`. -/
theorem smoothLift_nonempty_algEquiv {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra T' B] [Algebra T' B']
    [Algebra.Smooth T' B] [Algebra.Smooth T' B']
    (e : (T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] (T' ⧸ I) ⊗[T'] B') :
    ∃ f : B ≃ₐ[T'] B', ∀ x : B, e (1 ⊗ₜ x) = 1 ⊗ₜ f x :=
  smoothLift_nonempty_algEquiv_aux I hI e

/- A smooth lift is isomorphic to itself over the identity of its reduction. -/
example {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥) {B : Type} [CommRing B]
    [Algebra T' B] [Algebra.Smooth T' B] : Nonempty (B ≃ₐ[T'] B) :=
  (smoothLift_nonempty_algEquiv I hI (AlgEquiv.refl : (T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] _)).elim
    fun f _ => ⟨f⟩

/-- The Prop `smoothLift_nonempty_algEquiv_target` is `smoothLift_nonempty_algEquiv` with its binders
quantified. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021),
Prop. 2.1.2.2 (checked against source). -/
theorem smoothLift_nonempty_algEquiv_target_holds : smoothLift_nonempty_algEquiv_target := by
  intro T' _ I hI B B' _ _ _ _ _ _ e
  exact smoothLift_nonempty_algEquiv I hI e

/-- **Step of W4-C1a: a flat lift of a smooth algebra is smooth.** A flat, finitely presented `T'`-algebra whose
reduction modulo the square-zero ideal `I` is smooth over `T' ⧸ I` is smooth over `T'`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(lifts are taken flat; checked against source); Stacks Project, Tag 031L (Mathlib
`Algebra.FormallySmooth.of_surjective_of_ker_eq_map_of_flat`). -/
theorem smooth_of_flat_lift {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    (B : Type) [CommRing B] [Algebra T' B] [Module.Flat T' B] [Algebra.FinitePresentation T' B]
    [Algebra.Smooth (T' ⧸ I) ((T' ⧸ I) ⊗[T'] B)] : Algebra.Smooth T' B :=
  smooth_of_flat_lift_aux I hI B

/- At `I = ⊥` the hypothesis is smoothness of `(T' ⧸ ⊥) ⊗[T'] B`. -/
example {T' : Type} [CommRing T'] (B : Type) [CommRing B] [Algebra T' B] [Module.Flat T' B]
    [Algebra.FinitePresentation T' B]
    [Algebra.Smooth (T' ⧸ (⊥ : Ideal T')) ((T' ⧸ (⊥ : Ideal T')) ⊗[T'] B)] :
    Algebra.Smooth T' B :=
  smooth_of_flat_lift ⊥ (by rw [pow_two, Ideal.bot_mul]) B

/-- **Step c3 of W4-C1a: Tor vanishing for a quotient of a flat algebra.** For a flat `T'`-algebra `P` and an ideal `K'`
with `K' ∩ I P ⊆ I K'`, the map `I ⊗[T'] (P ⧸ K') → P ⧸ K'` is injective. Source: Stacks Project, Tag 051C (the
condition `Tor₁(R ⧸ I, M) = 0` as injectivity of `I ⊗ M → M`; citation not checked against the text). -/
theorem injective_lid_rTensor_quotient {T' : Type} [CommRing T'] (I : Ideal T')
    {P : Type} [CommRing P] [Algebra T' P] [Module.Flat T' P] (K' : Ideal P)
    (hK' : K' ⊓ I.map (algebraMap T' P) ≤ I.map (algebraMap T' P) * K') :
    Function.Injective ((TensorProduct.lid T' (P ⧸ K')).comp (I.subtype.rTensor (P ⧸ K'))) :=
  injective_lid_rTensor_quotient_aux I K' hK'

/-- **Step c2 of W4-C1a: the reduction of `P ⧸ K'`.** For a `T'`-algebra `P`, a ring map `π : P → B₀` onto a
`T' ⧸ I`-algebra `B₀`, compatible with the structure maps, and an ideal `K'` with `K' + I P = ker π`, the reduction
`(T' ⧸ I) ⊗[T'] (P ⧸ K')` is isomorphic to `B₀` over `T' ⧸ I`, by the map induced by `π`. Source: Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2 (checked against source);
Mathlib `Algebra.TensorProduct.quotIdealMapEquivQuotTensor`. -/
theorem quotient_reduction_algEquiv {T' : Type} [CommRing T'] (I : Ideal T')
    {P : Type} [CommRing P] [Algebra T' P] (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀]
    (π : P →+* B₀) (hπ : Function.Surjective π)
    (hπT : ∀ t : T', π (algebraMap T' P t) = algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t))
    (K' : Ideal P) (hK' : K' ⊔ I.map (algebraMap T' P) = RingHom.ker π) :
    ∃ e : (T' ⧸ I) ⊗[T'] (P ⧸ K') ≃ₐ[T' ⧸ I] B₀,
      ∀ p : P, e (1 ⊗ₜ Ideal.Quotient.mk K' p) = π p :=
  quotient_reduction_algEquiv_aux I B₀ π hπ hπT K' hK'

/-- **Step T1 of W4-C1a: the local flatness criterion for a square-zero ideal.** A `T'`-module `M` whose reduction
`(T' ⧸ I) ⊗[T'] M` is flat over `T' ⧸ I`, and for which `I ⊗[T'] M → M` is injective (`Tor₁(T' ⧸ I, M) = 0`), is flat
over `T'` (`I ^ 2 = ⊥`). Source: Stacks Project, Tag 051C (local flatness criterion for a nilpotent ideal; citation not
checked against the text); Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021),
Prop. 2.1.2.2 (flat lifts; checked against source). -/
theorem flat_of_flat_reduction_of_injective {T' : Type} [CommRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (M : Type) [AddCommGroup M] [Module T' M]
    [Module.Flat (T' ⧸ I) ((T' ⧸ I) ⊗[T'] M)]
    (hinj : Function.Injective ((TensorProduct.lid T' M).comp (I.subtype.rTensor M))) :
    Module.Flat T' M :=
  flat_of_flat_reduction_of_injective_aux I hI M hinj

/-- **Β, the lifted ideal.** For `π` as in `map_inf_sq_le_mul_of_smooth` (`SmoothLiftOpen.lean`), with its
conclusion `hα`, there is a finitely generated ideal `K' ⊆ ker π` with `K' + I P = ker π` and `K' ∩ I P ⊆ I K'`
(`P = T'[x₁, …, xₙ]`).
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(checked against source); Mathlib `Algebra.FormallySmooth.liftOfSurjective`. -/
theorem exists_fg_ideal_lift_of_smooth {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    {n : ℕ} (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀]
    (π : MvPolynomial (Fin n) T' →+* B₀) (hπ : Function.Surjective π)
    (hπT : ∀ t : T', π (algebraMap T' (MvPolynomial (Fin n) T') t) =
      algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t))
    (hα : I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2 ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π) :
    ∃ K' : Ideal (MvPolynomial (Fin n) T'), K'.FG ∧
      K' ⊔ I.map (algebraMap T' (MvPolynomial (Fin n) T')) = RingHom.ker π ∧
      K' ⊓ I.map (algebraMap T' (MvPolynomial (Fin n) T')) ≤
        I.map (algebraMap T' (MvPolynomial (Fin n) T')) * K' :=
  exists_fg_ideal_lift_of_smooth_aux I hI B₀ π hπ hπT hα

/-- **Converse of α: a lifted ideal gives the Tor vanishing.** For `π : T'[x₁, …, xₙ] → B₀` and an ideal `K'` with
`K' + I P = ker π` and `K' ∩ I P ⊆ I K'` (the conclusion of β), `I P ∩ (ker π)² ⊆ I ker π` (the conclusion of α):
α holds for a presentation exactly when the presentation lifts.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(checked against source). -/
theorem map_inf_sq_le_mul_of_ideal_lift {T' : Type} [CommRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) {n : ℕ} {B₀ : Type} [CommRing B₀] (π : MvPolynomial (Fin n) T' →+* B₀)
    (K' : Ideal (MvPolynomial (Fin n) T'))
    (hsup : K' ⊔ I.map (algebraMap T' (MvPolynomial (Fin n) T')) = RingHom.ker π)
    (hinf : K' ⊓ I.map (algebraMap T' (MvPolynomial (Fin n) T')) ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * K') :
    I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2 ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π :=
  map_inf_sq_le_mul_of_ideal_lift_aux I hI π K' hsup hinf

end HodgeLean.Foundations.Library.Families.SmoothLift

end
