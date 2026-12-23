module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-! # Unit S1-C1ab: the two target Props

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ smooth), through S1.

- `exists_smooth_lift_of_smooth_target` (= W4-C1a text): a smooth algebra over `T' ⧸ I` (`I² = 0`) lifts to a
  smooth `T'`-algebra.
- `smoothLift_nonempty_algEquiv_target` (= W4-C1b text): two smooth lifts of one algebra over `T' ⧸ I` are
  isomorphic over `T'`, compatibly with the identification of their reductions.

The statements that these Props hold are `exists_smooth_lift_of_smooth_target_holds` (`SmoothLiftOpen.lean`) and
`smoothLift_nonempty_algEquiv_target_holds` (`SmoothLift.lean`).
-/

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.SmoothLift

/-- S1-C1a target (= W4-C1a text, W4 route note Appendix A.1): a smooth algebra over `T' ⧸ I` (`I² = 0`) lifts to a
smooth `T'`-algebra.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(lifts of smooth schemes over a square-zero thickening, affine case; checked against source). -/
def exists_smooth_lift_of_smooth_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀],
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T' B), Algebra.Smooth T' B ∧
      Nonempty ((T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] B₀)

/- The Prop gives, for every smooth algebra over `T' ⧸ I`, a finitely presented `T'`-algebra. -/
example (h : exists_smooth_lift_of_smooth_target) {T' : Type} [CommRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T' B), Algebra.FinitePresentation T' B := by
  obtain ⟨B, _, _, hB, -⟩ := h I hI B₀
  exact ⟨B, inferInstance, inferInstance, hB.finitePresentation⟩

/-- S1-C1b target (= W4-C1b text): two smooth lifts of one algebra over `T' ⧸ I` (`I² = 0`) are isomorphic over
`T'`, compatibly with the identification of their reductions.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(local lifts of a smooth scheme are isomorphic; checked against source). -/
def smoothLift_nonempty_algEquiv_target : Prop :=
  ∀ {T' : Type} [CommRing T'] (I : Ideal T'), I ^ 2 = ⊥ →
    ∀ {B B' : Type} [CommRing B] [CommRing B'] [Algebra T' B] [Algebra T' B']
      [Algebra.Smooth T' B] [Algebra.Smooth T' B']
      (e : (T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] (T' ⧸ I) ⊗[T'] B'),
    ∃ f : B ≃ₐ[T'] B', ∀ x : B, e (1 ⊗ₜ x) = 1 ⊗ₜ f x

/- The Prop applied to the identity of the reduction of a smooth lift gives an automorphism of it. -/
example (h : smoothLift_nonempty_algEquiv_target) {T' : Type} [CommRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) {B : Type} [CommRing B] [Algebra T' B] [Algebra.Smooth T' B] :
    Nonempty (B ≃ₐ[T'] B) :=
  (h I hI (AlgEquiv.refl : (T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] _)).elim fun f _ => ⟨f⟩

end HodgeLean.Foundations.Library.Families.SmoothLift

end
