module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationEquiv
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Conj

@[expose] public section

/-! # Explicit interval actions and their words -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Boundary word for an interval, in the reversed-product convention. -/
def peripheralIntervalProduct {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (a b : Fin r) : A :=
  ((List.finRange r).filter (fun j => a ≤ j ∧ j ≤ b)).reverse.map δ |>.prod

/-- Algebraic data of a signed twist about a consecutive interval.
The homomorphism acts by the displayed boundary word on that interval. -/
structure PeripheralIntervalAction {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) where
  left : Fin r
  right : Fin r
  ordered : left ≤ right
  negative : Bool
  hom : A →* A
  on_generator : ∀ j, hom (δ j) =
    if left ≤ j ∧ j ≤ right then
      (if negative then (peripheralIntervalProduct δ left right)⁻¹
        else peripheralIntervalProduct δ left right) * δ j *
      (if negative then (peripheralIntervalProduct δ left right)⁻¹
        else peripheralIntervalProduct δ left right)⁻¹
    else δ j

/-- The head acts after the tail, so the empty word acts as the identity. -/
def peripheralActionWord {A : Type} [Group A] {r : ℕ} {δ : Fin r → A} :
    List (PeripheralIntervalAction δ) → (A →* A)
  | [] => MonoidHom.id A
  | s :: w => s.hom.comp (peripheralActionWord w)

/-- An interval action fixes generators outside its specified interval. -/
theorem PeripheralIntervalAction.outside {A : Type} [Group A] {r : ℕ}
    {δ : Fin r → A} (s : PeripheralIntervalAction δ) (j : Fin r)
    (hj : ¬ (s.left ≤ j ∧ j ≤ s.right)) : s.hom (δ j) = δ j := by
  rw [s.on_generator, ite_eq_right hj]

/-- Each generator retains its own conjugacy class, including the negative sign. -/
theorem PeripheralIntervalAction.isConj {A : Type} [Group A] {r : ℕ}
    {δ : Fin r → A} (s : PeripheralIntervalAction δ) (j : Fin r) :
    IsConj (δ j) (s.hom (δ j)) := by
  rw [s.on_generator]
  split
  · exact isConj_iff.mpr ⟨(if s.negative then
      (peripheralIntervalProduct δ s.left s.right)⁻¹
      else peripheralIntervalProduct δ s.left s.right), rfl⟩
  · exact IsConj.refl _

end HodgeLean.Foundations.Program.G34Native
