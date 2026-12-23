module

public import HodgeLean.Foundations.Program.RelativeTorusThetaDefs

@[expose] public section

noncomputable section

open Manifold
open scoped BigOperators ContDiff TensorProduct Topology

namespace HodgeLean.Foundations.Program

/-- Level-three sections in the trivialization with periods `Dℤᵍ + Ωℤᵍ`.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §3.1. -/
def IsNormalizedThetaSection {g : ℕ} (d : Fin g → ℕ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧
  (∀ (m : Fin g → ℤ) z, f (fun i ↦ z i + (d i : ℂ) * (m i : ℂ)) = f z) ∧
  ∀ (n : Fin g → ℤ) z,
    f (fun i ↦ z i + ∑ j, Ω i j * (n j : ℂ)) =
      Complex.exp (-3 * Real.pi * Complex.I *
        ((∑ i, ∑ j, (n i : ℂ) * Ω i j * (n j : ℂ)) + 2 * ∑ i, (n i : ℂ) * z i)) * f z

example {g : ℕ} (d : Fin g → ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    IsNormalizedThetaSection d Ω (fun _ ↦ 0) :=
  ⟨differentiable_const 0, fun _ _ ↦ rfl, fun _ _ ↦ (mul_zero _).symm⟩

end HodgeLean.Foundations.Program
