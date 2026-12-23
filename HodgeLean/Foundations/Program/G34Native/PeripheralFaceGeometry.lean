module

public import HodgeLean.Foundations.Program.G34Native.PeripheralTriangleAssembly

@[expose] public section

/-! # Regular faces of the peripheral base triangles -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native
namespace PeripheralBaseCells
variable {r : ℕ} {b : Fin r → OnePoint ℂ}
  {y : {z : OnePoint ℂ // z ∉ Set.range b}}
  {γ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
  (B : PeripheralBaseCells b y γ)

theorem face_zero_regular (τ : hg2_Tri Unit r) (t : unitInterval) (ht : t ≠ 0) :
    hg5_face (B.base.tri τ) 0 t ∉ Set.range b := by
  apply B.interior_avoid τ
  change (StdSimplex.map (0 : Fin 3).succAbove
    (StdSimplex.homeomorphI.symm t)).weights 1 < 1
  have ht' : (0 : ℝ) < t :=
    lt_of_le_of_ne t.2.1 (fun h => ht (Subtype.ext h.symm))
  rw [hg5_face_w]
  simp only [Fin.reduceEq, and_self, true_and, false_and, and_false, true_or, false_or,
    or_false, ↓reduceIte]
  linarith

theorem face_one_regular (τ : hg2_Tri Unit r) (t : unitInterval) :
    hg5_face (B.base.tri τ) 1 t ∉ Set.range b := by
  apply B.interior_avoid τ
  change (StdSimplex.map (1 : Fin 3).succAbove
    (StdSimplex.homeomorphI.symm t)).weights 1 < 1
  rw [hg5_face_w]
  norm_num

theorem face_two_regular (τ : hg2_Tri Unit r) (t : unitInterval) (ht : t ≠ 1) :
    hg5_face (B.base.tri τ) 2 t ∉ Set.range b := by
  apply B.interior_avoid τ
  change (StdSimplex.map (2 : Fin 3).succAbove
    (StdSimplex.homeomorphI.symm t)).weights 1 < 1
  have ht' : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
  rw [hg5_face_w]
  simp only [Fin.reduceEq, and_self, true_and, false_and, and_false, true_or, false_or,
    or_false, ↓reduceIte]
  linarith

#print axioms face_zero_regular
#print axioms face_one_regular
#print axioms face_two_regular
end PeripheralBaseCells
end HodgeLean.Foundations.Program.G34Native
