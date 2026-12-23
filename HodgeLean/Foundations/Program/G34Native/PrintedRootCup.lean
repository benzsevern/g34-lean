module

public import HodgeLean.Foundations.Program.G34Native.PrintedRootCharacter
public import HodgeLean.Foundations.Program.G34Native.PrintedCoordinateCup

@[expose] public section

/-! # The exact cup normalization of the retained root functional -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

private theorem fundEval_sum {G K η : Type} [Fintype G] [Field K] [Fintype η]
    {r : ℕ} (f : η → hg_Tri G r → K) :
    hg_fundEval (fun τ => ∑ j, f j τ) = ∑ j, hg_fundEval (f j) := by
  simp only [hg_fundEval, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i : Fin r, ∑ j : η, ∑ x : G,
        (f j (Sum.inl (i, x)) - f j (Sum.inr (i, x))) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem fundEval_mul {G K : Type} [Fintype G] [Field K] {r : ℕ}
    (c : K) (f : hg_Tri G r → K) :
    hg_fundEval (fun τ => c * f τ) = c * hg_fundEval f := by
  simp only [hg_fundEval, mul_sub, Finset.mul_sum]

/-- Pairing the two equivariant cochains with the first printed root gives the
full reflection cup form with coefficient one: its norm six cancels the Schur
factor one sixth.
Source: G34 v1.5, Proposition 7.1, Step 3 and Appendix A;
Serre, Linear Representations of Finite Groups, §2.2. -/
theorem printedRootFunctional_cup {r : ℕ} (g : Fin r → PrintedReflectionGroup)
    (α β : hg_Edge PrintedReflectionGroup r → Fin 6 → ParabolicK)
    (hα : α ∈ hg_eqCochain1 printedParabolicRepresentation)
    (hβ : β ∈ hg_eqCochain1 printedParabolicRepresentation) :
    hg_fundEval (fun τ => star (printedRootFunctional (α (hg_face2 τ))) *
      printedRootFunctional (β (hg_face0 g τ))) = hg4_cupForm g 1 α β := by
  let w := g34h_root (-1 - g34b_ω) 0
  have hp (x y : Fin 6 → ParabolicK) :
      star (printedRootFunctional x) * printedRootFunctional y =
        ∑ i, ∑ j, (star (w i) * w j) * (star (x i) * y j) := by
    change star (∑ i, w i * x i) * (∑ j, w j * y j) = _
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hp, fundEval_sum, fundEval_mul]
  change (∑ i, ∑ j, (star (w i) * w j) * hg6_coordCup g i j α β) = _
  simp only [printedCoordinateCup_schur g α β hα hβ, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hn : (∑ i, star (w i) * w i) = (6 : ParabolicK) := by
    decide +kernel
  rw [← Finset.sum_mul, hn]
  have h6 : (6 : ParabolicK) ≠ 0 := by norm_num
  rw [← mul_assoc, mul_inv_cancel₀ h6, one_mul]

#print axioms fundEval_sum
#print axioms fundEval_mul
#print axioms printedRootFunctional_cup
end HodgeLean.Foundations.Program.G34Native
