module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicFixed

@[expose] public section

/-! # Dimension eight of the actual printed parabolic quotient -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Every local reflection has a five-dimensional fixed space over K.
Source: G34 v1.5, Proposition 3.1 and Appendix A, rank(sᵢ-1)=1. -/
theorem printedParabolicTuple_localFixed (i : Fin 20) :
    Module.finrank ParabolicK (pc_localFixed printedParabolicTuple i) = 5 := by
  have hr : Module.finrank ParabolicK
      (LinearMap.range (Matrix.toLin' (printedParabolicTuple i - 1))) = 1 := by
    change (g34h_refl g34b_ω _ - 1).rank = 1
    exact g34h_rank_refl_sub_one _ parabolic_omega_relation _
  have h := (Matrix.toLin' (printedParabolicTuple i - 1)).finrank_range_add_finrank_ker
  rw [hr, Module.finrank_pi, Fintype.card_fin] at h
  norm_num at h
  change Module.finrank ParabolicK (LinearMap.ker
    (Matrix.toLin' (printedParabolicTuple i - 1))) = 5
  exact Nat.add_left_cancel (show 1 + _ = 1 + 5 from h)

/-- The reflection local system has parabolic cohomology of dimension eight over K.
Source: G34 v1.5, Proposition 3.1 and Lemma 9.1; the general tuple dimension formula. -/
theorem printedParabolicTuple_finrank :
    Module.finrank ParabolicK (pc_Vpar printedParabolicTuple) = 8 := by
  have h := pc_finrank_unitary printedParabolicTuple 1 printedParabolicTuple_product
    (by simp) printedParabolicTuple_unitary
  rw [printedParabolicTuple_fixed, finrank_bot] at h
  simp only [printedParabolicTuple_localFixed, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at h
  norm_num at h
  omega

#print axioms printedParabolicTuple_localFixed
#print axioms printedParabolicTuple_finrank
end HodgeLean.Foundations.Program.G34Native
