module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicQuadraticMatrix
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicUnitary
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicDimension
public import HodgeLean.Foundations.Program.G34Native.ParabolicCellularSimilarity

@[expose] public section

/-! # Dimensions at every actual printed Nielsen tuple -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Matrix conjugacy in the prescribed class lifts to conjugacy in the faithful group.
Source: G34 v1.5, Section 9 and Appendix A; `printedMatrix_range`. -/
theorem printedNielsen_conjugate (g : Fin 20 → PrintedReflectionGroup)
    (hg : g34h_Nielsen (fun i => printedMatrix (g i))) (i : Fin 20) :
    ∃ h : PrintedReflectionGroup, g i = h * printedGenerator 0 * h⁻¹ := by
  obtain ⟨k, hk, k', hk', hkk', hi⟩ := hg.1 i
  change k ∈ (g34h_G : Set _) at hk
  change k' ∈ (g34h_G : Set _) at hk'
  rw [← printedMatrix_range] at hk hk'
  obtain ⟨h, rfl⟩ := hk
  obtain ⟨h', rfl⟩ := hk'
  have hh : h * h' = 1 := by
    apply printedMatrix_injective
    rw [map_mul, map_one]
    exact hkk'
  have hh' : h' = h⁻¹ := by
    have he := congrArg (fun k => h⁻¹ * k) hh
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_one] using he
  refine ⟨h, ?_⟩
  apply printedMatrix_injective
  rw [map_mul, map_mul, printedGenerator_matrix, ← hh']
  exact hi

/-- The coefficient-field reflection representation has no invariant vector.
Source: G34 v1.5, Appendix A, the nontrivial central cubic scalar. -/
theorem printedParabolic_invariants : pc_invariants printedParabolicRepresentation = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hh := (Submodule.mem_iInf _).mp hx printedQuadraticScalar
  change (printedParabolicRepresentation printedQuadraticScalar - 1) *ᵥ x = 0 at hh
  rw [printedParabolicQuadraticScalar_matrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hh
  have hw : g34b_ω ≠ 1 := by
    intro hw
    have he := parabolic_omega_relation
    rw [hw] at he
    norm_num at he
  change x = 0
  funext i
  have hi := congrFun hh i
  change g34b_ω * x i - x i = 0 at hi
  have hm : (g34b_ω - 1) * x i = 0 := by linear_combination hi
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hw)

/-- Every local fixed space at any retained Nielsen tuple has dimension five.
Source: G34 v1.5, Appendix A, reflection conjugacy and rank one. -/
theorem printedNielsen_localFixed (g : Fin 20 → PrintedReflectionGroup)
    (hg : g34h_Nielsen (fun i => printedMatrix (g i))) (i : Fin 20) :
    Module.finrank ParabolicK (pc_localFixed (pc_tuple printedParabolicRepresentation g) i) = 5 := by
  obtain ⟨h, hh⟩ := printedNielsen_conjugate g hg i
  have hdet (k : PrintedReflectionGroup) : (printedParabolicRepresentation k).det ≠ 0 := by
    have hd : (printedParabolicRepresentation k).det *
        (printedParabolicRepresentation k⁻¹).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hd
  have he : printedParabolicRepresentation (g i) - 1 =
      printedParabolicRepresentation h *
        (printedParabolicRepresentation (printedGenerator 0) - 1) *
          printedParabolicRepresentation h⁻¹ := by
    have hm : printedParabolicRepresentation h * printedParabolicRepresentation h⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [hh, map_mul, map_mul, mul_sub, sub_mul, mul_one, hm]
  have hr : (printedParabolicRepresentation (g i) - 1).rank = 1 := by
    rw [he, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (hdet h⁻¹),
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (hdet h),
      printedParabolicRepresentation_generator]
    exact g34h_rank_refl_sub_one _ parabolic_omega_relation 0
  have heq := (Matrix.toLin' (printedParabolicRepresentation (g i) - 1)).finrank_range_add_finrank_ker
  change (printedParabolicRepresentation (g i) - 1).rank + _ = _ at heq
  rw [hr, Module.finrank_fin_fun] at heq
  change Module.finrank ParabolicK
    (LinearMap.ker (Matrix.toLin' (printedParabolicRepresentation (g i) - 1))) = 5
  exact Nat.add_left_cancel (show 1 + _ = 1 + 5 from heq)

/-- Actual equivariant cellular cohomology has dimension eight at every printed Nielsen tuple.
Source: G34 v1.5, Proposition 7.1; the general parabolic dimension formula. -/
theorem printedNielsen_cellular_finrank (g : Fin 20 → PrintedReflectionGroup)
    (hg : g34h_Nielsen (fun i => printedMatrix (g i))) :
    Module.finrank ParabolicK (hg_eqH1 printedParabolicRepresentation g) = 8 := by
  have hn := printedMatrix_nielsen hg
  have hd := pc_finrank_nielsen printedParabolicRepresentation g 1 hn.1 hn.2
    (by simp) printedParabolicRepresentation_unitary
  rw [printedParabolic_invariants, finrank_bot] at hd
  simp only [printedNielsen_localFixed g hg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hd
  have hp : Module.finrank ParabolicK (pc_Vpar (pc_tuple printedParabolicRepresentation g)) = 8 := by
    norm_num at hd
    omega
  rw [← (parabolicCellularEquiv printedParabolicRepresentation g hn.1).finrank_eq]
  exact hp

#print axioms printedNielsen_conjugate
#print axioms printedParabolic_invariants
#print axioms printedNielsen_localFixed
#print axioms printedNielsen_cellular_finrank
end HodgeLean.Foundations.Program.G34Native
