module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilTraceDualBasis
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodDeterminant

@[expose] public section

/-! Discriminant comparison of an even-rank integral trace model and its rational dual. -/
noncomputable section
open scoped TensorProduct
open HodgeLean.Foundations.WeilHermitian HodgeLean.Foundations.HermitianForm
open HodgeLean.Foundations.AppellHumbert
namespace HodgeLean.Foundations.Program
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (d : ι → ℤ)
variable (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι))
  (hF : b2_IsWeightOne (weil_period_Lattice ι) F)
  (hE : b2_IsRiemannForm (weil_period_Lattice ι) F (weil_period_E d))

set_option maxHeartbeats 400000 in
/-- The rational dual trace form has diagonal Hermitian Gram entries minus the original entries.
Source: van Geemen, LNM 1594, §5.4; Birkenhake–Lange, §9.6. -/
theorem weil_trace_dual_gram :
    gramDetℚ (weilHermitian (b2b_dualForm (weil_period_Lattice ι) (weil_period_E d))
      (weil_trace_dualAction (ι := ι)) (weil_trace_dualForm_action_skew d F hF hE))
      (weil_trace_dualBasis d F hF hE) = ∏ i, -(d i : ℚ) := by
  have hm : LinearMap.toMatrix₂ (weil_trace_dualBasis d F hF hE)
      (weil_trace_dualBasis d F hF hE)
      (weilHermitian (b2b_dualForm (weil_period_Lattice ι) (weil_period_E d))
        (weil_trace_dualAction (ι := ι)) (weil_trace_dualForm_action_skew d F hF hE)) =
      LinearMap.toMatrix₂ (Pi.basisFun _ ι) (Pi.basisFun _ ι)
        (diagForm (a := -3) (b := 0) (fun i => -(d i : ℚ))) := by
    rw [toMatrix₂_diagForm]
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix₂_apply, weil_trace_weilHermitian_basis]
    simp only [Matrix.diagonal_apply]
    split_ifs <;> rfl
  unfold gramDetℚ gramDet
  rw [hm]
  exact gramDetℚ_diagForm _

set_option maxHeartbeats 400000 in
/-- In even rank the rational dual model has the original Hermitian determinant class.
Source: van Geemen, LNM 1594, §5.4, determinant modulo norms. -/
theorem weil_trace_dual_discriminant (heven : Even (Fintype.card ι))
    (hd : ∀ i, (d i : ℚ) ≠ 0) :
    weilDetClass (b2b_dualForm (weil_period_Lattice ι) (weil_period_E d))
      (weil_trace_dualAction (ι := ι)) (weil_trace_dualForm_action_skew d F hF hE)
      (weil_trace_dualForm_alt d F hF hE) (weil_trace_dualForm_nondegenerate d F hF hE) =
    detClass (diagForm (a := -3) (b := 0) (fun i => (d i : ℚ)))
      (diagForm_isSymm _) (diagForm_nondegenerate hd) := by
  unfold weilDetClass
  rw [detClass_eq _ _ (weil_trace_dualBasis d F hF hE),
    detClass_eq _ _ (Pi.basisFun _ ι)]
  apply congrArg (fun u : ℚˣ =>
    (u : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)))
  apply Units.ext
  change gramDetℚ _ (weil_trace_dualBasis d F hF hE) = gramDetℚ _ (Pi.basisFun _ ι)
  rw [weil_trace_dual_gram, gramDetℚ_diagForm]
  have hnegprod : (∏ i, -(d i : ℚ)) = ∏ i, (-1 : ℚ) * (d i : ℚ) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [hnegprod, Finset.prod_mul_distrib, Finset.prod_const]
  simp only [Finset.card_univ, heven.neg_one_pow, one_mul]

#print axioms weil_trace_dual_gram
#print axioms weil_trace_dual_discriminant
end HodgeLean.Foundations.Program
