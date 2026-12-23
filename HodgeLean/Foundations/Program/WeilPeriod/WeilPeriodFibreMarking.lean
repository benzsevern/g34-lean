module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodMarkings

@[expose] public section

noncomputable section
set_option maxRecDepth 8000
set_option maxRecDepth 8000
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program
variable (m : ℕ) (q : ℚ) (hq : 0 < q) (τ υ : wtr_Domain (m+1))

set_option maxHeartbeats 400000 in
/-- Compare retained fibres through their common rational dual lattice.
Source: Birkenhake–Lange, §§1.2–1.3, 9.4–9.6. -/
def weil_period_fibreMarking :
    HQ (weil_period_fibre m q hq τ).X 1 ≃ₗ[ℚ] HQ (weil_period_fibre m q hq υ).X 1 :=
  (weil_period_cohomologyEquiv m q hq τ).symm.trans
    (weil_period_cohomologyEquiv m q hq υ)

set_option maxHeartbeats 400000 in
/-- Fibre comparison commutes with the common complex homology marking.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_period_fibreMarking_comparison
    (x : ℂ ⊗[ℤ] weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))) :
    (LinearEquiv.baseChange ℚ ℂ _ _ (weil_period_fibreMarking m q hq τ υ))
      (weil_period_homologyEquiv m q hq τ x) = weil_period_homologyEquiv m q hq υ x := by
  rw [weil_period_marking_fixed m q hq τ x, weil_period_marking_fixed m q hq υ x]
  simp only [weil_period_fibreMarking, LinearEquiv.baseChange_trans, LinearEquiv.baseChange_symm,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 400000 in
/-- Fibre comparison preserves the retained quadratic action.
Source: Birkenhake–Lange, §§1.2–1.3, 9.4–9.6. -/
theorem weil_period_fibreMarking_action (x : HQ (weil_period_fibre m q hq τ).X 1) :
    weil_period_fibreMarking m q hq τ υ ((weil_period_fibre m q hq τ).W.J x) =
      (weil_period_fibre m q hq υ).W.J (weil_period_fibreMarking m q hq τ υ x) := by
  unfold weil_period_fibreMarking weil_period_cohomologyEquiv
  exact @weil_marked_fibreMarking_action (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))) _
    (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m)
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) υ))
    (weil_period_fibre._proof_3 m q hq τ) (weil_period_fibre._proof_3 m q hq υ)
    (weil_period_E (weil_period_diag m q))
    (weil_period_fibre._proof_4 m q hq τ) (weil_period_fibre._proof_4 m q hq υ)
    weil_period_omega.toAddMonoidHom (weil_period_fibre._proof_6 m)
    (weil_period_fibre._proof_9 m q τ) (weil_period_fibre._proof_9 m q υ) x

set_option maxHeartbeats 400000 in
/-- Fibre comparison preserves the original polarization bivector.
Source: Birkenhake–Lange, §§2.2, 9.4–9.6. -/
theorem weil_period_fibreMarking_polarization :
    exteriorPower.map 2 (weil_period_fibreMarking m q hq τ υ).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
        (weil_period_fibre m q hq τ).pol) =
      polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol := by
  unfold weil_period_fibreMarking weil_period_cohomologyEquiv
  exact @weil_marked_fibreMarking_polarization (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))) _
    (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m)
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) υ))
    (weil_period_fibre._proof_3 m q hq τ) (weil_period_fibre._proof_3 m q hq υ)
    (weil_period_E (weil_period_diag m q))
    (weil_period_fibre._proof_4 m q hq τ) (weil_period_fibre._proof_4 m q hq υ)
    weil_period_omega.toAddMonoidHom (weil_period_fibre._proof_6 m)
    (weil_period_fibre._proof_9 m q τ) (weil_period_fibre._proof_9 m q υ)

#print axioms weil_period_fibreMarking
#print axioms weil_period_fibreMarking_comparison
#print axioms weil_period_fibreMarking_action
#print axioms weil_period_fibreMarking_polarization
end HodgeLean.Foundations.Program
