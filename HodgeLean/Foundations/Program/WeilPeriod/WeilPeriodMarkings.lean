module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodMarkingDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedFibreMarking
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodMembership

@[expose] public section

noncomputable section
set_option maxRecDepth 8000
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program
variable (m : ℕ) (q : ℚ) (hq : 0 < q) (τ : wtr_Domain (m+1))
local notation "Λ" => weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1))
local notation "F" => weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ)
local notation "E" => weil_period_E (weil_period_diag m q)
local notation "P" => weil_period_fibre m q hq τ
set_option maxHeartbeats 200000 in
/-- The complex marking factors through the fixed rational dual lattice.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_period_marking_fixed (x : ℂ ⊗[ℤ] Λ) :
    weil_period_homologyEquiv m q hq τ x =
      (LinearEquiv.baseChange ℚ ℂ _ _ (weil_period_cohomologyEquiv m q hq τ))
        (b2bpol_musical Λ E x) := by
  have hh := @weil_marked_homologyCohomology_fixed Λ _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m) F (weil_period_fibre._proof_3 m q hq τ) E (weil_period_fibre._proof_4 m q hq τ) weil_period_omega.toAddMonoidHom (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q τ) x
  exact hh

set_option maxHeartbeats 200000 in
/-- The same marking preserves the real structure.
Source: Birkenhake–Lange, §§1.2–1.3. -/
theorem weil_period_marking_conj (x : ℂ ⊗[ℤ] Λ) :
    weil_period_homologyEquiv m q hq τ (b2_conj Λ x) =
      HodgeBlocks.sigmaQ _ (weil_period_homologyEquiv m q hq τ x) := by
  have hh := @weil_marked_homologyCohomology_conj Λ _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m) F (weil_period_fibre._proof_3 m q hq τ) E (weil_period_fibre._proof_4 m q hq τ) weil_period_omega.toAddMonoidHom (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q τ) x
  exact hh

set_option maxHeartbeats 200000 in
/-- The dual action reverses the eigenvalue of the integral quadratic generator.
Source: Birkenhake–Lange, §§2.2, 9.4–9.6. -/
theorem weil_period_marking_action (x : ℂ ⊗[ℤ] Λ) :
    weil_period_homologyEquiv m q hq τ (weil_period_omegaC x) =
      -((P).W.J.baseChange ℂ) (weil_period_homologyEquiv m q hq τ x) := by
  apply @weil_marked_homologyCohomology_intertwines Λ _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m) F (weil_period_fibre._proof_3 m q hq τ) E (weil_period_fibre._proof_4 m q hq τ) weil_period_omega.toAddMonoidHom (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q τ)
  exact weil_period_E_omega _

set_option maxHeartbeats 200000 in
/-- The marking carries the retained graph onto the geometric Hodge plane.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_period_marking_F :
    (F).map (weil_period_homologyEquiv m q hq τ).toLinearMap = b60c_F P := by
  have hh := @weil_marked_homologyCohomology_F Λ _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m) F (weil_period_fibre._proof_3 m q hq τ) E (weil_period_fibre._proof_4 m q hq τ) weil_period_omega.toAddMonoidHom (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q τ)
  exact hh

set_option maxHeartbeats 200000 in
/-- The integral trace form is the geometric polarization form in this marking.
Source: Birkenhake–Lange, §§2.2, 9.4–9.6. -/
theorem weil_period_marking_form (x y : ℂ ⊗[ℤ] Λ) :
    (polarizationForm (torusCohomology_cupProductOf (P).X)
      (weil_period_polarized m q hq τ).nondegenerate).baseChange ℂ
      (weil_period_homologyEquiv m q hq τ x) (weil_period_homologyEquiv m q hq τ y) =
      (E).baseChange ℂ x y := by
  have hh := @weil_marked_homologyCohomology_form Λ _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m) F (weil_period_fibre._proof_3 m q hq τ) E (weil_period_fibre._proof_4 m q hq τ) weil_period_omega.toAddMonoidHom (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q τ) x y
  exact hh

#print axioms weil_period_cohomologyEquiv
#print axioms weil_period_homologyEquiv
#print axioms weil_period_marking_fixed
#print axioms weil_period_marking_conj
#print axioms weil_period_marking_action
#print axioms weil_period_marking_F
#print axioms weil_period_marking_form
end HodgeLean.Foundations.Program
