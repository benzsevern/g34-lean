module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedComplexForm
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
set_option maxHeartbeats 400000 in
/-- The rational dual-lattice marking of the retained period fibre.
Source: Birkenhake–Lange, §§1.2–1.3, 9.4–9.6. -/
abbrev weil_period_cohomologyEquiv : b2b_dual Λ ≃ₗ[ℚ] HQ (P).X 1 :=
  @weil_marked_cohomologyEquiv Λ _ (weil_period_fibre._proof_1 m)
    (weil_period_fibre._proof_2 m) F (weil_period_fibre._proof_3 m q hq τ)
    E (weil_period_fibre._proof_4 m q hq τ) weil_period_omega.toAddMonoidHom
    (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q τ)

set_option maxHeartbeats 400000 in
/-- The complex homology marking of the retained period fibre.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
abbrev weil_period_homologyEquiv : (ℂ ⊗[ℤ] Λ) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ (P).X 1) :=
  @weil_marked_homologyCohomologyEquiv Λ _ (weil_period_fibre._proof_1 m)
    (weil_period_fibre._proof_2 m) F (weil_period_fibre._proof_3 m q hq τ)
    E (weil_period_fibre._proof_4 m q hq τ) weil_period_omega.toAddMonoidHom
    (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q τ)

#print axioms weil_period_cohomologyEquiv
#print axioms weil_period_homologyEquiv
end HodgeLean.Foundations.Program
