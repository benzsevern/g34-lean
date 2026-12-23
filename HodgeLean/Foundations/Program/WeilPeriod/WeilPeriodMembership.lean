module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodPolarized
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedDiscriminant
public import HodgeLean.Foundations.Program.WeilPeriod.WeilTraceDeterminant

@[expose] public section

/-! Hermitian discriminants and membership for the retained balanced period fibres. -/
noncomputable section
set_option maxRecDepth 8000
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.HermitianForm HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The geometric discriminant retains the integral model's determinant norm class.
Source: van Geemen, LNM 1594, §§5.4–5.11; Birkenhake–Lange, §§9.4–9.6. -/
theorem weil_period_discriminant (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ))
    (τ : wtr_Domain (m + 1)) :
    wtr_disc (weil_period_polarized m q hq τ) =
      (((-1 : ℚˣ) ^ (m + 1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) := by
  have htransport := weil_marked_discriminant (weil_period_Lattice (Fin (m+1) ⊕ Fin (m+1)))
      (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
      (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
      (weil_period_E (weil_period_diag m q))
      (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
        (weil_period_normalization_sign m q hq) τ)
      weil_period_omega.toAddMonoidHom
      (fun x => LinearMap.congr_fun weil_period_omega_square x)
      (fun x hx => weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩) (weil_period_E_omega _)
  have htrace := weil_trace_dual_discriminant (weil_period_diag m q)
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m+1) τ))
    (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
      (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
    (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
      (weil_period_normalization_sign m q hq) τ)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; exact ⟨m+1, rfl⟩)
    (fun i => by exact_mod_cast weil_period_diag_ne m q hq i)
  exact htransport.trans (htrace.trans (weil_period_determinant_class m q hq))

set_option maxHeartbeats 400000 in
/-- Membership follows from the original graph, dual action and integral polarization.
Source: van Geemen, LNM 1594, §§5.4–5.11. -/
theorem weil_period_member (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ))
    (τ : wtr_Domain (m + 1)) :
    wtr_IsMember (m + 1)
      (((-1 : ℚˣ) ^ (m + 1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0))
      (weil_period_fibre m q hq τ) :=
  ⟨weil_period_polarized m q hq τ, weil_period_discriminant m q hq τ⟩

#print axioms weil_period_discriminant
#print axioms weil_period_member

end HodgeLean.Foundations.Program
