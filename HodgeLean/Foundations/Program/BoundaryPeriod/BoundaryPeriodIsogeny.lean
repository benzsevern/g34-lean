module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedIsogeny

@[expose] public section

/-! # Isogenies from pointwise marked period comparisons -/
noncomputable section
set_option maxRecDepth 2000
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

/-- A rational Hodge marking at the specified period gives the isogeny at
that same period. This is the pointwise comparison needed by the boundary
record, rather than a selection of unrelated period coordinates.
Source: G34 v1.5, Theorem 6.2; Birkenhake--Lange, §1.2; Mumford, §18. -/
theorem boundary_isogeny_at_marked_period {n : ℕ} (P Q : wtr_Variety n)
    (e : HQ Q.X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e (Q.W.J x) = P.W.J (e x))
    (hF : (b60c_F Q).map (e.toLinearMap.baseChange ℂ) = b60c_F P)
    (hpol : exteriorPower.map 2 e.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf Q.X) Q.pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol) :
    wtr_KIsog P Q := by
  obtain ⟨N, hN, f, hf, hi, _, hJf, hpolF⟩ := weil_marked_isogeny P Q e hJ hF hpol
  refine ⟨f, hf, hi, hJf, (N : ℚ)^2, ?_, hpolF⟩
  exact pow_pos (Nat.cast_pos.mpr hN) 2

#print axioms boundary_isogeny_at_marked_period
end HodgeLean.Foundations.Program
