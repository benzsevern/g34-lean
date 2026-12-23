module
-- shake: keep-all
public import HodgeLean.Foundations.Program.LocalSystemExteriorPower
public import HodgeLean.Foundations.Program.CycleSpreadingDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibreMarking
public import HodgeLean.Foundations.Program.TorusCohomologyDescent

/-! # The cup–wedge marking for a polarized Weil family -/

@[expose] public section

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Program

/-- The degree-`2n` marking obtained from the degree-one comparison.
Source: `weil_member_hodge_dimensions`, `TorusCohomology.cupWedgeEquiv`,
and `exteriorPowerEquiv`. -/
def weilCupWedgeMarking
    {B : Type*} [TopologicalSpace B] {n : ℕ} (P : B → wtr_Variety n)
    (hP : ∀ b, wtr_PolarizedWeil n (P b)) (V L : d1_LocalSystem B)
    (compare : ∀ b, V.fiber b ≃ₗ[ℚ] HQ (P b).X 1)
    (e : ∀ b, (⋀[ℚ]^(2 * n) (V.fiber b)) ≃ₗ[ℚ] L.fiber b)
    (b : B) : HQ (P b).X (2 * f1_weilDegree (P b)) ≃ₗ[ℚ] L.fiber b := by
  have hdegree : f1_weilDegree (P b) = n := (weil_member_hodge_dimensions (P b) (hP b)).2.1
  rw [hdegree]
  exact ((torusCohomology_cupProductOf (P b).X).cupWedgeEquiv (2 * n)).symm.trans
    ((exteriorPowerEquiv (compare b).symm (2 * n)).trans (e b))

example {B : Type*} [TopologicalSpace B] {n : ℕ} (P : B → wtr_Variety n)
    (hP : ∀ b, wtr_PolarizedWeil n (P b)) (V L : d1_LocalSystem B)
    (compare : ∀ b, V.fiber b ≃ₗ[ℚ] HQ (P b).X 1)
    (e : ∀ b, (⋀[ℚ]^(2 * n) (V.fiber b)) ≃ₗ[ℚ] L.fiber b) (b : B) :
    HQ (P b).X (2 * f1_weilDegree (P b)) ≃ₗ[ℚ] L.fiber b :=
  weilCupWedgeMarking P hP V L compare e b

set_option maxHeartbeats 400000 in
/-- Use the retained integral marking of the period fibre.
Source: van Geemen, LNM 1594, §§5.7–5.11, and `weil_marked_integralMarking`. -/
def weilPeriodIntegralMarking
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Domain (m + 1) → wtr_Variety (m + 1))
    (hmodel : P = weil_period_fibre m q hq) (b : wtr_Domain (m + 1)) :
    weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)) ≃+ b2_abelianLattice (P b).X := by
  subst P
  exact @weil_marked_integralMarking (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))
    _ (weil_period_fibre._proof_1 m) (weil_period_fibre._proof_2 m)
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) b))
    (weil_period_fibre._proof_3 m q hq b) (weil_period_E (weil_period_diag m q))
    (weil_period_fibre._proof_4 m q hq b) weil_period_omega.toAddMonoidHom
    (weil_period_fibre._proof_6 m) (weil_period_fibre._proof_9 m q b)

example (m : ℕ) (q : ℚ) (hq : 0 < q) (b : wtr_Domain (m + 1)) :
    weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)) ≃+
      b2_abelianLattice (weil_period_fibre m q hq b).X :=
  weilPeriodIntegralMarking m q hq _ rfl b

end HodgeLean.Foundations.Program
