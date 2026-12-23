module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodMembership
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberMarking
public import HodgeLean.Foundations.Program.UniversalFamilyB60cPeriod
public import HodgeLean.Papers.WeilTransfer

@[expose] public section

/-! Rational action and polarization markings from the shared balanced Hermitian model. -/
noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.HermitianForm HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Two balanced members of the same model class have a rational polarized action marking.
The marking is not asserted to respect the Hodge plane at the specified period point.
Source: Landherr, Abh. Math. Sem. Hamburg 11 (1936), 245–248;
van Geemen, LNM 1594, §§5.4–5.11. -/
theorem weil_members_rational_marking (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ))
    (P Q : wtr_Variety (m+1))
    (hP : wtr_IsMember (m+1)
      (((-1 : ℚˣ) ^ (m+1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) P)
    (hQ : wtr_IsMember (m+1)
      (((-1 : ℚˣ) ^ (m+1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) Q) :
    ∃ e : HQ P.X 1 ≃ₗ[ℚ] HQ Q.X 1,
      (∀ x, e (P.W.J x) = Q.W.J (e x)) ∧
      exteriorPower.map 2 e.toLinearMap
        (polarizationVec (torusCohomology_cupProductOf P.X) P.pol) =
        polarizationVec (torusCohomology_cupProductOf Q.X) Q.pol := by
  obtain ⟨eP, heP⟩ := weil_member_model_marking m q hq P hP
  obtain ⟨eQ, heQ⟩ := weil_member_model_marking m q hq Q hQ
  let e := eP.trans eQ.symm
  refine ⟨b60c_rationalMarking P Q e, b60c_rationalMarking_action P Q e, ?_⟩
  letI := (torusCohomology_cupProductOf P.X).finite
  letI := (torusCohomology_cupProductOf Q.X).finite
  apply b60c_bivector_map_of_dualForm _ hP.polarized.nondegenerate hQ.polarized.nondegenerate
  intro x y
  have hh : weil_member_hermitian Q hQ.polarized
      (e ((WithJ.equiv (b60c_J P)).symm x))
      (e ((WithJ.equiv (b60c_J P)).symm y)) =
      weil_member_hermitian P hP.polarized
        ((WithJ.equiv (b60c_J P)).symm x) ((WithJ.equiv (b60c_J P)).symm y) := by
    rw [← heQ]
    change diagForm (weil_model_diagonal m q)
      (eQ (eQ.symm (eP _))) (eQ (eQ.symm (eP _))) = _
    rw [eQ.apply_symm_apply, eQ.apply_symm_apply, heP]
  exact congrArg QuadraticAlgebra.im hh

set_option maxHeartbeats 400000 in
/-- Every balanced member has a rational polarized marking from the specified period fibre.
Source: Landherr 1936, 245–248; van Geemen, LNM 1594, §§5.4–5.11. -/
theorem weil_period_rational_marking (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ))
    (τ : wtr_Domain (m+1)) (P : wtr_Variety (m+1))
    (hP : wtr_IsMember (m+1)
      (((-1 : ℚˣ) ^ (m+1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) P) :
    ∃ e : HQ (weil_period_fibre m q hq τ).X 1 ≃ₗ[ℚ] HQ P.X 1,
      (∀ x, e ((weil_period_fibre m q hq τ).W.J x) = P.W.J (e x)) ∧
      exteriorPower.map 2 e.toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq τ).X)
          (weil_period_fibre m q hq τ).pol) =
        polarizationVec (torusCohomology_cupProductOf P.X) P.pol :=
  weil_members_rational_marking m q hq _ P (weil_period_member m q hq τ) hP

#print axioms weil_members_rational_marking
#print axioms weil_period_rational_marking
end HodgeLean.Foundations.Program
