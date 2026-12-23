module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilLandherrModel
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberInvariants

@[expose] public section

/-! Rational Hermitian markings of members in every balanced Weil moduli problem. -/
noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.Program

/-- Every member with the model invariants has a quadratic-linear Hermitian marking.
Source: Landherr, Abh. Math. Sem. Hamburg 11 (1936), 245–248; van Geemen, LNM 1594, §5.4. -/
theorem weil_member_model_marking (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ))
    (P : wtr_Variety (m + 1))
    (hP : wtr_IsMember (m + 1)
      (((-1 : ℚˣ) ^ (m + 1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) P) :
    ∃ e : b60c_V P ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
      (Fin (m + 1) ⊕ Fin (m + 1) → QuadraticAlgebra ℚ (-3) 0),
      ∀ x y, diagForm (weil_model_diagonal m q) (e x) (e y) =
        weil_member_hermitian P hP.polarized x y := by
  let hT := torusCohomology_cupProductOf P.X
  letI := hT.finite
  apply weil_landherr_model m q hq (b60c_V P) _
    (WeilHermitian.isSymm_weilHermitian (isAlt_polarizationForm hT hP.polarized.nondegenerate))
    (WeilHermitian.nondegenerate_weilHermitian
      (nondegenerate_polarizationForm hT hP.polarized.nondegenerate))
    (weil_member_rank P hP.polarized) (weil_member_signature P hP.polarized)
    (weil_member_determinant P hP)

#print axioms weil_member_model_marking

end HodgeLean.Foundations.Program
