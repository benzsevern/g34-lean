module

public import HodgeLean.Adapters.DegreeOneLatticeDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization
import HodgeLean.Foundations.Program.RelativeTorusAbelianLattice
import all HodgeLean.Foundations.Library.Families.ThetaAmpleUniformization

/-! # Independent checks on the B2.3 cover and period equations -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointedChecks

/-- The canonical marking satisfies the cover, period and real-loop equations in its existing
exponential coordinates.
Source: Severn, G34 v1.5, §6, proof of `thm:transfer` (marked fibres, checked against source).
The calculation uses the coordinates in `ThetaAmpleComparison.markedUniformization` and
`FLTComplexAdaptersProofs.markedUniformization_cover_aux`. -/
theorem canonicalCover_latticeLoops_check
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    let u := markedUniformization X
    ∃ (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
      (c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ)),
      (∀ z, u.cover z = (complexExponential X (dim X.left) (c z)).toMul) ∧
      (∀ l : abelianPeriodLattice X, c (b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) = l.val) ∧
      ∀ (l : abelianPeriodLattice X) (r : ℝ),
        u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) =
          abelianLatticeLoop X l (r : UnitAddCircle) := by
  let d := dim X.left
  let marking : (Fin (2 * d) → ℤ) ≃ₗ[ℤ] b2_abelianLattice X :=
    (complexExponentialLatticeBasis X d).equivFun.symm
  let eval := (b2_abelianEval X).comp (marking.toLinearMap.baseChange ℂ)
  let F := LinearMap.ker eval
  have hsurj : Function.Surjective eval :=
    (b2a_eval_surjective X).comp (marking.baseChange ℤ ℂ).surjective
  let coordinates : b5_V (Fin (2 * d) → ℤ) F ≃L[ℂ] (Fin d → ℂ) :=
    ((b2_coord _).symm.trans (eval.quotKerEquivOfSurjective hsurj)).toContinuousLinearEquiv
  have hperiod (l : abelianPeriodLattice X) :
      coordinates (b5_lattice (Fin (2 * d) → ℤ) F (marking.symm l)) = l.val := by
    change eval.quotKerEquivOfSurjective hsurj
      ((b2_coord _).symm ((b2_coord _) (F.mkQ (1 ⊗ₜ[ℤ] (marking.symm l))))) = _
    rw [LinearEquiv.symm_apply_apply]
    change b2_abelianEval X ((1 : ℂ) ⊗ₜ[ℤ] (marking (marking.symm l))) = _
    rw [LinearEquiv.apply_symm_apply, b2a_eval_tmul, one_smul]
  refine ⟨marking.symm.toAddEquiv, coordinates, fun _ ↦ rfl, hperiod, ?_⟩
  intro l r
  change (complexExponential X d
    (coordinates ((r : ℂ) • b5_lattice (Fin (2 * d) → ℤ) F (marking.symm l)))).toMul = _
  rw [map_smul, hperiod, Complex.coe_smul, complexExponential_smul]
  rfl

/-- Composing a marking with negation changes the image of each nonzero period under its original
cover coordinates.
Source: Severn, G34 v1.5, §6, proof of `thm:transfer` (marked fibres, checked against source).
The check uses linearity of `b5_lattice` and of the cover coordinate change. -/
theorem negatedMarking_latticeValue_ne_check
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ))
    (l : abelianPeriodLattice X) (hl : l.val ≠ 0)
    (hc : c (b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) = l.val) :
    c (b5_lattice (Fin u.rank → ℤ) u.filtration ((ν.trans (AddEquiv.neg _)) l)) ≠ l.val := by
  change c (b5_lattice (Fin u.rank → ℤ) u.filtration (-ν l)) ≠ l.val
  rw [map_neg, map_neg, hc]
  intro h
  apply hl
  funext i
  exact CharZero.neg_eq_self_iff.mp (congrFun h i)

#print axioms canonicalCover_latticeLoops_check
#print axioms negatedMarking_latticeValue_ne_check

end HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointedChecks
