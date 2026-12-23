module

public import HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointedProofs

/-! # Pointed comparison of marked and exponential covers (B2.3)

The statement gives the linear coordinate change from the marked cover to the exponential cover
from the equations for the marked lattice loops. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointed

/-- The marked cover has pointed exponential coordinates that carry each marked lattice vector to
its prescribed exponential period.
Source: Severn, G34 v1.5, §6, proof of `thm:transfer`, TeX line 371 (checked against source).
The comparison of the two covers is a separate analytic step. -/
theorem exists_pointedCoverEquiv_of_latticeLoops
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X)
    (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (hloop : ∀ (l : abelianPeriodLattice X) (r : ℝ),
      u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) =
        abelianLatticeLoop X l (r : UnitAddCircle)) :
    ∃ c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ),
      (∀ z, u.cover z = (complexExponential X (dim X.left) (c z)).toMul) ∧
      ∀ l : abelianPeriodLattice X, c (b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) = l.val :=
  FLTComplexAdaptersPointedProofs.exists_pointedCoverEquiv_of_latticeLoops_aux X u ν hloop

#print axioms exists_pointedCoverEquiv_of_latticeLoops

end HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointed
