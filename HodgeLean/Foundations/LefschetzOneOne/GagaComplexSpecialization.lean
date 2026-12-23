module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRegularEvaluation

@[expose] public section

/-! # Scheme neighbourhoods detected at specializations to complex points -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Every point of a complex scheme locally of finite type specializes to a complex point. -/
theorem exists_complexPoint_specialization (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom]
    (x : X.left) : ∃ z : ComplexPoint X, Specializes x z.underlying := by
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨y, hy, hcy⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set X.left)) ⟨x, subset_closure (Set.mem_singleton x)⟩
    isClosed_closure.isLocallyClosed
  let w := (pointEquivClosedPoint X.hom).symm ⟨y, hcy⟩
  let z : ComplexPoint X := Over.homMk w.1 w.2
  have hz : z.underlying = y := pointOfClosedPoint_apply X.hom y hcy _
  refine ⟨z, ?_⟩
  rw [hz]
  exact specializes_iff_mem_closure.mpr hy

#print axioms exists_complexPoint_specialization
end HodgeLean.Foundations.LefschetzOneOne
