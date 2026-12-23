module

public import HodgeLean.Foundations.LefschetzOneOne.RingedDefs
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public section

/-! # Complex-point detection of regular sections -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Every nonempty Zariski open has a complex point over it. -/
theorem exists_complexPoint_overOpen (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom]
    (U : X.left.Opens) (hU : (U : Set X.left).Nonempty) :
    ∃ z : ComplexPoint X, z.underlying ∈ U := by
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxU, hx⟩ := nonempty_inter_closedPoints hU U.2.isLocallyClosed
  let w := (pointEquivClosedPoint X.hom).symm ⟨x, hx⟩
  let z : ComplexPoint X := Over.homMk w.1 w.2
  refine ⟨z, ?_⟩
  have hz : z.underlying = x := by
    exact pointOfClosedPoint_apply X.hom x hx _
  rwa [hz]

/-- Evaluation at all complex points detects zero regular sections on every open. -/
theorem regularSection_eq_zero_of_evaluate_eq_zero (X : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [IsReduced X.left] (U : X.left.Opens)
    (s : Γ(X.left, U)) (hs : ∀ z : ComplexPoint X, z.underlying ∈ U →
      Point.evaluate U s z = 0) : s = 0 := by
  apply eq_zero_of_basicOpen_eq_bot s
  by_contra h
  obtain ⟨z, hz⟩ := exists_complexPoint_overOpen X (X.left.basicOpen s)
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp h)
  have hzU : z.underlying ∈ U := X.left.basicOpen_le s hz
  have hn := (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero s z hzU).1 hz
  exact hn (hs z hzU)

/-- The holomorphic realization of regular sections is injective on every Zariski open. -/
theorem regularToHolomorphic_injective (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (U : X.left.Opens) :
    Function.Injective (regularToHolomorphic X U) := by
  intro s t h
  apply sub_eq_zero.mp
  apply regularSection_eq_zero_of_evaluate_eq_zero X U (s - t)
  intro z hz
  have he := congrArg (fun f ↦ f.1 ⟨z, hz⟩) h
  change Point.evaluate U s z = Point.evaluate U t z at he
  rw [← Point.evaluationHom_apply U ⟨z, hz⟩ (s - t), map_sub,
    Point.evaluationHom_apply, Point.evaluationHom_apply, he, sub_self]

#print axioms exists_complexPoint_overOpen
#print axioms regularSection_eq_zero_of_evaluate_eq_zero
#print axioms regularToHolomorphic_injective
end HodgeLean.Foundations.LefschetzOneOne
