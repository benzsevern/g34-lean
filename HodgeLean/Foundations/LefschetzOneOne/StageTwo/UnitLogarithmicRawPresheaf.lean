module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicRawOneProduct
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.HolomorphicRawOneRestriction

@[expose] public section

/-! The actual raw logarithmic cochain morphism on the holomorphic unit presheaf. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual normalized logarithmic values define an additive presheaf morphism from holomorphic units to raw rational singular one-cochains.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
def unitLogarithmicRawCochainPresheaf (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    (unitSheaf (Analytic.f4_analytification X).atlas.holSheafRing).obj ⟶
      singularCochainPresheaf ℚ (TopCat.of (ComplexPoint X)) 1 where
  app U := AddCommGrpCat.ofHom
    { toFun := fun a => holomorphicUnitRawOneCochain X U.unop a.toMul
      map_zero' := by
        change holomorphicUnitRawOneCochain X U.unop 1 = 0
        have h := holomorphicUnitRawOneCochain_mul X U.unop 1 1
        have hz : holomorphicUnitRawOneCochain X U.unop 1 +
            holomorphicUnitRawOneCochain X U.unop 1 =
            holomorphicUnitRawOneCochain X U.unop 1 + 0 := by
          simpa only [one_mul, add_zero] using h.symm
        exact add_left_cancel hz
      map_add' := fun a b => holomorphicUnitRawOneCochain_mul X U.unop a.toMul b.toMul }
  naturality {U V} i := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    exact (holomorphicUnitRawOneCochain_restrict X i.unop a.toMul).symm

#print axioms unitLogarithmicRawCochainPresheaf
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
