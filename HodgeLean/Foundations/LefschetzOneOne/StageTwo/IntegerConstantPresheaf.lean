module

public import HodgeLean.Foundations.LefschetzOneOne.SequenceDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ConstantSheafLifts

@[expose] public section

/-! The actual constant-integer presheaf map underlying the fixed integral inclusion. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Literal constant integer functions on every analytic open.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
def integerConstantPresheafMap (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    (Functor.const (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).obj (AddCommGrpCat.of ℤ) ⟶
      (holomorphicSheaf X).obj where
  app U := AddCommGrpCat.ofHom
    (Int.castAddHom ((f4_analytification X).atlas.holSubring (U.unop : Set (ComplexPoint X))))
  naturality {U V} i := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    exact (map_intCast ((f4_analytification X).atlas.holSheafRing.obj.map i).hom n).symm

/-- Sheafifying the literal integer functions gives exactly the fixed integral inclusion. -/
theorem integerInclusion_sheafify (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    integerInclusion X =
      ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        AddCommGrpCat).homEquiv _ (holomorphicSheaf X)).symm (integerConstantPresheafMap X) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    AddCommGrpCat Limits.isTerminalTop
  apply (adj.homEquiv (AddCommGrpCat.of ℤ) (holomorphicSheaf X)).injective
  change (adj.homEquiv _ _) ((adj.homEquiv _ _).symm _) = _
  rw [Equiv.apply_symm_apply, ConstantLifts.constantAdj_sheafifyLift]
  rfl

#print axioms integerInclusion_sheafify
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
