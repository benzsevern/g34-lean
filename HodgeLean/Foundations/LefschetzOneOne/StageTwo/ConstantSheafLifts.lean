module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingleSheafHypercohomology

@[expose] public section

/-! # Actual constant-sheaf maps obtained by sheafifying constant presheaf sections -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.ConstantLifts
variable (X : Over (Spec ↧ℂ))

/-- Sheafifying an actual constant-presheaf map retains its global section under the constant-sheaf adjunction. -/
theorem constantAdj_sheafifyLift (B : AddCommGrpCat) (F : AnalyticAdditiveSheaf X)
    (η : (Functor.const (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).obj B ⟶ F.obj) :
    (constantSheafAdj (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat
      CategoryTheory.Limits.isTerminalTop).homEquiv B F
      (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        AddCommGrpCat).homEquiv _ F).symm η) = η.app (Opposite.op ⊤) := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let adj := sheafificationAdjunction J AddCommGrpCat
  change (constantPresheafAdj AddCommGrpCat CategoryTheory.Limits.isTerminalTop).homEquiv B F.obj
    ((adj.homEquiv _ F) ((adj.homEquiv _ F).symm η)) = _
  rw [Equiv.apply_symm_apply]
  change (𝟙 B) ≫ η.app (Opposite.op ⊤) = _
  exact Category.id_comp _

#print axioms constantAdj_sheafifyLift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.ConstantLifts
