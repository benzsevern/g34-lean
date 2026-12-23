module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingSections

/-! Linear section maps into the actual pushforward holomorphic matching module. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Coefficient evaluation is linear with precisely the scalar restriction in the prescribed module pushforward.
Source: Serre, GAGA, §2, the morphism of structure sheaves and module pullback. -/
def evaluatedMatchingLinear (c : Curves.Picard.LineBundles.Cocycle X.left) (U : X.left.Opens) :
    (Curves.Picard.LineBundles.Matching.sheaf c).val.obj (Opposite.op U) ⟶
      ((SheafOfModules.pushforward.{0} (analytificationRingMap X)).obj
        (Matching.sheaf (analytifiedCocycle X c))).val.obj (Opposite.op U) := by
  let M : ModuleCat Γ(X.left, U) :=
    (Curves.Picard.LineBundles.Matching.sheaf c).val.obj (Opposite.op U)
  let N : ModuleCat Γ(X.left, U) :=
    ((SheafOfModules.pushforward.{0} (analytificationRingMap X)).obj
      (Matching.sheaf (analytifiedCocycle X c))).val.obj (Opposite.op U)
  letI : Module Γ(X.left, U) N := N.isModule
  let l : M →ₗ[Γ(X.left, U)] N :=
    { toFun := fun s => evaluatedMatchingSection X c U s
      map_add' := evaluatedMatchingSection_add X c U
      map_smul' := fun a s => evaluatedMatchingSection_smul X c U a s }
  change M ⟶ N
  exact ConcreteCategory.ofHom (C := ModuleCat Γ(X.left, U)) (X := M) (Y := N) l

#print axioms evaluatedMatchingLinear
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
