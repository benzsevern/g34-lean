module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingDual

@[expose] public section

/-! # Evaluation on the sheafified tensor product

Bilinear coordinate evaluation induces a morphism of actual module sheaves.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- Coordinate evaluation on the sectionwise tensor presheaf. -/
def evaluationPresheaf (c : Cocycle X) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (presheaf c) (presheaf c.dual) ⟶
      (unit X).val := by
  refine PresheafOfModulesOfCommRing.homMk (fun V => ?_) ?_
  · change ModuleCat.of Γ(X, V.unop)
      (Matching c V.unop ⊗[Γ(X, V.unop)] Matching c.dual V.unop) ⟶
        ModuleCat.of Γ(X, V.unop) Γ(X, V.unop)
    exact ModuleCat.ofHom (TensorProduct.lift (evaluationLinear c V.unop))
  · intro V W f
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    exact evaluation_restrict f.unop.le s t

/-- The induced evaluation morphism from the literal sheafified tensor product. -/
def evaluationHom (c : Cocycle X) : tensor (sheaf c) (sheaf c.dual) ⟶ unit X :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    (evaluationPresheaf c)

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
