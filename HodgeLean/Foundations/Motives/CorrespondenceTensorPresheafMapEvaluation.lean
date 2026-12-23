module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives

/-- The actual sectionwise tensor map sends a pure tensor to the two component images. -/
theorem additiveTensorPresheafMap_tmul {C : Type} [Category C]
    {F G F' G' : Cᵒᵖ ⥤ AddCommGrpCat} (f : F ⟶ F') (g : G ⟶ G')
    (U : Cᵒᵖ) (a : F.obj U) (b : G.obj U) :
    (additiveTensorPresheafMap f g).app U (a ⊗ₜ[ℤ] b) = f.app U a ⊗ₜ[ℤ] g.app U b :=
  rfl

end HodgeLean.Foundations.Motives
