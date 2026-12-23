module

public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives

/-- A colimit-preserving functor commutes with summing a graded object along a degree map. -/
def gradedFunctorSumIso {C D : Type*} {I J : Type} [Category* C] [Category* D]
    (F : C ⥤ D) [PreservesColimitsOfSize.{0, 0} F] (X : GradedObject I C) (p : I → J)
    [X.HasMap p] [GradedObject.HasMap (fun i => F.obj (X i)) p] (j : J) :
    F.obj (X.mapObj p j) ≅ GradedObject.mapObj (fun i => F.obj (X i)) p j :=
  PreservesCoproduct.iso F (X.mapObjFun p j)

end HodgeLean.Foundations.Motives
