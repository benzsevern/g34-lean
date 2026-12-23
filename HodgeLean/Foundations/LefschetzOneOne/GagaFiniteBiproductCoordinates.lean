module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

/-! # Finite additive coordinates under section functors -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
namespace HodgeLean.Foundations.LefschetzOneOne
universe u v

/-- Evaluation of additive group morphisms is additive in the morphism. -/
def addCommGrpHomEval (A B : AddCommGrpCat.{0}) (x : A) : (A ⟶ B) →+ B where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An additive section functor carries a finite biproduct to its actual
finite family of coordinate section groups. -/
def additiveFunctor_biproductCoordinates
    {C : Type u} [Category.{v} C] [Preadditive C]
    (G : C ⥤ AddCommGrpCat.{0}) [G.Additive]
    {I : Type} [Fintype I] (B : I → C) [HasBiproduct B] :
    G.obj (⨁ B) ≃+ (∀ i, G.obj (B i)) where
  toFun x i := G.map (biproduct.π B i) x
  invFun y := ∑ i, G.map (biproduct.ι B i) (y i)
  map_add' x y := by
    funext i
    exact (G.map (biproduct.π B i)).hom.map_add x y
  left_inv x := by
    have htotal : ∑ i, G.map (biproduct.π B i ≫ biproduct.ι B i) =
        𝟙 (G.obj (⨁ B)) := by
      rw [← G.map_sum, biproduct.total, G.map_id]
    have h := congrArg (addCommGrpHomEval (G.obj (⨁ B)) (G.obj (⨁ B)) x) htotal
    rw [map_sum] at h
    change (∑ i, G.map (biproduct.π B i ≫ biproduct.ι B i) x) = x at h
    simpa only [G.map_comp, ConcreteCategory.comp_apply] using h
  right_inv y := by
    classical
    funext j
    change (G.map (biproduct.π B j)).hom (∑ i, G.map (biproduct.ι B i) (y i)) = y j
    rw [map_sum, Finset.sum_eq_single j]
    · rw [← ConcreteCategory.comp_apply, ← G.map_comp, biproduct.ι_π_self, G.map_id]
      rfl
    · intro i _ hij
      rw [← ConcreteCategory.comp_apply, ← G.map_comp, biproduct.ι_π_ne B hij, G.map_zero]
      rfl
    · intro hj
      exact (hj (Finset.mem_univ j)).elim

/-- An isomorphism of additive groups retains its additive coordinate equivalence. -/
def addCommGrpIsoEquiv {A B : AddCommGrpCat.{0}} (e : A ≅ B) : A ≃+ B where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (addCommGrpHomEval A A x) e.hom_inv_id
  right_inv x := congrArg (addCommGrpHomEval B B x) e.inv_hom_id
  map_add' x y := e.hom.hom.map_add x y

/-- Read a specified finite frame through an additive section functor. -/
def additiveFunctor_frameCoordinates
    {C : Type u} [Category.{v} C] [Preadditive C]
    (G : C ⥤ AddCommGrpCat.{0}) [G.Additive]
    {I : Type} [Fintype I] (B : I → C) [HasBiproduct B]
    {X : C} (e : X ≅ ⨁ B) : G.obj X ≃+ (∀ i, G.obj (B i)) :=
  (addCommGrpIsoEquiv (G.mapIso e)).trans (additiveFunctor_biproductCoordinates G B)

/-- Each frame coordinate is the image of the original frame projection. -/
theorem additiveFunctor_frameCoordinates_apply
    {C : Type u} [Category.{v} C] [Preadditive C]
    (G : C ⥤ AddCommGrpCat.{0}) [G.Additive]
    {I : Type} [Fintype I] (B : I → C) [HasBiproduct B]
    {X : C} (e : X ≅ ⨁ B) (x : G.obj X) (i : I) :
    additiveFunctor_frameCoordinates G B e x i = G.map (e.hom ≫ biproduct.π B i) x := by
  change G.map (biproduct.π B i) (G.map e.hom x) = _
  rw [G.map_comp]
  rfl

end HodgeLean.Foundations.LefschetzOneOne
