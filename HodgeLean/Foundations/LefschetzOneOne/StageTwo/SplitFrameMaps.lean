module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFramePresheaf

@[expose] public section

/-! # The two maps of the local frame extension presheaf -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A kernel section gives extension coordinates of integer value zero. -/
def inclusionSection (L : AnalyticLine X)
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    (kernelSheaf X).obj.obj (Opposite.op U) →+ sectionGroup L U where
  toFun a := ⟨(0, fun x ↦ (kernelSheaf X).obj.map (homOfLE inf_le_left).op a), by
    intro x y V hV hx hy
    change (kernelSheaf X).obj.map _ ((kernelSheaf X).obj.map _ a) =
      (kernelSheaf X).obj.map _ ((kernelSheaf X).obj.map _ a) +
        (0 : ℤ) • transitionSection L x y V hx hy
    rw [kernel_map_comp, kernel_map_comp, zero_zsmul, add_zero]⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext x
      exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext x
      exact map_add _ _ _

/-- The kernel coordinate inclusion is a morphism of presheaves. -/
def inclusion (L : AnalyticLine X) : (kernelSheaf X).obj ⟶ presheaf L where
  app U := AddCommGrpCat.ofHom (inclusionSection L U.unop)
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext x
      change (kernelSheaf X).obj.map _ ((kernelSheaf X).obj.map _ a) =
        (kernelSheaf X).obj.map _ ((kernelSheaf X).obj.map _ a)
      rw [show f = (homOfLE f.unop.le).op from Subsingleton.elim _ _]
      rw [kernel_map_comp, kernel_map_comp]

/-- The integer quotient before sheafification, in the coefficient universe of H¹. -/
abbrev constantIntegers (X : Over (Spec ↧ℂ)) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
  (CategoryTheory.Functor.const _).obj (AddCommGrpCat.of (ULift ℤ))

/-- Projection to the constant integer coordinate. -/
def projection (L : AnalyticLine X) : presheaf L ⟶ constantIntegers X where
  app U := AddCommGrpCat.ofHom
    { toFun := fun c ↦ ⟨c.1.1⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    rfl

/-- The composite of the kernel inclusion and integer projection is zero. -/
theorem inclusion_projection (L : AnalyticLine X) : inclusion L ≫ projection L = 0 := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  rfl

#print axioms inclusion_projection
#print axioms projection
#print axioms inclusion
#print axioms inclusionSection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
