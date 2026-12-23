module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TrivialFrameUnits
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs

@[expose] public section

/-! # A splitting of the trivial analytic line's frame extension -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Coordinates of a global lift of the constant integer generator. -/
def trivialGenerator (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    sectionGroup (trivialAnalyticLine X) U :=
  ⟨(1, fun x ↦ -trivialFrameSection x (U ⊓ frameOpen (trivialAnalyticLine X) x) inf_le_right), by
    intro x y V hV hx hy
    change (kernelSheaf X).obj.map _ (-trivialFrameSection y _ inf_le_right) =
      (kernelSheaf X).obj.map _ (-trivialFrameSection x _ inf_le_right) +
        (1 : ℤ) • transitionSection (trivialAnalyticLine X) x y V hx hy
    rw [map_neg, map_neg, trivialFrameSection_restrict, trivialFrameSection_restrict, one_zsmul]
    have h := trivialFrameSection_comp x y V hx hy
    rw [← h]
    abel⟩

/-- The global generator coordinates commute with restriction of analytic opens. -/
theorem trivialGenerator_restrict
    {U V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (h : V ≤ U) :
    restrict (trivialAnalyticLine X) h (trivialGenerator U) = trivialGenerator V := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext x
    change (kernelSheaf X).obj.map _ (-trivialFrameSection x _ inf_le_right) =
      -trivialFrameSection x _ inf_le_right
    rw [map_neg, trivialFrameSection_restrict]

/-- The constant integer presheaf splits the coordinate projection for the trivial line. -/
def trivialSection : constantIntegers X ⟶ presheaf (trivialAnalyticLine X) where
  app U := AddCommGrpCat.ofHom
    { toFun := fun n ↦ n.down • trivialGenerator U.unop
      map_zero' := zero_zsmul _
      map_add' := fun n m ↦ add_zsmul _ _ _ }
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    symm
    change restrict (trivialAnalyticLine X) f.unop.le (n.down • trivialGenerator U.unop) =
      n.down • trivialGenerator V.unop
    rw [map_zsmul, trivialGenerator_restrict]

/-- The presheaf section has identity composite with the integer projection. -/
theorem trivialSection_projection :
    trivialSection (X := X) ≫ projection (trivialAnalyticLine X) = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  change ULift.up (n.down • (1 : ℤ)) = n
  simp only [zsmul_eq_mul, mul_one, Int.cast_id, ULift.up_down]

/-- Sheafification retains the actual section of the integer projection. -/
def trivialSheafSection :
    (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of (ULift ℤ)) ⟶ middleSheaf (trivialAnalyticLine X) :=
  (sheafifyFunctor X).map trivialSection

/-- The sheafified integer section splits the prescribed extension projection. -/
theorem trivialSheafSection_projection :
    trivialSheafSection (X := X) ≫ sheafProjection (trivialAnalyticLine X) = 𝟙 _ := by
  dsimp only [trivialSheafSection, sheafProjection]
  rw [← CategoryTheory.Functor.map_comp, trivialSection_projection, CategoryTheory.Functor.map_id]
  rfl

/-- The split trivial-line frame extension has zero Ext class. -/
theorem trivialExtension_picardClass : (extension (trivialAnalyticLine X)).picardClass = 0 := by
  have h := ShortComplex.ShortExact.comp_extClass.{0}
    (extension (trivialAnalyticLine X)).exact
  have h' := congrArg
    (fun a ↦ (Abelian.Ext.mk₀.{0} (trivialSheafSection (X := X))).comp a (zero_add 1)) h
  rw [Abelian.Ext.mk₀_comp_mk₀_assoc] at h'
  change (Abelian.Ext.mk₀.{0} (trivialSheafSection ≫
    sheafProjection (trivialAnalyticLine X))).comp
    (extension (trivialAnalyticLine X)).picardClass (zero_add 1) =
    (Abelian.Ext.mk₀.{0} trivialSheafSection).comp 0 (zero_add 1) at h'
  rw [trivialSheafSection_projection, Abelian.Ext.mk₀_id_comp, Abelian.Ext.comp_zero] at h'
  exact h'

/-- The specified frame class sends the actual trivial analytic module to zero. -/
theorem framePicardMap_trivial :
    framePicardMap X (analyticLineClass X (trivialAnalyticLine X)) = 0 := by
  change -(Classical.choice (frameExtension_exists_aux (trivialAnalyticLine X))).picardClass = 0
  rw [← extension_picardClass_eq, trivialExtension_picardClass, neg_zero]

#print axioms trivialGenerator_restrict
#print axioms trivialSection_projection
#print axioms trivialSheafSection_projection
#print axioms trivialExtension_picardClass
#print axioms framePicardMap_trivial
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
