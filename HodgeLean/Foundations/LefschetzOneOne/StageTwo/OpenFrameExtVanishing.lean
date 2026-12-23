module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLift
public import HodgeConjecture.Mathlib.CategoryTheory.Sites.SheafCohomology.Pair

@[expose] public section

/-! The actual frame extension class vanishes after restriction to a framed open. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
attribute [local instance] analyticHasDerivedCategory
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X}
variable (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))

/-- The free sheaf generator maps to the literal constant integer one on the given open.
Source: Bredon, Sheaf Theory, III.1, cohomology on opens. -/
def integerOpenGenerator : (Sheaf.freeAbelianSheaf (site X)).obj U ⟶ (sheafifyFunctor X).obj (constantIntegers X) :=
  (Sheaf.freeAbelianSheafHomAddEquiv U ((sheafifyFunctor X).obj (constantIntegers X))).symm
    ((toSheafify (site X) (constantIntegers X)).app (Opposite.op U) ⟨1⟩)

/-- A specified open frame lifts the free integer generator through the actual extension.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def openFrameLiftHom (F : FrameExtension L) (e : Frame L U) :
    (Sheaf.freeAbelianSheaf (site X)).obj U ⟶ F.middle :=
  (Sheaf.freeAbelianSheafHomAddEquiv U F.middle).symm (openFrameLift F e)

/-- The open-frame lifting map retains the literal integer generator map.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLiftHom_projection (F : FrameExtension L) (e : Frame L U) :
    openFrameLiftHom U F e ≫ F.projection = integerOpenGenerator U := by
  apply (Sheaf.freeAbelianSheafHomAddEquiv U ((sheafifyFunctor X).obj (constantIntegers X))).injective
  rw [Sheaf.freeAbelianSheafHomAddEquiv_comp]
  change F.projection.hom.app (Opposite.op U)
    ((Sheaf.freeAbelianSheafHomAddEquiv U F.middle)
      ((Sheaf.freeAbelianSheafHomAddEquiv U F.middle).symm (openFrameLift F e))) = _
  rw [AddEquiv.apply_symm_apply]
  exact (openFrameLift_projection F e).trans
    ((Sheaf.freeAbelianSheafHomAddEquiv U ((sheafifyFunctor X).obj (constantIntegers X))).apply_symm_apply _).symm

set_option quotPrecheck false in
local notation "Abelian.Ext.mk₀" => Abelian.Ext.mk₀.{0}

/-- Restriction of the actual extension class to any supplied open frame is zero.
Source: Weibel, An Introduction to Homological Algebra, §3.4, the Hom--Ext sequence. -/
theorem openFrame_extClass_zero (F : FrameExtension L) (e : Frame L U) :
    (Abelian.Ext.mk₀ (integerOpenGenerator U)).comp F.picardClass (zero_add 1) = 0 := by
  have hz : (Abelian.Ext.mk₀ F.projection).comp F.picardClass (zero_add 1) = 0 :=
    ShortComplex.ShortExact.comp_extClass.{0} F.exact
  calc
    _ = (Abelian.Ext.mk₀ (openFrameLiftHom U F e)).comp
        ((Abelian.Ext.mk₀ F.projection).comp F.picardClass (zero_add 1))
        (zero_add 1) := by
      rw [Abelian.Ext.mk₀_comp_mk₀_assoc, openFrameLiftHom_projection]
    _ = 0 := by rw [hz, Abelian.Ext.comp_zero]

#print axioms openFrameLiftHom_projection
#print axioms openFrame_extClass_zero
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
