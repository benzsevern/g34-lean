module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftHomRestriction
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftChange

/-! Frame-change differences as actual maps out of the free open sheaf. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X} (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))

/-- The free-sheaf map determined by the actual first-to-second frame change.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def openFrameChangeHom (e f : Frame L U) :
    (Sheaf.freeAbelianSheaf (site X)).obj U ⟶ kernelSheaf X :=
  (Sheaf.freeAbelianSheafHomAddEquiv U (kernelSheaf X)).symm
    (openFrameChangeSection e f U le_rfl)

/-- The difference of the actual generator maps is the kernel inclusion of the frame-change map.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLiftHom_sub (F : FrameExtension L) (e f : Frame L U) :
    openFrameLiftHom U F e - openFrameLiftHom U F f =
      openFrameChangeHom U e f ≫ F.inclusion := by
  apply (Sheaf.freeAbelianSheafHomAddEquiv U F.middle).injective
  rw [map_sub, Sheaf.freeAbelianSheafHomAddEquiv_comp]
  simp only [openFrameLiftHom, openFrameChangeHom, AddEquiv.apply_symm_apply]
  exact sub_eq_iff_eq_add.mpr (openFrameLift_change F e f)

#print axioms openFrameLiftHom_sub
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
