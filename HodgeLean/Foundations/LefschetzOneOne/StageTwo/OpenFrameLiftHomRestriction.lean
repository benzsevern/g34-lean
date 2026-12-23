module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenIntegerGenerator
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftRestriction

@[expose] public section

/-! Literal free-sheaf generator maps and frame lifts commute with restriction of analytic opens. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X}

/-- The literal integer generator maps commute with the free-sheaf maps of every analytic open inclusion.
Source: Bredon, Sheaf Theory, III.1. -/
theorem integerOpenGenerator_restrict {U V : Opens (TopCat.of (ComplexPoint X))} (k : U ≤ V) :
    (Sheaf.freeAbelianSheaf (site X)).map (homOfLE k) ≫ integerOpenGenerator V =
      integerOpenGenerator U := by
  apply (Sheaf.freeAbelianSheafHomAddEquiv U
    ((sheafifyFunctor X).obj (constantIntegers X))).injective
  rw [Sheaf.freeAbelianSheafHomAddEquiv_map_comp]
  simp only [integerOpenGenerator, AddEquiv.apply_symm_apply]
  exact (NatTrans.naturality_apply (toSheafify (site X) (constantIntegers X))
    (homOfLE k).op (⟨1⟩ : ULift ℤ)).symm

/-- The free-sheaf map determined by the actual frame generator restricts to the map determined by the restricted frame.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Bredon III.1. -/
theorem openFrameLiftHom_restrict (F : FrameExtension L)
    {U V : Opens (TopCat.of (ComplexPoint X))} (e : Frame L V) (k : U ≤ V) :
    (Sheaf.freeAbelianSheaf (site X)).map (homOfLE k) ≫ openFrameLiftHom V F e =
      openFrameLiftHom U F (restrictFrame (homOfLE k) e) := by
  apply (Sheaf.freeAbelianSheafHomAddEquiv U F.middle).injective
  rw [Sheaf.freeAbelianSheafHomAddEquiv_map_comp]
  simp only [openFrameLiftHom, AddEquiv.apply_symm_apply]
  exact openFrameLift_restrict F e k

#print axioms integerOpenGenerator_restrict
#print axioms openFrameLiftHom_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
