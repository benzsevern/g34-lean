module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtensionTransportLifts

@[expose] public section

/-! # Coordinates of chosen frames in the trivial analytic module -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Change a chosen frame of the trivial module to its identity frame. -/
def trivialFrameUnit (x : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen (trivialAnalyticLine X) x) :
    ((analyticRing X).obj.obj (Opposite.op W))ˣ :=
  transitionUnit (restrictFrame (homOfLE hx) (chosenFrame (trivialAnalyticLine X) x))
    (Iso.refl _) W le_rfl

/-- Coordinates relative to the identity frame commute with restriction. -/
theorem trivialFrameUnit_restrict (x : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ frameOpen (trivialAnalyticLine X) x) (k : V ≤ W) :
    Units.map ((analyticRing X).obj.map (homOfLE k).op).hom (trivialFrameUnit x W hx) =
      trivialFrameUnit x V (k.trans hx) := by
  apply Units.ext
  exact transitionCoefficient_restrict
    (restrictFrame (homOfLE hx) (chosenFrame (trivialAnalyticLine X) x))
    (Iso.refl _) le_rfl k

/-- The trivial module's atlas transition is the ratio of its identity-frame coordinates. -/
theorem trivialFrameUnit_comp (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen (trivialAnalyticLine X) x)
    (hy : W ≤ frameOpen (trivialAnalyticLine X) y) :
    atlasTransition (trivialAnalyticLine X) x y W hx hy * trivialFrameUnit y W hy =
      trivialFrameUnit x W hx :=
  transitionUnit_comp _ _ _ W le_rfl

/-- Identity-frame coordinates in the additive holomorphic unit sheaf. -/
def trivialFrameSection (x : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen (trivialAnalyticLine X) x) :
    (kernelSheaf X).obj.obj (Opposite.op W) :=
  @Additive.ofMul (((analyticRing X).obj.obj (Opposite.op W))ˣ) (trivialFrameUnit x W hx)

/-- Additive identity-frame coordinates commute with restriction. -/
theorem trivialFrameSection_restrict (x : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ frameOpen (trivialAnalyticLine X) x) (k : V ≤ W) :
    (kernelSheaf X).obj.map (homOfLE k).op (trivialFrameSection x W hx) =
      trivialFrameSection x V (k.trans hx) := by
  exact congrArg Additive.ofMul (trivialFrameUnit_restrict x hx k)

/-- The atlas difference formula in additive identity-frame coordinates. -/
theorem trivialFrameSection_comp (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen (trivialAnalyticLine X) x)
    (hy : W ≤ frameOpen (trivialAnalyticLine X) y) :
    transitionSection (trivialAnalyticLine X) x y W hx hy + trivialFrameSection y W hy =
      trivialFrameSection x W hx := by
  exact congrArg Additive.ofMul (trivialFrameUnit_comp x y W hx hy)

#print axioms trivialFrameUnit_restrict
#print axioms trivialFrameUnit_comp
#print axioms trivialFrameSection_restrict
#print axioms trivialFrameSection_comp
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
