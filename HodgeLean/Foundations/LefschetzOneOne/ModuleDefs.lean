module

public import HodgeLean.Foundations.LefschetzOneOne.RingedDefs

@[expose] public section

/-! # Module sheaves on the actual analytification

The algebraic module functor is pullback along evaluation of regular sections.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The holomorphic ring sheaf in the category used for module sheaves.
Source: Serre, GAGA, §2. -/
abbrev analyticRing (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :=
  (sheafCompose _ (forget₂ CommRingCat RingCat)).obj
    (f4_analytification X).atlas.holSheafRing

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : SheafOfModules (analyticRing X) :=
  SheafOfModules.unit _

/-- Analytification of module sheaves, using the actual ringed-space map.
Source: Serre, GAGA, §2, the functor F ↦ Fʰ. -/
def analytifyModules (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    X.left.Modules ⥤ SheafOfModules (analyticRing X) :=
by
  letI : (TopologicalSpace.Opens.map (analyticToZariski X)).IsContinuous
      (Opens.grothendieckTopology X.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map (analyticToZariski X))
      (coverPreserving_opens_map (analyticToZariski X))
  exact SheafOfModules.pullback
    (F := TopologicalSpace.Opens.map (analyticToZariski X)) (analytificationRingMap X)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (L : Curves.Picard.LineBundles.Line X.left) :
    SheafOfModules (analyticRing X) := (analytifyModules X).obj L.module

/-- An analytic invertible module retains actual local rank-one frames.
Source: Serre, GAGA, §2; Stacks Project, Tag 01CR. -/
structure AnalyticLine (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] where
  module : SheafOfModules (analyticRing X)
  trivial : ∀ x : ComplexPoint X, ∃ U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)),
    x ∈ U ∧ Nonempty (module.over U ≅ SheafOfModules.unit ((analyticRing X).over U))

/-- The structure module is an analytic line, with its identity frames.
Source: Stacks Project, Tag 01CR. -/
def trivialAnalyticLine (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] : AnalyticLine X where
  module := SheafOfModules.unit _
  trivial _ := ⟨⊤, trivial, ⟨Iso.refl _⟩⟩

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : AnalyticLine X := trivialAnalyticLine X

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] :
    (trivialAnalyticLine X).module = SheafOfModules.unit (analyticRing X) := rfl

end HodgeLean.Foundations.LefschetzOneOne
