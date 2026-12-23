module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackLines

@[expose] public section

/-! # Pullback across a section and its retraction

The comparison retains the specified equality of scheme composites.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Pulling back through a section of a retraction recovers the actual module. -/
def sectionPullback {X Y : Scheme} (s : X ⟶ Y) (p : Y ⟶ X) (h : s ≫ p = 𝟙 X)
    (M : X.Modules) :
    (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback p).obj M) ≅ M :=
  (Scheme.Modules.pullbackComp s p).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫ (Scheme.Modules.pullbackId X).app M

end HodgeLean.Foundations.Curves.Picard.LineBundles
