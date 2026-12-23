module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackLines
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFrames

@[expose] public section

/-! # Specified frames under pullback and subordinate restriction

The maps retain the actual restriction square and matching reconstruction.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- A prescribed local frame pulls back to its actual inverse-image open. -/
def pullbackFrame {X Y : Scheme} (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (e : M.restrict U.ι ≅ unit U.toScheme) :
    ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ≅ unit (f ⁻¹ᵁ U).toScheme :=
  pullbackRestrict f M U ≪≫ (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ pullbackUnit (f ∣_ U)

/-- A prescribed section-coordinate cover gives a frame on every subordinate open. -/
def FrameCover.frameOn {X : Scheme} {M : X.Modules} (F : FrameCover M)
    (i : F.I) (U : X.Opens) (h : U ≤ F.opens i) : M.restrict U.ι ≅ unit U.toScheme :=
  (Scheme.Modules.restrictFunctor U.ι).mapIso F.matchingIso ≪≫
    Matching.frameOn F.cocycle i U h

end HodgeLean.Foundations.Curves.Picard.LineBundles
