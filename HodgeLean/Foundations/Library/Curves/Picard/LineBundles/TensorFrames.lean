module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorLines

@[expose] public section

/-! # Prescribed frames for tensor module comparisons

The cover may retain a chosen geometric frame in addition to the original ones.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- Retain one specified geometric frame as an additional chart of a frame cover. -/
def FrameCover.withFrame {M : X.Modules} (F : FrameCover M) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) : FrameCover M where
  I := Option F.I
  opens i := match i with | none => U | some i => F.opens i
  covers x := by
    obtain ⟨i, hi⟩ := F.covers x
    exact ⟨some i, hi⟩
  coordinate i V h := match i with
    | none => frameCoordinate e V h
    | some i => F.coordinate i V h
  naturality i V W hV hW hWV s := by
    cases i with
    | none => exact frameCoordinate_restrict e hV hW hWV s
    | some i => exact F.naturality i V W hV hW hWV s

/-- A matching line frame on any open subordinate to one of its charts. -/
def Matching.frameOn (c : Cocycle X) (i : c.I) (U : X.Opens) (h : U ≤ c.opens i) :
    (Matching.sheaf c).restrict U.ι ≅ unit U.toScheme := by
  refine ?_ ≪≫ Scheme.Modules.restrictUnitIso U.ι
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · refine ModuleCat.isoMk
      ((Matching.coordinateEquiv i ((U.ι_image_le V.unop).trans h)).toAddEquiv.toAddCommGrpIso) ?_
    intro r
    ext s
    exact ((Matching.coordinateEquiv i ((U.ι_image_le V.unop).trans h)).map_smul
      ((U.ι.appIso V.unop).inv r) s).symm
  · intro V W f
    ext s
    exact Matching.coordinate_restrict i ((U.ι_image_le V.unop).trans h)
      ((U.ι_image_le W.unop).trans h) (U.ι.image_mono f.unop.le) s

/-- Tensor modules in any pair of chosen actual frame covers. -/
def tensorFrameIso {M N : X.Modules} (F : FrameCover M) (G : FrameCover N) :
    tensor M N ≅ Matching.sheaf (F.cocycle.product G.cocycle) :=
  tensorIso F.matchingIso G.matchingIso ≪≫ Matching.productIso F.cocycle G.cocycle

end HodgeLean.Foundations.Curves.Picard.LineBundles
