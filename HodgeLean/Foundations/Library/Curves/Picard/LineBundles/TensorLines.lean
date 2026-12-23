module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameGluing
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingProductSheaf

@[expose] public section

/-! # Tensor products retain the actual line modules

The matching reconstruction supplies frames for the literal sheafified tensor.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- The tensor of two actual line modules in their product matching coordinates. -/
def tensorMatchingIso (L M : Line X) : tensor L.module M.module ≅
    Matching.sheaf (L.frameCover.cocycle.product M.frameCover.cocycle) :=
  tensorIso L.frameCover.matchingIso M.frameCover.matchingIso ≪≫
    Matching.productIso L.frameCover.cocycle M.frameCover.cocycle

/-- The literal sheafified tensor of two line modules is locally rank one. -/
def Line.tensor (L M : Line X) : Line X where
  module := HodgeLean.Foundations.Curves.Picard.LineBundles.tensor L.module M.module
  trivial x := by
    obtain ⟨U, hx, ⟨e⟩⟩ :=
      (Matching.line (L.frameCover.cocycle.product M.frameCover.cocycle)).trivial x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso (tensorMatchingIso L M) ≪≫ e⟩⟩

end HodgeLean.Foundations.Curves.Picard.LineBundles
