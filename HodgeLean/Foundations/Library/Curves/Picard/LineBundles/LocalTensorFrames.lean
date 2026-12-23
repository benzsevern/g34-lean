module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFrameSections
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionMaps

@[expose] public section

/-! # Tensor frames from specified local module frames

The frame retains the chosen chart in both reconstructed section covers.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {M N : X.Modules}

/-- A tensor frame on the same open as two specified geometric module frames. -/
def tensorLocalFrame (F : FrameCover M) (G : FrameCover N) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (f : N.restrict U.ι ≅ unit U.toScheme) :
    (tensor M N).restrict U.ι ≅ unit U.toScheme :=
  (Scheme.Modules.restrictFunctor U.ι).mapIso (tensorFrameIso (F.withFrame e) (G.withFrame f)) ≪≫
    Matching.frameOn ((F.withFrame e).cocycle.product (G.withFrame f).cocycle)
      (none, none) U (le_inf le_rfl le_rfl)

/-- The specified tensor frame reads pure sections by multiplying their chosen coordinates. -/
theorem tensorLocalFrame_section (F : FrameCover M) (G : FrameCover N) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (f : N.restrict U.ι ≅ unit U.toScheme)
    (V : U.toScheme.Opens) (s : Γ(M, U.ι ''ᵁ V)) (t : Γ(N, U.ι ''ᵁ V)) :
    (tensorLocalFrame F G e f).hom.app V (tensorSection M N (U.ι ''ᵁ V) s t) =
      (U.ι.appIso V).hom
        (frameCoordinate e (U.ι ''ᵁ V) (U.ι_image_le V) s *
          frameCoordinate f (U.ι ''ᵁ V) (U.ι_image_le V) t) := by
  change (Matching.frameOn ((F.withFrame e).cocycle.product (G.withFrame f).cocycle)
    (none, none) U (le_inf le_rfl le_rfl)).hom.app V
      ((tensorFrameIso (F.withFrame e) (G.withFrame f)).hom.app (U.ι ''ᵁ V)
        (tensorSection M N (U.ι ''ᵁ V) s t)) = _
  rw [Matching.frameOn_app, tensorFrameIso_section]
  rw [Matching.product_coordinate (c := (F.withFrame e).cocycle) (d := (G.withFrame f).cocycle)]
  rw [FrameCover.coordinate_toMatching (F.withFrame e), FrameCover.coordinate_toMatching (G.withFrame f)]
  rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
