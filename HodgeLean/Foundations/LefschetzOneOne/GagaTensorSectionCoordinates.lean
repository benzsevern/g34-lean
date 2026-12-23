module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFrameSections

@[expose] public section

/-! # Tensor section coordinates on subordinate frame opens -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable {X : Scheme} {M N : X.Modules}

/-- Read a section of the actual tensor sheaf in two specified frame coordinates. -/
def tensorSectionCoordinate (F : FrameCover M) (G : FrameCover N)
    (i : F.I) (j : G.I) (V : X.Opens) (hi : V ≤ F.opens i) (hj : V ≤ G.opens j) :
    Γ(tensor M N, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
by
  let e : Γ(tensor M N, V) ≃ₗ[Γ(X, V)]
      Γ(Matching.sheaf (F.cocycle.product G.cocycle), V) :=
    ((PresheafOfModules.evaluation X.ringCatSheaf.obj (op V)).mapIso
      ((SheafOfModules.forget _).mapIso (tensorFrameIso F G))).toLinearEquiv
  exact LinearEquiv.trans e (Matching.coordinateEquiv (i, j) (le_inf hi hj))

/-- The tensor coordinate of a pure section is the product of the original two coordinates. -/
theorem tensorSectionCoordinate_pure (F : FrameCover M) (G : FrameCover N)
    (i : F.I) (j : G.I) (V : X.Opens) (hi : V ≤ F.opens i) (hj : V ≤ G.opens j)
    (s : Γ(M, V)) (t : Γ(N, V)) :
    tensorSectionCoordinate F G i j V hi hj (tensorSection M N V s t) =
      F.coordinate i V hi s * G.coordinate j V hj t := by
  change Matching.coordinate (i,j) (le_inf hi hj)
    ((tensorFrameIso F G).hom.app V (tensorSection M N V s t)) = _
  rw [tensorFrameIso_section, Matching.product_coordinate (c := F.cocycle) (d := G.cocycle),
    FrameCover.coordinate_toMatching, FrameCover.coordinate_toMatching]

/-- A unit coordinate in the right factor detects every section of the left factor. -/
theorem tensorSection_right_generator_injective (F : FrameCover M) (G : FrameCover N)
    (i : F.I) (j : G.I) (V : X.Opens) (hi : V ≤ F.opens i) (hj : V ≤ G.opens j) :
    Function.Injective (fun s : Γ(M, V) ↦ tensorSection M N V s
      ((G.coordinate j V hj).symm 1)) := by
  intro s t h
  apply (F.coordinate i V hi).injective
  have he := congrArg (tensorSectionCoordinate F G i j V hi hj) h
  simpa only [tensorSectionCoordinate_pure, LinearEquiv.apply_symm_apply, mul_one] using he

#print axioms tensorSectionCoordinate
#print axioms tensorSectionCoordinate_pure
#print axioms tensorSection_right_generator_injective
end HodgeLean.Foundations.LefschetzOneOne
