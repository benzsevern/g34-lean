module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFrames
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFunctor

@[expose] public section

/-! # Tensor frames on actual sections

The frame comparisons read the specified local tensor coordinates.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- Matching tensor multiplication sends actual pure sections to their product coordinates. -/
theorem Matching.productHom_section (c d : Cocycle X) (U : X.Opens)
    (s : Γ(Matching.sheaf c, U)) (t : Γ(Matching.sheaf d, U)) :
    (Matching.productHom c d).app U (tensorSection (Matching.sheaf c) (Matching.sheaf d) U s t) =
      Matching.product s t := by
  have he := (PresheafOfModules.sheafificationHomEquiv
    (F := Matching.sheaf (c.product d)) (𝟙 X.ringCatSheaf.obj)).apply_symm_apply
      (Matching.productPresheaf c d)
  exact congrArg (fun h => h.app (Opposite.op U) (s ⊗ₜ[Γ(X, U)] t)) he

/-- The matching reconstruction reads the original section coordinates. -/
theorem FrameCover.matchingIso_hom_app {M : X.Modules} (F : FrameCover M)
    (U : X.Opens) (s : Γ(M, U)) :
    F.matchingIso.hom.app U s = F.toMatching U s := rfl

/-- The actual tensor frame comparison multiplies the specified module coordinates. -/
theorem tensorFrameIso_section {M N : X.Modules} (F : FrameCover M) (G : FrameCover N)
    (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    (tensorFrameIso F G).hom.app U (tensorSection M N U s t) =
      Matching.product (F.toMatching U s) (G.toMatching U t) := by
  change (Matching.productHom F.cocycle G.cocycle).app U
    ((tensorMap F.matchingIso.hom G.matchingIso.hom).app U (tensorSection M N U s t)) = _
  rw [tensorMap_section, Matching.productHom_section,
    FrameCover.matchingIso_hom_app, FrameCover.matchingIso_hom_app]

/-- Reading a chart coordinate recovers its original prescribed module coordinate. -/
theorem FrameCover.coordinate_toMatching {M : X.Modules} (F : FrameCover M)
    (i : F.I) (U : X.Opens) (h : U ≤ F.opens i) (s : Γ(M, U)) :
    Matching.coordinate i h (F.toMatching U s) = F.coordinate i U h s := by
  change X.presheaf.map (homOfLE (le_inf le_rfl h)).op
    (F.coordinate i (U ⊓ F.opens i) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s)) = _
  rw [← F.naturality i (U ⊓ F.opens i) U inf_le_right h (le_inf le_rfl h)]
  apply congrArg (F.coordinate i U h)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  change M.presheaf.map (𝟙 _) s = s
  simp

/-- A matching frame on a subordinate open reads its actual chart coordinate. -/
theorem Matching.frameOn_app (c : Cocycle X) (i : c.I) (U : X.Opens) (h : U ≤ c.opens i)
    (V : U.toScheme.Opens) (s : Γ((Matching.sheaf c).restrict U.ι, V)) :
    (Matching.frameOn c i U h).hom.app V s =
      (U.ι.appIso V).hom (Matching.coordinate i ((U.ι_image_le V).trans h) s) := rfl

end HodgeLean.Foundations.Curves.Picard.LineBundles
