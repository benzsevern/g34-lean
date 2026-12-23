module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorLineFaithfulness
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionDetectsUnitMaps

@[expose] public section

/-! # Detecting actual line endomorphisms through a section

Tensor contraction reduces detection to the actual structure-module coefficient map.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual section pullback detects line endomorphisms when the structure pushforward is invertible. -/
theorem section_line_end_maps_injective {X Y : Scheme} (s : X ⟶ Y) (p : Y ⟶ X)
    (hsp : s ≫ p = 𝟙 X) [IsIso (pushforwardUnit p)] (L D : Line Y)
    (u : tensor L.module D.module ≅ unit Y) (a b : L.module ⟶ L.module)
    (h : (Scheme.Modules.pullback s).map a = (Scheme.Modules.pullback s).map b) : a = b := by
  let F := Scheme.Modules.pullback s
  have ha := pullbackTensorHom_naturality s a (𝟙 D.module)
  have hb := pullbackTensorHom_naturality s b (𝟙 D.module)
  simp only [CategoryTheory.Functor.map_id] at ha hb
  letI := pullbackTensorHom_isIso_line s L D
  have ht : F.map (tensorMap a (𝟙 D.module)) = F.map (tensorMap b (𝟙 D.module)) := by
    apply (cancel_mono (pullbackTensorHom s L.module D.module)).mp
    rw [ha, hb, h]
  let da : unit Y ⟶ unit Y := u.inv ≫ tensorMap a (𝟙 D.module) ≫ u.hom
  let db : unit Y ⟶ unit Y := u.inv ≫ tensorMap b (𝟙 D.module) ≫ u.hom
  have hd : F.map da = F.map db := by simp only [da, db, Functor.map_comp, ht]
  have he := section_unit_maps_injective s p hsp da db hd
  apply tensorMap_right_line_injective L L D a b
  apply (cancel_epi u.inv).mp
  apply (cancel_mono u.hom).mp
  simpa only [da, db, Category.assoc] using he

end HodgeLean.Foundations.Curves.Picard.LineBundles
