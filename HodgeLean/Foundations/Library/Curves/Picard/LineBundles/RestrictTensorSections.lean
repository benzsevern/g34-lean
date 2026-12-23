module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.RestrictTensor

@[expose] public section

/-! # Open restriction tensor comparison on actual sections

The comparison sends a pure tensor section to the tensor of its restricted sections.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual open-restriction tensor comparison has the expected pure-section formula. -/
theorem restrictTensorHom_section {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) (U : X.Opens) (s : Γ(M, f ''ᵁ U)) (t : Γ(N, f ''ᵁ U)) :
    (restrictTensorHom f M N).app U (tensorSection M N (f ''ᵁ U) s t) =
      tensorSection (M.restrict f) (N.restrict f) U s t := by
  have he := restrictTensorHom_adjunct f M N
  have hh := congrArg (fun h => h.app (f ''ᵁ U) (tensorSection M N (f ''ᵁ U) s t)) he
  rw [restrictAdjunct_section] at hh
  change (restrictTensorHom f M N).app (f ⁻¹ᵁ (f ''ᵁ U))
      ((tensor M N).presheaf.map (homOfLE (f.image_preimage_le (f ''ᵁ U))).op
        (tensorSection M N (f ''ᵁ U) s t)) =
    (pushforwardTensorHom f (M.restrict f) (N.restrict f)).app (f ''ᵁ U)
      ((tensorMap ((Scheme.Modules.restrictAdjunction f).unit.app M)
        ((Scheme.Modules.restrictAdjunction f).unit.app N)).app (f ''ᵁ U)
          (tensorSection M N (f ''ᵁ U) s t)) at hh
  have hmap := tensorMap_section ((Scheme.Modules.restrictAdjunction f).unit.app M)
    ((Scheme.Modules.restrictAdjunction f).unit.app N) (f ''ᵁ U) s t
  have hpush := pushforwardTensorHom_section f (M.restrict f) (N.restrict f) (f ''ᵁ U)
    (((Scheme.Modules.restrictAdjunction f).unit.app M).app (f ''ᵁ U) s)
    (((Scheme.Modules.restrictAdjunction f).unit.app N).app (f ''ᵁ U) t)
  have hr := (congrArg ((pushforwardTensorHom f (M.restrict f) (N.restrict f)).app (f ''ᵁ U)) hmap).trans hpush
  have hh' := hh.trans hr
  simp only [Scheme.Modules.restrictAdjunction_unit_app_app] at hh'
  have aux (V : X.Opens) (h : f ''ᵁ V ≤ f ''ᵁ U) (heq : V = U)
      (hp : (restrictTensorHom f M N).app V
          ((tensor M N).presheaf.map (homOfLE h).op (tensorSection M N (f ''ᵁ U) s t)) =
        tensorSection (M.restrict f) (N.restrict f) V
          (M.presheaf.map (homOfLE h).op s) (N.presheaf.map (homOfLE h).op t)) :
      (restrictTensorHom f M N).app U (tensorSection M N (f ''ᵁ U) s t) =
        tensorSection (M.restrict f) (N.restrict f) U s t := by
    subst V
    have hid : homOfLE h = 𝟙 (f ''ᵁ U) := Subsingleton.elim _ _
    simpa only [hid, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using hp
  exact aux (f ⁻¹ᵁ (f ''ᵁ U)) (f.image_preimage_le (f ''ᵁ U)) (f.preimage_image_eq U) hh'

end HodgeLean.Foundations.Curves.Picard.LineBundles
