module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
import HodgeLean.Foundations.Program.G32Native.PairedC3FrameCoordinates
import HodgeLean.Foundations.Program.G32Native.PairedC3LocalModuleIso

/-! # Reconstruction from local frames with specified transition functions -/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open HodgeLean.Foundations.Program.G32Native

namespace AlgebraicGeometry.Scheme.Modules

private theorem frameEquiv_restrict {X : Scheme} {M : X.Modules}
    {U V W W' : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) (h : W' ≤ W) (a : Γ(X, W)) :
    pairedC3ModuleRestrict M h (pairedC3FrameEquiv hs hWU hWV a) =
      pairedC3FrameEquiv hs (h.trans hWU) (h.trans hWV) (X.presheaf.map (homOfLE h).op a) := by
  let e := pairedC3FrameEquiv hs hWU hWV
  let e' := pairedC3FrameEquiv hs (h.trans hWU) (h.trans hWV)
  have hr := paired_c3_frame_coordinate_restrict hs hWU hWV h (e a)
  change e'.symm (pairedC3ModuleRestrict M h (e a)) =
    X.presheaf.map (homOfLE h).op (e.symm (e a)) at hr
  rw [e.symm_apply_apply] at hr
  exact e'.symm_apply_eq.mp hr

private theorem frameEquiv_transition {X : Scheme} {M : X.Modules} {U V W : X.Opens}
    {s : Γ(M, U)} {t : Γ(M, V)} (hs : IsFrameOn s U) (ht : IsFrameOn t V)
    (c : Γ(X, U ⊓ V))
    (hc : pairedC3ModuleRestrict M inf_le_right t = c • pairedC3ModuleRestrict M inf_le_left s)
    (hU : W ≤ U) (hV : W ≤ V) (a : Γ(X, W)) :
    pairedC3FrameEquiv ht hV hV a =
      pairedC3FrameEquiv hs hU hU (a * GlueOfCocycle.rO (le_inf hU hV) c) := by
  have h := congrArg (pairedC3ModuleRestrict M (le_inf hU hV)) hc
  change pairedC3ModuleRestrict M (le_inf hU hV) (pairedC3ModuleRestrict M inf_le_right t) =
    pairedC3ModuleRestrict M (le_inf hU hV) (c • pairedC3ModuleRestrict M inf_le_left s) at h
  have hsmul := M.map_smul (homOfLE (le_inf hU hV)) c
    (pairedC3ModuleRestrict M inf_le_left s)
  change pairedC3ModuleRestrict M (le_inf hU hV) (c • pairedC3ModuleRestrict M inf_le_left s) =
    GlueOfCocycle.rO (le_inf hU hV) c •
      pairedC3ModuleRestrict M (le_inf hU hV) (pairedC3ModuleRestrict M inf_le_left s) at hsmul
  rw [hsmul, paired_c3_module_restrict_comp, paired_c3_module_restrict_comp] at h
  change a • pairedC3ModuleRestrict M hV t =
    (a * GlueOfCocycle.rO (le_inf hU hV) c) • pairedC3ModuleRestrict M hU s
  rw [mul_smul, h]

private theorem restrict_self {X : Scheme} (M : X.Modules) (V : X.Opens) (x : Γ(M, V)) :
    pairedC3ModuleRestrict M (le_refl V) x = x := by
  change M.presheaf.map (homOfLE (le_refl V)).op x = x
  rw [Subsingleton.elim (homOfLE (le_refl V)) (𝟙 V), op_id, M.presheaf.map_id]
  rfl

/-- Local frames with the specified transition functions identify a module with the
glued cocycle module and recover the distinguished frame on each chart.
Source: NYLL, `UnitCocycleTrivializations.lean:247`, checked against source. -/
theorem exists_iso_glueOfCocycle_app_eq_glueFrame
    {X : Scheme} {ι : Type} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c : UnitCocycle U)
    {M : X.Modules} (s : ∀ i, Γ(M, U i)) (hs : ∀ i, IsFrameOn (s i) (U i))
    (htrans : ∀ i j,
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j) =
        c.u i j • M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i)) :
    ∃ e : M ≅ glueOfCocycle c, ∀ i, e.hom.app (U i) (s i) = glueFrame c i := by
  let N := glueOfCocycle c
  let t := glueFrame c
  let ht := isFrameOn_glueFrame c
  let D : PairedC3LocalModuleComparison M N U :=
    { equiv := fun i _ hi => (pairedC3FrameEquiv (hs i) hi hi).symm.trans
        (pairedC3FrameEquiv (ht i) hi hi)
      restrict := fun i _ _ h hi x => by
        change pairedC3FrameEquiv (ht i) (h.trans hi) (h.trans hi)
            ((pairedC3FrameEquiv (hs i) (h.trans hi) (h.trans hi)).symm
              (pairedC3ModuleRestrict M h x)) =
          pairedC3ModuleRestrict N h
            (pairedC3FrameEquiv (ht i) hi hi ((pairedC3FrameEquiv (hs i) hi hi).symm x))
        rw [paired_c3_frame_coordinate_restrict]
        exact (frameEquiv_restrict (ht i) hi hi h _).symm
      agree := fun i j W hi hj x => by
        let eM := fun a (ha : W ≤ U a) => pairedC3FrameEquiv (hs a) ha ha
        let eN := fun a (ha : W ≤ U a) => pairedC3FrameEquiv (ht a) ha ha
        obtain ⟨a, rfl⟩ := (eM j hj).surjective x
        change eN i hi ((eM i hi).symm (eM j hj a)) =
          eN j hj ((eM j hj).symm (eM j hj a))
        have hm : eM j hj a = eM i hi (a * GlueOfCocycle.rO (le_inf hi hj) (c.u i j)) :=
          frameEquiv_transition (hs i) (hs j) (c.u i j) (htrans i j) hi hj a
        have hn : eN j hj a = eN i hi (a * GlueOfCocycle.rO (le_inf hi hj) (c.u i j)) :=
          frameEquiv_transition (ht i) (ht j) (c.u i j) (map_glueFrame_eq_smul c i j) hi hj a
        rw [LinearEquiv.symm_apply_apply, hm, LinearEquiv.symm_apply_apply, hn] }
  refine ⟨pairedC3LocalModuleIso D hU, fun i => ?_⟩
  change pairedC3LocalModuleImage D hU (U i) (s i) = t i
  have h := paired_c3_local_module_image_restrict_of_le D hU (U i) (U i) le_rfl i le_rfl (s i)
  rw [restrict_self, restrict_self] at h
  refine h.trans ?_
  let eM := pairedC3FrameEquiv (hs i) (le_refl (U i)) (le_refl (U i))
  let eN := pairedC3FrameEquiv (ht i) (le_refl (U i)) (le_refl (U i))
  have hm : eM 1 = s i := by
    change (1 : Γ(X, U i)) • pairedC3ModuleRestrict M le_rfl (s i) = s i
    rw [one_smul, restrict_self]
  have hn : eN 1 = t i := by
    change (1 : Γ(X, U i)) • pairedC3ModuleRestrict N le_rfl (t i) = t i
    rw [one_smul, restrict_self]
  change eN (eM.symm (s i)) = t i
  rw [← hm, LinearEquiv.symm_apply_apply, hn]

#print axioms exists_iso_glueOfCocycle_app_eq_glueFrame

end AlgebraicGeometry.Scheme.Modules
