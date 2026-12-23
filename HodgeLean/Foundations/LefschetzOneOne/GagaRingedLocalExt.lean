module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalIsoStalk

@[expose] public section

/-! # Equality of actual module maps from neighbourhood comparisons -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} T}
variable {M N : SheafOfModules.{u} R}

/-- Equality on a neighbourhood of every point detects equality of the original module arrows. -/
theorem sheafModule_hom_ext_over (f g : M ⟶ N)
    (h : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ f.over U = g.over U) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext s
  apply TopCat.Presheaf.section_ext
    (⟨N.val.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} T) V.unop
  intro x hx
  obtain ⟨U, hxU, hU⟩ := h x
  let W := V.unop ⊓ U
  have hf := PresheafOfModules.naturality_apply f.val
    (homOfLE (inf_le_left : W ≤ V.unop)).op s
  have hg := PresheafOfModules.naturality_apply g.val
    (homOfLE (inf_le_left : W ≤ V.unop)).op s
  have hl := congrArg (fun q : M.over U ⟶ N.over U ↦
    q.val.app (op (Over.mk (homOfLE (inf_le_right : W ≤ U))))
      (M.val.map (homOfLE (inf_le_left : W ≤ V.unop)).op s)) hU
  have he : N.val.presheaf.map (homOfLE (inf_le_left : W ≤ V.unop)).op (f.val.app V s) =
      N.val.presheaf.map (homOfLE inf_le_left).op (g.val.app V s) :=
    hf.symm.trans (hl.trans hg)
  have hr := congrArg (fun t ↦ TopCat.Presheaf.germ N.val.presheaf W x (show x ∈ W from ⟨hx, hxU⟩) t) he
  exact (TopCat.Presheaf.germ_res_apply N.val.presheaf
    (homOfLE (inf_le_left : W ≤ V.unop)) x (show x ∈ W from ⟨hx,hxU⟩)
      (f.val.app V s)).symm.trans
    (hr.trans (TopCat.Presheaf.germ_res_apply N.val.presheaf
      (homOfLE (inf_le_left : W ≤ V.unop)) x (show x ∈ W from ⟨hx,hxU⟩) (g.val.app V s)))

#print axioms sheafModule_hom_ext_over
end HodgeLean.Foundations.LefschetzOneOne
