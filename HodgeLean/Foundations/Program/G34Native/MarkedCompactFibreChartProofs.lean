module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphDefs

import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorff

/-! Auxiliary target for the matched local chart in the marked compact fibre. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover)

local notation "B" => boundary_punctured 17

private theorem attachedFibreDisc_isOpenEmbedding
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    {b : B} (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b) :
    IsOpenEmbedding (attachedFibreDisc a u hu) := by
  have hpatch : Continuous (patchMap a) :=
    continuous_coinduced_rng.comp (continuous_inr.comp continuous_sigmaMk)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((hpatch.comp (continuous_const.prodMk continuous_id)).subtype_mk _) ?_ ?_
  · intro z w h
    have hp := patchMap_injective a (congrArg Subtype.val h)
    exact congrArg Prod.snd hp
  · intro U hU
    have he : attachedFibreDisc a u hu '' U =
        Subtype.val ⁻¹' (patchMap a '' (Prod.snd ⁻¹' U)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(u, z), hz, rfl⟩
      · rintro ⟨⟨v, z⟩, hz, hy⟩
        have hv : v.val.val = b :=
          (congrArg Prod.fst (MarkedCompactTotalProofs.baseMap_patchMap a (v, z))).symm.trans
            ((congrArg (fun q ↦ (baseMap q).1) hy).trans y.property)
        have huv : v = u := Subtype.ext (Subtype.ext (hv.trans hu.symm))
        subst v
        exact ⟨z, hz, Subtype.ext hy⟩
    rw [he]
    exact (patchMap_open hcover a _ (hU.preimage continuous_snd)).preimage
      continuous_subtype_val

open MarkedCompactFibreSeam in
set_option maxHeartbeats 400000 in
theorem printed_centre_matched_chart_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j) :
    ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b)
      (e : OpenPartialHomeomorph (centreCover b).C (CompactFibre b)),
      a.label = j ∧ x ∈ e.source ∧
      e x = attachedFibreDisc a u hu ⟨0, by norm_num⟩ ∧
      ∀ x' ∈ e.source, x' ≠ x →
        (centreCover b).map x' ∉ Set.range (centreCover b).branch ∧
        (x', e x') ∈ printedFibrePathGraph h b := by
  let zero : PowerDisc.Disc := ⟨0, by norm_num⟩
  let : Nonempty PowerDisc.Disc := ⟨zero⟩
  obtain ⟨f, d, hfOpen, hdOpen, hf₀, hd₀, hd, hf⟩ :=
    MarkedCompactFibreLocalGraphProofs.printed_centre_square_open_disc b j x hx
  obtain ⟨a, u, hu, flip, hj, hg₀, hgraph⟩ :=
    MarkedCompactFibreLocalGraphProofs.printed_square_disc_match_patch_signed hcover h b j f d
      hd₀ hd hf
  let g := signedPatchCoordinate flip d
  have hgOpen : IsOpenEmbedding g := by
    cases flip
    · exact hdOpen
    · exact (PowerDisc.rotation (-1) (by norm_num)).isOpenEmbedding.comp hdOpen
  let F := hfOpen.toOpenPartialHomeomorph (⇑f)
  let k := attachedFibreDisc a u hu ∘ g
  have hkOpen : IsOpenEmbedding k := (attachedFibreDisc_isOpenEmbedding hcover a u hu).comp hgOpen
  let G := hkOpen.toOpenPartialHomeomorph k
  let e := F.symm.trans G
  have hsource : e.source = Set.range f := by
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, F, G,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      preimage_univ, inter_univ]
  have hfx (z : PowerDisc.Disc) : e (f z) = attachedFibreDisc a u hu (g z) := by
    rw [show e (f z) = G (F.symm (f z)) from rfl]
    rw [hfOpen.toOpenPartialHomeomorph_left_inv]
    exact congrFun (hkOpen.toOpenPartialHomeomorph_apply k) z
  refine ⟨a, u, hu, e, hj, ?_, ?_, ?_⟩
  · rw [hsource]
    exact ⟨zero, hf₀⟩
  · exact (congrArg e hf₀.symm).trans ((hfx zero).trans (congrArg _ hg₀))
  · intro x' hx' hne
    rw [hsource] at hx'
    obtain ⟨z, rfl⟩ := hx'
    have hz : z.val ≠ 0 := fun he ↦ hne ((congrArg f (Subtype.ext he : z = zero)).trans hf₀)
    rw [hfx]
    have hp := (hgraph z hz).2
    refine ⟨?_, hp⟩
    obtain ⟨w, p, he, _⟩ := hp
    rw [show f z = _ from he]
    exact ((centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      p (Classical.choose (h b))).val.property

#print axioms printed_centre_matched_chart_aux

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
