module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

/-! # Properness from local products with a compact fibre -/
noncomputable section
open Filter Set Topology
namespace HodgeLean.Foundations.Library

/-- A continuous family locally trivial over whole base neighbourhoods with
compact model fibre has proper projection. Local charts need not trivialize
the family globally, and no compactness of the base is required.
Source: the ultrafilter criterion for proper maps, Mathlib
`isProperMap_iff_ultrafilter`; compactness of the model fibre. -/
theorem isProperMap_of_compact_local_products
    {T B F : Type*} [TopologicalSpace T] [TopologicalSpace B]
    [TopologicalSpace F] [CompactSpace F]
    (p : T → B) (hp : Continuous p)
    (hlocal : ∀ b : B, ∃ (U : Set B) (e : OpenPartialHomeomorph T (B × F)),
      IsOpen U ∧ b ∈ U ∧ e.source = p ⁻¹' U ∧ e.target = U ×ˢ Set.univ ∧
        ∀ x ∈ e.source, (e x).1 = p x) : IsProperMap p := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hp, ?_⟩
  intro 𝒰 b hb
  obtain ⟨U, e, hU, hbU, hsource, htarget, hparam⟩ := hlocal b
  have hs : ∀ᶠ x in (𝒰 : Filter T), x ∈ e.source := by
    filter_upwards [hb.eventually (hU.mem_nhds hbU)] with x hx
    rwa [hsource]
  obtain ⟨v, _, hv⟩ := isCompact_univ.ultrafilter_le_nhds
    (Ultrafilter.map (fun x : T ↦ (e x).2) 𝒰) (by simp)
  have hv' : Tendsto (fun x : T ↦ (e x).2) (𝒰 : Filter T) (𝓝 v) := hv
  have hfirst : Tendsto (fun x : T ↦ (e x).1) (𝒰 : Filter T) (𝓝 b) :=
    hb.congr' (hs.mono fun x hx ↦ (hparam x hx).symm)
  have he : Tendsto e (𝒰 : Filter T) (𝓝 (b, v)) := hfirst.prodMk_nhds hv'
  have ht : (b, v) ∈ e.target := by rw [htarget]; exact ⟨hbU, Set.mem_univ _⟩
  have hinv := (e.continuousAt_symm ht).tendsto.comp he
  have hid : Tendsto (id : T → T) (𝒰 : Filter T) (𝓝 (e.symm (b, v))) :=
    hinv.congr' (hs.mono fun x hx ↦ e.left_inv hx)
  refine ⟨e.symm (b, v), ?_, ?_⟩
  · exact (hparam _ (e.map_target ht)).symm.trans
      (congrArg Prod.fst (e.right_inv ht))
  · simpa only [Filter.Tendsto, Filter.map_id] using hid

#print axioms isProperMap_of_compact_local_products
end HodgeLean.Foundations.Library
