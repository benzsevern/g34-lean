module
-- shake: keep-all

public import Mathlib.Topology.Covering.Quotient

@[expose] public section

open scoped Topology

noncomputable section

namespace HodgeLean.Foundations.ProductQuotientCover

theorem isQuotientCoveringMap_id_prodMap_aux
    {B E X G : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E]
    {p : E → X} (hp : IsQuotientCoveringMap p G) :
    letI : MulAction G B :=
      { smul := fun _ b ↦ b
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    IsQuotientCoveringMap (Prod.map (id : B → B) p) G := by
  letI : MulAction G B :=
    { smul := fun _ b ↦ b
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  change IsQuotientCoveringMap (Prod.map (id : B → B) p) G
  refine
    { toIsQuotientMap :=
        (IsOpenQuotientMap.id.prodMap hp.isOpenQuotientMap).isQuotientMap
      continuous_const_smul := fun g ↦ continuous_fst.prodMk
        ((hp.continuous_const_smul g).comp continuous_snd)
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro x y
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (congrArg Prod.snd h)
      exact ⟨g, Prod.ext (congrArg Prod.fst h).symm hg⟩
    · rintro ⟨g, hg⟩
      exact Prod.ext (congrArg Prod.fst hg).symm
        (hp.apply_eq_iff_mem_orbit.mpr ⟨g, congrArg Prod.snd hg⟩)
  · rintro ⟨b, z⟩
    obtain ⟨U, hU, hdisjoint⟩ := hp.disjoint z
    refine ⟨Set.univ ×ˢ U, ?_, ?_⟩
    · rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem hU
    · rintro g ⟨y, ⟨⟨x, hx, hxy⟩, hy⟩⟩
      exact hdisjoint g ⟨y.2, ⟨x.2, hx.2, congrArg Prod.snd hxy⟩, hy.2⟩

#print axioms isQuotientCoveringMap_id_prodMap_aux

end HodgeLean.Foundations.ProductQuotientCover
