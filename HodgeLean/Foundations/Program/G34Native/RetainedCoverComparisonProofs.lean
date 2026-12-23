module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricCover

import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cExtension

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

private theorem retainedCover_finiteFiber {G : Type} [Group G] [Finite G] {r : ℕ}
    (C : GaloisCurveCover G r) (y : OnePoint ℂ) : (C.map ⁻¹' {y}).Finite := by
  obtain ⟨x, hx⟩ := C.surjective y
  refine (Set.finite_range (fun g : G ↦ g • x)).subset ?_
  intro z hz
  obtain ⟨g, hg⟩ := C.galois.2 x z (hx.trans (Set.mem_singleton_iff.mp hz).symm)
  exact ⟨g, hg⟩

private theorem retainedCover_puncturedInclusion {G : Type} [Group G] [Finite G] {r : ℕ}
    (C : GaloisCurveCover G r) :
    let ι : C.puncturedSurface → C.C := Subtype.val
    IsOpenEmbedding ι ∧ DenseRange ι ∧ (Set.range ι)ᶜ.Finite := by
  let ι : C.puncturedSurface → C.C := Subtype.val
  have hr : Set.range ι = C.map ⁻¹' (Set.range C.branch)ᶜ := by
    ext x
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have ho : IsOpen (C.map ⁻¹' (Set.range C.branch)ᶜ) :=
    (Set.finite_range C.branch).isClosed.isOpen_compl.preimage C.holomorphic_map.continuous
  have hs : Function.Surjective C.puncturedMap := by
    intro y
    obtain ⟨x, hx⟩ := C.surjective y
    have hm : x ∈ C.puncturedSurface.carrier := by
      change C.map x ∈ C.puncturedBase
      rw [hx]
      exact y.property
    exact ⟨⟨x, hm⟩, Subtype.ext hx⟩
  refine ⟨ho.isOpenEmbedding_subtypeVal,
    b6m_filling_denseRange _ (Set.finite_range C.branch) C.puncturedMap hs C.map ι
      C.holomorphic_map hr (fun _ ↦ rfl), ?_⟩
  rw [hr, ← Set.preimage_compl, compl_compl]
  exact (Set.finite_range C.branch).preimage' fun y _ ↦ retainedCover_finiteFiber C y

set_option maxHeartbeats 400000 in
theorem compact_cover_extend_labelled_aux {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r)
    (A : C.puncturedSurface ≃ₜ D.puncturedSurface)
    (hbase : ∀ z, (D.puncturedMap (A z)).val = (C.puncturedMap z).val)
    (hdeck : ∀ (g : G) z, A (g • z) = g • A z) :
    ∃! E : C.C ≃ₜ D.C,
      (∀ z : C.puncturedSurface, E z.val = (A z).val) ∧
      (∀ x, D.map (E x) = C.map x) ∧
      ∀ (g : G) x, E (g • x) = g • E x := by
  let ι : C.puncturedSurface → C.C := Subtype.val
  let δ : D.puncturedSurface → D.C := Subtype.val
  let j : C.puncturedSurface → D.C := δ ∘ A
  obtain ⟨hi, hdi, hfi⟩ := retainedCover_puncturedInclusion C
  obtain ⟨hd, hdd, hfd⟩ := retainedCover_puncturedInclusion D
  have hr : Set.range j = Set.range δ := A.surjective.range_comp δ
  have hj : IsOpenEmbedding j := hd.comp A.isOpenEmbedding
  have hdj : DenseRange j := by
    change Dense (Set.range j)
    rw [hr]
    exact hdd
  have hfj : (Set.range j)ᶜ.Finite := by
    rw [hr]
    exact hfd
  obtain ⟨E, hE, hp, hu⟩ := b6m_topological_filling_comparison
    ι hi hdi hfi (b4cov_goodPoint (Module.finrank_self ℂ)) j hj hdj hfj
    (b4cov_goodPoint (Module.finrank_self ℂ))
    C.map C.holomorphic_map.continuous D.map D.holomorphic_map.continuous hbase
    (retainedCover_finiteFiber C) (retainedCover_finiteFiber D)
  refine ⟨E, ⟨hE, hp, ?_⟩, ?_⟩
  · intro g x
    have h := hdi.equalizer (E.continuous.comp (C.holomorphic_action g).continuous)
      ((D.holomorphic_action g).continuous.comp E.continuous) (by
        funext z
        change E (ι (g • z)) = g • E (ι z)
        rw [hE, hE]
        exact congrArg Subtype.val (hdeck g z))
    exact congrFun h x
  · intro E' hE'
    exact Homeomorph.ext (hu ⟨E', E'.continuous⟩ hE'.1)

#print axioms compact_cover_extend_labelled_aux

end HodgeLean.Foundations.Program.G34Native
