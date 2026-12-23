module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionDefs

import all HodgeLean.Foundations.Program.G34Native.RetainedCoverComparisonProofs
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cExtension

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

set_option maxHeartbeats 400000 in
theorem compact_cover_extend_over_motion_aux {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r)
    (m : OnePoint ℂ ≃ₜ OnePoint ℂ) (A : C.puncturedSurface ≃ₜ D.puncturedSurface)
    (hbase : ∀ z, (D.puncturedMap (A z)).val = m (C.puncturedMap z).val)
    (hdeck : ∀ (g : G) z, A (g • z) = g • A z) :
    Nonempty {E : C.C ≃ₜ D.C //
      (∀ z : C.puncturedSurface, E z.val = (A z).val) ∧
      (∀ x, D.map (E x) = m (C.map x)) ∧
      ∀ (g : G) x, E (g • x) = g • E x} := by
  let ι : C.puncturedSurface → C.C := Subtype.val
  let δ : D.puncturedSurface → D.C := Subtype.val
  let j : C.puncturedSurface → D.C := δ ∘ A
  obtain ⟨hi, hdi, hfi⟩ := retainedCover_puncturedInclusion C
  obtain ⟨hd, hdd, hfd⟩ := retainedCover_puncturedInclusion D
  have hr : Set.range j = Set.range δ := A.surjective.range_comp δ
  have hdj : DenseRange j := by
    change Dense (Set.range j)
    rw [hr]
    exact hdd
  have hfj : (Set.range j)ᶜ.Finite := by
    rw [hr]
    exact hfd
  have hfin (y : OnePoint ℂ) : ((m ∘ C.map) ⁻¹' {y}).Finite := by
    refine (retainedCover_finiteFiber C (m.symm y)).subset ?_
    intro x hx
    exact Set.mem_singleton_iff.mpr
      (m.injective ((Set.mem_singleton_iff.mp hx).trans (m.apply_symm_apply y).symm))
  obtain ⟨E, hE, hp, _⟩ := b6m_topological_filling_comparison
    ι hi hdi hfi (b4cov_goodPoint (Module.finrank_self ℂ))
    j (hd.comp A.isOpenEmbedding) hdj hfj (b4cov_goodPoint (Module.finrank_self ℂ))
    (m ∘ C.map) (m.continuous.comp C.holomorphic_map.continuous)
    D.map D.holomorphic_map.continuous hbase hfin (retainedCover_finiteFiber D)
  refine ⟨⟨E, hE, hp, ?_⟩⟩
  intro g x
  have heq := hdi.equalizer (E.continuous.comp (C.holomorphic_action g).continuous)
    ((D.holomorphic_action g).continuous.comp E.continuous) (by
      funext z
      change E (ι (g • z)) = g • E (ι z)
      rw [hE, hE]
      exact congrArg Subtype.val (hdeck g z))
  exact congrFun heq x

#print axioms compact_cover_extend_over_motion_aux

end HodgeLean.Foundations.Program.G34Native
