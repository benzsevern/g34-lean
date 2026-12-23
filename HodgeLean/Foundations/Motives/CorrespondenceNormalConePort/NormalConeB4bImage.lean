module

public import HodgeLean.Adapters.NormalConeB4Defs

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b4b_imageCycle_support {Z N : Scheme.{u}} (h : Z ⟶ N) (hN : IsNoetherian N) (n : N) :
    n ∈ ⋃ ξ ∈ (a3b3_imageCycle h hN).support, closure {ξ} ↔ n ∈ h.ker.support := by
  classical
  constructor
  · intro hn
    obtain ⟨ξ, hξ, hnξ⟩ := Set.mem_iUnion₂.1 hn
    have hξ' : ξ ∈ Set.range h.ker.subschemeι := by
      by_contra hne
      apply hξ
      simp only [a3b3_imageCycle, a3b2_idealCycle, Function.locallyFinsuppWithin.coe_sum,
        Finset.sum_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hne ⟨_, rfl⟩).elim
    rw [Scheme.IdealSheafData.range_subschemeι] at hξ'
    exact closure_minimal (Set.singleton_subset_iff.2 hξ') h.ker.support.isClosed hnξ
  · intro hn
    obtain ⟨n', rfl⟩ : n ∈ Set.range h.ker.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hn
    let η' := genericPoints.ofComponent
      (⟨irreducibleComponent n', irreducibleComponent_mem_irreducibleComponents n'⟩ :
        irreducibleComponents _)
    have hη'n : n' ∈ closure {η'.1} := by
      rw [(genericPoints.isGenericPoint_ofComponent _).def]
      exact mem_irreducibleComponent
    refine Set.mem_iUnion₂.2 ⟨h.ker.subschemeι η'.1, ?_, ?_⟩
    · rw [Function.mem_support]
      simp only [a3b3_imageCycle]
      rw [a3b2_idealCycle_apply _ _ _ η']
      exact_mod_cast (a3b2_genericLength_pos _ _ η').ne'
    · have := image_closure_subset_closure_image (f := h.ker.subschemeι) (s := {η'.1})
        (Scheme.Hom.continuous _) ⟨n', hη'n, rfl⟩
      rwa [Set.image_singleton] at this

theorem a3b4b_imageCycle_support_of_isClosedImmersion {Z N : Scheme.{u}} (h : Z ⟶ N)
    [IsClosedImmersion h] (hN : IsNoetherian N) (n : N) :
    n ∈ ⋃ ξ ∈ (a3b3_imageCycle h hN).support, closure {ξ} ↔ n ∈ Set.range h := by
  rw [a3b4b_imageCycle_support, ← SetLike.mem_coe, Scheme.Hom.support_ker,
    h.isClosedEmbedding.isClosed_range.closure_eq]

end HodgeLean.Adapters
