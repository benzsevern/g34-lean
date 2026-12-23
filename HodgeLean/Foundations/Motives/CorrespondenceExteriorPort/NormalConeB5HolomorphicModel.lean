module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Holomorphic

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open Filter Topology Set
open HodgeLean.Foundations.Analytic

theorem a3b5_holMap_local_representation
    {M : Type} [TopologicalSpace M] (S : an_ReducedSpace M)
    {U : Set M} (hU : IsOpen U) {n : ℕ} (f : M → (Fin n → ℂ))
    (hf : ∀ j, S.IsHolFun (fun y : U ↦ f y j)) (x : M) (hx : x ∈ U)
    (i : S.atlas.ι) (hi : x ∈ (S.atlas.chart i).dom) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧
      ∃ H : (Fin (S.atlas.chart i).n → ℂ) → (Fin n → ℂ),
        AnalyticAt ℂ H ((S.atlas.chart i).toFun x) ∧
        ∀ y ∈ N ∩ (S.atlas.chart i).dom, f y = H ((S.atlas.chart i).toFun y) := by
  classical
  have hrep := fun j ↦ hf j ⟨x, hx⟩ i hi
  choose N hN hxN H hH heq using hrep
  refine ⟨U ∩ ⋂ j, N j, hU.inter (isOpen_iInter_of_finite hN),
    ⟨hx, mem_iInter.mpr hxN⟩, inter_subset_left,
    (fun z j ↦ H j z), AnalyticAt.pi hH, ?_⟩
  intro y hy
  funext j
  exact heq j ⟨y, hy.1.1⟩ ⟨mem_iInter.mp hy.1.2 j, hy.2⟩

#print axioms a3b5_holMap_local_representation
end HodgeLean.Adapters
