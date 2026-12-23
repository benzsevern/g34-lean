module

public import HodgeLean.Foundations.Program.VariationHodgePeriod

@[expose] public section


/-! # Pullback of holomorphic families of reference subspaces -/
noncomputable section
open Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Program

/-- Holomorphic local frames pull back along a holomorphic map of complex
manifolds on the specified open set.
Source: Griffiths III, Publ. Math. IHES 38 (1970), §1, local period maps. -/
theorem boundary_holomorphicFamily_comp
    {E E' B C H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace B] [ChartedSpace E B]
    [TopologicalSpace C] [ChartedSpace E' C]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (F : C → Submodule ℂ H) (U : Set C) (hF : d1_IsHolomorphicFamilyOn E' F U)
    (f : B → C) (W : Set B) (hW : IsOpen W)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E') ω f W) (hmap : Set.MapsTo f W U) :
    d1_IsHolomorphicFamilyOn E (F ∘ f) W := by
  intro b hb
  obtain ⟨O, hO, hfb, hOU, k, σ, hσ, hspan⟩ := hF (f b) (hmap hb)
  let D := W ∩ f ⁻¹' O
  have hD : IsOpen D := hf.continuousOn.isOpen_inter_preimage hW hO
  refine ⟨D, hD, ⟨hb, hfb⟩, Set.inter_subset_left, k,
    fun i ↦ σ i ∘ f, fun i ↦ ?_, fun z hz ↦ ?_⟩
  · exact (hσ i).comp (hf.mono Set.inter_subset_left) (fun _ hz ↦ hz.2)
  · exact hspan (f z) hz.2

#print axioms boundary_holomorphicFamily_comp
end HodgeLean.Foundations.Program
