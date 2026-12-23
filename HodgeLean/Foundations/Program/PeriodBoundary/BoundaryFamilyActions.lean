module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistHolomorphic

@[expose] public section


/-! # Holomorphic actions on local frame families -/
noncomputable section
open Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Program
open HodgeBlocks

/-- A holomorphic scalar multiple of a fixed nilpotent endomorphism acts
by its finite exponential on holomorphic local frame families.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.16); Griffiths III,
Publ. Math. IHES 38 (1970), §1, local frames. -/
theorem boundary_holomorphicFamily_expNil
    {E B H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (N : Module.End ℂ H) (hN : IsNilpotent N) (c : B → ℂ)
    (F : B → Submodule ℂ H) (U : Set B)
    (hc : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω c U)
    (hF : d1_IsHolomorphicFamilyOn E F U) :
    d1_IsHolomorphicFamilyOn E (fun u ↦ (F u).map (e1_expNil (c u • N))) U := by
  intro z hz
  obtain ⟨O, hO, hzO, hOU, k, σ, hσ, hspan⟩ := hF z hz
  refine ⟨O, hO, hzO, hOU, k, fun j u ↦ e1_expNil (c u • N) (σ j u), ?_, ?_⟩
  · intro j
    simpa only [Fintype.sum_unique] using
      boundary_expNil_action_holomorphic (fun _ : Unit ↦ N) (fun _ ↦ c)
        (σ j) O (fun _ ↦ hc.mono hOU) (hσ j)
  · intro u hu
    have hinj := ((Module.End.isUnit_iff _).mp
      (LimitMixedHodgeTop2.expNil_isUnit (hN.smul (c u)))).1
    refine ⟨(hspan u hu).1.map' _ (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
    change Submodule.span ℂ (Set.range fun j ↦ e1_expNil (c u • N) (σ j u)) =
      (F u).map (e1_expNil (c u • N))
    rw [← (hspan u hu).2, Submodule.map_span, ← Set.range_comp]
    rfl

#print axioms boundary_holomorphicFamily_expNil
/-- A fixed linear equivalence sends holomorphic local frames to holomorphic
local frames of their image subspaces.
Source: Griffiths III, Publ. Math. IHES 38 (1970), §1, change of marking. -/
theorem boundary_holomorphicFamily_linearEquiv
    {E B H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    [AddCommGroup H'] [Module ℂ H'] [Module.Finite ℂ H']
    (g : H ≃ₗ[ℂ] H') (F : B → Submodule ℂ H) (U : Set B)
    (hF : d1_IsHolomorphicFamilyOn E F U) :
    d1_IsHolomorphicFamilyOn E (fun u ↦ (F u).map g.toLinearMap) U := by
  intro z hz
  obtain ⟨O, hO, hzO, hOU, k, σ, hσ, hspan⟩ := hF z hz
  refine ⟨O, hO, hzO, hOU, k, fun j u ↦ g (σ j u), ?_, ?_⟩
  · intro j
    exact d1per_isHolomorphicOn_linear E g.toLinearMap (hσ j)
  · intro u hu
    refine ⟨(hspan u hu).1.map' _ (LinearMap.ker_eq_bot.mpr g.injective), ?_⟩
    change Submodule.span ℂ (Set.range fun j ↦ g (σ j u)) = (F u).map g.toLinearMap
    rw [← (hspan u hu).2, Submodule.map_span, ← Set.range_comp]
    rfl

#print axioms boundary_holomorphicFamily_linearEquiv
end HodgeLean.Foundations.Program
