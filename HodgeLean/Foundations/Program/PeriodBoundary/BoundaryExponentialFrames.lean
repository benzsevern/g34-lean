module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryExponentialHolomorphy
public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2

@[expose] public section

/-! # Holomorphic frame transport by a simultaneous nilpotent exponential -/
noncomputable section
open Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Program
variable {E B H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B]
  [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- A nilpotent exponential is injective on the full complexified fibre.
Source: Bourbaki, Groupes et algèbres de Lie, ch. II, §6, no. 1.
-/
theorem boundary_exp_injective (N : Module.End ℂ H) (hN : IsNilpotent N) :
    Function.Injective (e1_expNil N) :=
  ((Module.End.isUnit_iff _).mp (LimitMixedHodgeTop2.expNil_isUnit hN)).injective

/-- Applying the simultaneous exponential preserves holomorphic independent local frames.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_exp_family_holomorphic {ι : Type*} [Fintype ι]
    (A : ι → Module.End ℂ H) (a : ι → B → ℂ) (U : Set B)
    (ha : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (a i) U)
    (hN : ∀ b ∈ U, IsNilpotent (∑ i, a i b • A i))
    (G : B → Submodule ℂ H) (hG : d1_IsHolomorphicFamilyOn E G U) :
    d1_IsHolomorphicFamilyOn E
      (fun b ↦ (G b).map (e1_expNil (∑ i, a i b • A i))) U := by
  intro b hb
  obtain ⟨W, hWo, hbW, hWU, r, s, hs, hfr⟩ := hG b hb
  refine ⟨W, hWo, hbW, hWU, r,
    fun i c ↦ e1_expNil (∑ j, a j c • A j) (s i c),
    fun i ↦ boundary_exp_action_holomorphic A a W (fun j ↦ (ha j).mono hWU) (s i) (hs i),
    fun c hc ↦ ?_⟩
  obtain ⟨hli, hspan⟩ := hfr c hc
  have hinj := boundary_exp_injective (∑ j, a j c • A j) (hN c (hWU hc))
  refine ⟨hli.map' _ (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
  change Submodule.span ℂ (Set.range fun i ↦
    e1_expNil (∑ j, a j c • A j) (s i c)) =
      (G c).map (e1_expNil (∑ j, a j c • A j))
  rw [← hspan, Submodule.map_span, ← Set.range_comp]
  rfl
end HodgeLean.Foundations.Program
