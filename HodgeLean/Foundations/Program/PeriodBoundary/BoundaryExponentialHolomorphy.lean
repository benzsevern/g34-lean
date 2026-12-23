module

public import HodgeLean.Foundations.Program.VariationHodge
public import HodgeLean.Foundations.Program.MonodromyLinearDefs

@[expose] public section

/-! # Holomorphy of the simultaneous finite exponential action -/
noncomputable section
open Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Program

variable {E B H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B]
  [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- Holomorphic scalar multiplication in finite flat coordinates.
Source: Griffiths, Periods of integrals III, §1 (holomorphic flat frames).
-/
theorem boundary_holomorphic_smul {U : Set B} {a : B → ℂ} {s : B → H}
    (ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω a U) (hs : d1_IsHolomorphicOn E s U) :
    d1_IsHolomorphicOn E (fun b ↦ a b • s b) U := by
  have h := ha.smul hs
  apply h.congr
  intro b _
  exact (d1_coord H).map_smul (a b) (s b)

/-- Finite sums of holomorphic vectors are holomorphic in the same coordinates.
Source: Griffiths, Periods of integrals III, §1.
-/
theorem boundary_holomorphic_sum {ι : Type*} (t : Finset ι) {U : Set B}
    (s : ι → B → H) (hs : ∀ i ∈ t, d1_IsHolomorphicOn E (s i) U) :
    d1_IsHolomorphicOn E (fun b ↦ ∑ i ∈ t, s i b) U := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    show ContMDiffOn _ _ _ _ _
    simpa only [Finset.sum_empty, Function.comp_def, map_zero] using
      (contMDiffOn_const : ContMDiffOn 𝓘(ℂ, E)
        𝓘(ℂ, Fin (Module.finrank ℂ H) → ℂ) ω (fun _ : B ↦ (0 : Fin (Module.finrank ℂ H) → ℂ)) U)
  | @insert i t hi ih =>
    have h := (hs i (Finset.mem_insert_self i t)).add
      (ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)))
    apply h.congr
    intro b _
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_insert hi, map_add]

/-- A finite simultaneous exponential acting on a holomorphic vector is holomorphic.
No nilpotence is required for this polynomial statement; the truncation is the fixed
fibre dimension used in E1 and B's actual untwist.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_exp_action_holomorphic {ι : Type*} [Fintype ι]
    (A : ι → Module.End ℂ H) (a : ι → B → ℂ) (U : Set B)
    (ha : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (a i) U)
    (s : B → H) (hs : d1_IsHolomorphicOn E s U) :
    d1_IsHolomorphicOn E
      (fun b ↦ e1_expNil (∑ i, a i b • A i) (s b)) U := by
  have hp : ∀ k : ℕ, d1_IsHolomorphicOn E
      (fun b ↦ ((∑ i, a i b • A i) ^ k) (s b)) U := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hs
    | succ k ih =>
      have h := boundary_holomorphic_sum Finset.univ
        (fun i b ↦ a i b • A i (((∑ j, a j b • A j) ^ k) (s b)))
        (fun i _ ↦ boundary_holomorphic_smul (ha i)
          (d1per_isHolomorphicOn_linear E (A i) ih))
      simpa only [pow_succ', Module.End.mul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply] using h
  have h := boundary_holomorphic_sum (Finset.range (Module.finrank ℂ H))
    (fun k b ↦ ((k.factorial : ℂ)⁻¹) • ((∑ i, a i b • A i) ^ k) (s b))
    (fun k _ ↦ boundary_holomorphic_smul contMDiffOn_const (hp k))
  simpa only [e1_expNil, LinearMap.sum_apply, LinearMap.smul_apply] using h

end HodgeLean.Foundations.Program
