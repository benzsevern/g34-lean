module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualMonodromy
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualLiftedPeriod
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryExponentialFrames

@[expose] public section

/-! # Holomorphy of the actual simultaneous untwist on the covering chart -/
noncomputable section
open Manifold
open scoped UpperHalfPlane ContDiff
namespace HodgeLean.Foundations.Program

/-- Commuting nilpotent rational operators remain a nilpotent cone after complexification.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_complex_nilpotent_sum {H ι : Type*} [AddCommGroup H] [Module ℚ H]
    [Fintype ι] (N : ι → Module.End ℚ H) (hn : ∀ i, IsNilpotent (N i))
    (hc : ∀ i j, Commute (N i) (N j)) (a : ι → ℂ) :
    IsNilpotent (∑ i, a i • (N i).baseChange ℂ) := by
  have hn' : ∀ i, IsNilpotent ((N i).baseChange ℂ) := by
    intro i
    obtain ⟨k, hk⟩ := hn i
    exact ⟨k, by rw [← LinearMap.baseChange_pow, hk, LinearMap.baseChange_zero]⟩
  have hc' : ∀ i j, Commute ((N i).baseChange ℂ) ((N j).baseChange ℂ) := by
    intro i j
    show _ * _ = _ * _
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, (hc i j).eq]
  exact Commute.isNilpotent_sum (fun i _ ↦ (hn' i).smul (a i))
    (fun i j _ _ ↦ ((hc' i j).smul_left (a i)).smul_right (a j))

/-- The simultaneous untwist defined by unit B has holomorphic local frames on the
actual upper-half-plane chart. The reference fibre and all coordinate logarithms are retained.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_actual_untwist_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : boundary_upperChart n)
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy V (boundary_upperChart_homeomorph n z₀) j).toLinearMap - 1))
    (p : ℤ) :
    d1_IsHolomorphicFamilyOn (Fin n → ℂ)
      (fun z ↦ boundary_untwisted V (boundary_upperChart_homeomorph n z₀)
        (boundary_upperChart_homeomorph n z) p) Set.univ := by
  have hlogs := boundary_actual_logs V (boundary_upperChart_homeomorph n z₀) hu
  let A := fun j ↦ (e1_monodromyLog
    (boundary_monodromy V (boundary_upperChart_homeomorph n z₀) j).toLinearMap).baseChange ℂ
  let a := fun (j : Fin n) (z : boundary_upperChart n) ↦ z.val j
  have ha : ∀ j, ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω (a j) Set.univ := by
    intro j
    have h : ContDiff ℂ ω (fun z : Fin n → ℂ ↦ z j) := by fun_prop
    exact (h.contMDiff.comp contMDiff_subtype_val).contMDiffOn
  have hN : ∀ z : boundary_upperChart n, z ∈ Set.univ →
      IsNilpotent (∑ j, a j z • A j) := by
    intro z _
    exact boundary_complex_nilpotent_sum _ hlogs.1 hlogs.2 (fun j ↦ z.val j)
  exact boundary_exp_family_holomorphic A a Set.univ ha hN
    (fun z ↦ boundary_lifted V (boundary_upperChart_homeomorph n z₀)
      (boundary_upperChart_homeomorph n z) p)
    (boundary_actual_lifted_holomorphic V z₀ p)

end HodgeLean.Foundations.Program
