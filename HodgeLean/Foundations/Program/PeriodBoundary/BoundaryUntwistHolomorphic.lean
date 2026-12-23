module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryJointLiftedPeriod
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousLog

@[expose] public section


/-! # Holomorphic finite exponential action in manifold coordinates -/
noncomputable section
open Manifold
open scoped TensorProduct UpperHalfPlane ContDiff
namespace HodgeLean.Foundations.Program

/-- Finite endomorphism sums with holomorphic scalar coefficients act on
holomorphic vector-valued maps on any complex manifold.
Source: Griffiths III, Publ. Math. IHES 38 (1970), §1, flat coordinates. -/
theorem boundary_endomorphism_sum_action_holomorphic
    {E B H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {ι : Type*} [Fintype ι] (N : ι → Module.End ℂ H)
    (c : ι → B → ℂ) (f : B → H) (U : Set B)
    (hc : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (c j) U)
    (hf : d1_IsHolomorphicOn E f U) :
    d1_IsHolomorphicOn E (fun u ↦ (∑ j, c j u • N j) (f u)) U := by
  classical
  change ContMDiffOn _ _ _ (d1_coord H ∘ _) U
  refine contMDiffOn_pi_space.mpr fun i ↦ ?_
  simp only [Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact contMDiffOn_finsetSum fun j _ ↦
    (hc j).mul (contMDiffOn_pi_space.mp (d1per_isHolomorphicOn_linear E (N j) hf) i)

#print axioms boundary_endomorphism_sum_action_holomorphic

/-- The finite simultaneous exponential acts holomorphically in manifold
coordinates. Nilpotence is not needed for this finite polynomial assertion.
Source: Schmid, Invent. Math. 22 (1973), §4, the exponential untwist. -/
theorem boundary_expNil_action_holomorphic
    {E B H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {ι : Type*} [Fintype ι] (N : ι → Module.End ℂ H)
    (c : ι → B → ℂ) (f : B → H) (U : Set B)
    (hc : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (c j) U)
    (hf : d1_IsHolomorphicOn E f U) :
    d1_IsHolomorphicOn E (fun u ↦ e1_expNil (∑ j, c j u • N j) (f u)) U := by
  classical
  have hp : ∀ k : ℕ, d1_IsHolomorphicOn E
      (fun u ↦ ((∑ j, c j u • N j) ^ k) (f u)) U := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hf
    | succ k ih =>
      simpa only [pow_succ', Module.End.mul_apply] using
        boundary_endomorphism_sum_action_holomorphic N c
          (fun u ↦ ((∑ j, c j u • N j) ^ k) (f u)) U hc ih
  unfold e1_expNil
  change ContMDiffOn _ _ _ (d1_coord H ∘ _) U
  refine contMDiffOn_pi_space.mpr fun i ↦ ?_
  simp only [Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact contMDiffOn_finsetSum fun k _ ↦
    contMDiffOn_const.mul (contMDiffOn_pi_space.mp (hp k) i)

#print axioms boundary_expNil_action_holomorphic

/-- The actual simultaneous untwist has jointly holomorphic local frames
on the whole interior product cover, with the reference marking retained.
Source: Schmid, Invent. Math. 22 (1973), §4, the untwist in (4.12). -/
theorem boundary_untwisted_joint_holomorphic {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) (p : ℤ) :
    d1_IsHolomorphicFamilyOn (Fin n → ℂ)
      (fun z : boundary_upperDomain n ↦
        boundary_untwisted V z₀ (fun j ↦ ⟨z.val j, z.property j⟩) p) Set.univ := by
  intro z _
  obtain ⟨U, hU, hz, hUsub, k, σ, hσ, hspan⟩ :=
    boundary_lifted_joint_holomorphic V z₀ p z (Set.mem_univ _)
  let N := fun j ↦ (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ
  let c := fun j (u : boundary_upperDomain n) ↦ u.val j
  refine ⟨U, hU, hz, hUsub, k,
    fun i u ↦ e1_expNil (∑ j, c j u • N j) (σ i u), fun i ↦ ?_, fun u hu ↦ ?_⟩
  · apply boundary_expNil_action_holomorphic N c (σ i) U _ (hσ i)
    intro j
    have h : ContDiff ℂ ω (fun z : Fin n → ℂ ↦ z j) := by fun_prop
    exact (h.contMDiff.comp contMDiff_subtype_val).contMDiffOn
  · have hinj := (boundary_actual_expNil_bijective V z₀ hT u.val).1
    refine ⟨(hspan u hu).1.map' _ (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
    have hsp : Submodule.span ℂ (Set.range fun i ↦ σ i u) =
        boundary_lifted V z₀ (fun j ↦ ⟨u.val j, u.property j⟩) p := (hspan u hu).2
    change _ = boundary_untwisted V z₀ (fun j ↦ ⟨u.val j, u.property j⟩) p
    rw [boundary_untwisted, ← hsp, Submodule.map_span, ← Set.range_comp]
    rfl

#print axioms boundary_untwisted_joint_holomorphic
end HodgeLean.Foundations.Program
