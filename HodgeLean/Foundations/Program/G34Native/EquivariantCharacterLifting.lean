module

public import HodgeLean.Foundations.Program.G34Native.CellularAverageEvaluation

@[expose] public section

/-! # Equivariant characters lift to actual cellular cocycles -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type} [Group G] [Fintype G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : ℕ} (σ : G →* Matrix ι ι K) (g : Fin r → G)

/-- Every equivariant character of integral cellular homology is evaluation of an
actual equivariant cocycle of the same cellular complex.
Source: Hatcher, Algebraic Topology, §3.1, universal coefficients;
Brown, Cohomology of Groups, Ch. III, §5, averaging. -/
theorem equivariantCharacter_lift
    (hp : (List.ofFn g).prod = 1) (hG : (Fintype.card G : K) ≠ 0)
    (χ : hg2_H1 ℤ g →ₗ[ℤ] (ι → K))
    (hχ : ∀ h z, χ (hg2_H1act ℤ g h z) = σ h *ᵥ χ z) :
    ∃ c : hg_eqCocycles σ g, hg6_evalVec σ g c = χ := by
  have hex (i : ι) : ∃ a : LinearMap.ker (hg2_delta1 K K g),
      hg2_cocycleEval K g a = (LinearMap.proj i).comp χ := by
    obtain ⟨x, hx⟩ := hg2_uctMap_surjective K g hp ((LinearMap.proj i).comp χ)
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨a, hx⟩
  choose a ha using hex
  let c₀ : hg_Edge G r → ι → K := fun ε i => (a i).1 ε
  have hc₀ : hg_delta1 K (ι → K) g c₀ = 0 := by
    funext τ i
    have hi := congrFun (hg6_delta1_coord g c₀ i) τ
    rw [← hi]
    exact congrFun (LinearMap.mem_ker.mp (a i).2) τ
  let c : hg_eqCocycles σ g := ⟨cellularCochainAverage σ c₀,
    cellularCochainAverage_equivariant σ c₀,
    cellularCochainAverage_cocycle σ g c₀ hc₀⟩
  have hraw (z : LinearMap.ker (hg2_bd1 ℤ g)) :
      hg6_pairVec c₀ z.1 = χ (Submodule.Quotient.mk z) := by
    funext i
    have hi := LinearMap.congr_fun (ha i) (Submodule.Quotient.mk z)
    change hg2_evaluation _ K (fun ε => c₀ ε i) z.1 = χ (Submodule.Quotient.mk z) i at hi
    change (Finsupp.linearCombination ℤ (fun ε => c₀ ε i)) z.1 =
      χ (Submodule.Quotient.mk z) i at hi
    simpa only [hg6_pairVec, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul] using hi
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  change hg6_evalVec σ g c (Submodule.Quotient.mk z) = χ (Submodule.Quotient.mk z)
  rw [hg6_evalVec_mk]
  change hg6_pairVec (cellularCochainAverage σ c₀) z.1 = _
  rw [cellularCochainAverage_pair]
  have hact (h : G) : hg6_pairVec c₀ (hg2_chainAct1 ℤ h z.1) =
      σ h *ᵥ χ (Submodule.Quotient.mk z) := by
    let zh : LinearMap.ker (hg2_bd1 ℤ g) := ⟨hg2_chainAct1 ℤ h z.1, by
      rw [LinearMap.mem_ker, hg2_bd1_act, LinearMap.mem_ker.mp z.2, map_zero]⟩
    exact (hraw zh).trans (hχ h (Submodule.Quotient.mk z))
  simp only [hact, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
    Matrix.one_mulVec, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hG, one_smul]

#print axioms equivariantCharacter_lift
end HodgeLean.Foundations.Program.G34Native
