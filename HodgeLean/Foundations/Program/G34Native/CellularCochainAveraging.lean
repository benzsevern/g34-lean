module

public import HodgeLean.Foundations.Program.G34Native.EquivariantCellularCharacters

@[expose] public section

/-! # Normalized averaging on the original cellular cochains -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type} [Group G] [Fintype G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : ℕ} (σ : G →* Matrix ι ι K) (g : Fin r → G)

/-- Reynolds averaging with the original left action on sheet labels.
Source: Brown, Cohomology of Groups, Ch. III, §5; Serre, §2.3. -/
def cellularCochainAverage (c : hg_Edge G r → ι → K) : hg_Edge G r → ι → K :=
  fun ε => (Fintype.card G : K)⁻¹ • ∑ h : G, σ h⁻¹ *ᵥ c (hg_actEdge h ε)

/-- The normalized average is an equivariant cochain for the supplied representation.
Source: Brown, Ch. III, §5, averaging over a finite group. -/
theorem cellularCochainAverage_equivariant (c : hg_Edge G r → ι → K) :
    cellularCochainAverage σ c ∈ hg_eqCochain1 σ := by
  intro k ε
  simp only [cellularCochainAverage, hg_actEdge_mul, Matrix.mulVec_smul,
    Matrix.mulVec_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun h => ?_)
  change σ h⁻¹ *ᵥ c (hg_actEdge (h * k) ε) =
    σ k *ᵥ (σ (h * k)⁻¹ *ᵥ c (hg_actEdge (h * k) ε))
  rw [Matrix.mulVec_mulVec, ← map_mul]
  have hh : k * (h * k)⁻¹ = h⁻¹ := by group
  rw [hh]

/-- Averaging retains cocycles in the same cellular complex.
Source: Brown, Ch. III, §5, the Reynolds operator is a cochain map. -/
theorem cellularCochainAverage_cocycle (c : hg_Edge G r → ι → K)
    (hc : hg_delta1 K (ι → K) g c = 0) :
    hg_delta1 K (ι → K) g (cellularCochainAverage σ c) = 0 := by
  funext τ
  rw [hg_delta1_eq]
  simp only [cellularCochainAverage, ← smul_sub, ← smul_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Matrix.mulVec_sub, ← Matrix.mulVec_add]
  have hterm (h : G) :
      c (hg_actEdge h (hg_face0 g τ)) - c (hg_actEdge h (hg_face1 τ)) +
        c (hg_actEdge h (hg_face2 τ)) = 0 := by
    rcases τ with ⟨i, x⟩ | ⟨i, x⟩
    · exact congrFun hc (Sum.inl (i, h * x))
    · have hi := congrFun hc (Sum.inr (i, h * x))
      simpa only [hg_delta1_eq, hg_face0, hg_face1, hg_face2, hg_actEdge,
        mul_assoc, Pi.zero_apply] using hi
  simp only [hterm, Matrix.mulVec_zero, Finset.sum_const_zero, smul_zero, Pi.zero_apply]

/-- An equivariant cochain is fixed with the exact group-order normalization.
Source: Serre, §2.3, the Reynolds projection. -/
theorem cellularCochainAverage_fixed (hG : (Fintype.card G : K) ≠ 0)
    (c : hg_Edge G r → ι → K) (hc : c ∈ hg_eqCochain1 σ) :
    cellularCochainAverage σ c = c := by
  funext ε
  have hce : ∀ h ε, c (hg_actEdge h ε) = σ h *ᵥ c ε := hc
  simp only [cellularCochainAverage, hce, Matrix.mulVec_mulVec, ← map_mul,
    inv_mul_cancel, map_one, Matrix.one_mulVec, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hG, one_smul]

#print axioms cellularCochainAverage
#print axioms cellularCochainAverage_equivariant
#print axioms cellularCochainAverage_cocycle
#print axioms cellularCochainAverage_fixed
end HodgeLean.Foundations.Program.G34Native
