module

public import HodgeLean.Foundations.Program.G34Native.CellularCochainAveraging

@[expose] public section

/-! # Evaluation of the cochain average on the original integral chains -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type} [Group G] [Fintype G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : ℕ} (σ : G →* Matrix ι ι K)

/-- The actual chain evaluation commutes with averaging, with the same group order
and inverse-action convention on both sides.
Source: Brown, Cohomology of Groups, Ch. III, §5. -/
theorem cellularCochainAverage_pair (c : hg_Edge G r → ι → K)
    (z : hg2_Edge G r →₀ ℤ) :
    hg6_pairVec (cellularCochainAverage σ c) z =
      (Fintype.card G : K)⁻¹ •
        ∑ h : G, σ h⁻¹ *ᵥ hg6_pairVec c (hg2_chainAct1 ℤ h z) := by
  have hpair (h : G) : hg6_pairVec c (hg2_chainAct1 ℤ h z) =
      z.sum (fun ε n => (n : K) • c (hg_actEdge h ε)) := by
    simp only [hg6_pairVec, hg2_chainAct1, Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    apply Finset.sum_congr rfl
    intro ε _
    congr 2
  simp_rw [hpair]
  simp only [hg6_pairVec, cellularCochainAverage, Finsupp.sum,
    Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ε _
  apply Finset.sum_congr rfl
  intro x _
  exact smul_comm _ _ _

#print axioms cellularCochainAverage_pair
end HodgeLean.Foundations.Program.G34Native
