module

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingBraid

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredMeridian

set_option quotPrecheck false in
local notation "Q" => {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}

/-- The positive powered chart used by the compact family.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type, v1.5, §8.1 Lemma 8.2 and Appendix A (checked against source). -/
def plumbingMap : C(boundary_punctured 17, Q) := by
  let q : boundary_punctured 17 → Fin 17 → ℂ := fun b j ↦
    ((markedRootPlumbingRadius : ℂ) * b.val j) ^ markedRootPlumbingExponent j
  have hq (b : boundary_punctured 17) : q b ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro j
    change ‖q b j‖ < (1001 / 1000 : ℝ)
    have hb : ‖b.val j‖ ≤ 1 := (b.property j).2.le
    have hpow := pow_le_one₀ (norm_nonneg (b.val j)) hb (n := markedRootPlumbingExponent j)
    simpa only [q, markedRootPlumbingRadius, Complex.ofReal_one, one_mul, norm_pow] using
      hpow.trans_lt (by norm_num : (1 : ℝ) < 1001 / 1000)
  have hn (b : boundary_punctured 17) (j : Fin 17) : q b j ≠ 0 := by
    change ((markedRootPlumbingRadius : ℂ) * b.val j) ^ markedRootPlumbingExponent j ≠ 0
    rw [markedRootPlumbingRadius, Complex.ofReal_one, one_mul]
    exact pow_ne_zero _ (norm_pos_iff.mp (b.property j).1)
  have hc : Continuous q := continuous_pi fun j ↦
    (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).pow _
  exact ⟨fun b ↦ ⟨⟨q b, hq b⟩, hn b⟩, (hc.subtype_mk hq).subtype_mk hn⟩

example (b : boundary_punctured 17) (j : Fin 20) :
    (marked_plumbing_configuration (plumbingMap b)).val j =
      (MarkedFullBaseChart.position b j : OnePoint ℂ) := by
  rfl

#print axioms plumbingMap

end HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredMeridian
