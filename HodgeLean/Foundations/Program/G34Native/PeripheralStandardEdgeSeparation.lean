module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardEdgeCoordinates
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileInjective
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardMarks

@[expose] public section

/-! # Separation of indexed open standard edges -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The image of an open edge determines its actual edge label. -/
theorem peripheral_standard_edge_label_unique (n : ℕ) (ε δ : hg2_Edge Unit (n + 2))
    (s t : unitInterval) (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1)
    (heq : (peripheralStandardDelta n).edge ε s = (peripheralStandardDelta n).edge δ t) :
    ε = δ := by
  obtain ⟨w, hw, h⟩ := peripheral_standard_edge_coordinates n ε s hs
  obtain ⟨z, hz, h'⟩ := peripheral_standard_edge_coordinates n δ t ht
  have hwz := OnePoint.coe_injective (hw.symm.trans (heq.trans hz))
  subst z
  have hs0 : 0 < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have e1 : 10 < 10 / (1 - (t : ℝ)) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have e2 : 10 < 10 / (t : ℝ) := by rw [lt_div_iff₀ ht0]; linarith
  have e3 : 10 < 10 / (1 - (s : ℝ)) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have e4 : 10 < 10 / (s : ℝ) := by rw [lt_div_iff₀ hs0]; linarith
  rcases ε with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ <;>
    rcases δ with ⟨j, ⟨⟩⟩ | ⟨j, ⟨⟩⟩ | ⟨j, ⟨⟩⟩ <;>
    dsimp only at h h' <;> (try split_ifs at h with hi) <;>
    (try split_ifs at h' with hj) <;> (try simp only [neg_div] at h) <;> (try simp only [neg_div] at h') <;> casesm* _ ∧ _
  all_goals first
    | (exfalso; linarith)
    | (exact (peripheral_standard_waist_ne_mark n _ _
        ((‹hg5_rho w = peripheralStandardWaist n _›).symm.trans
          ‹hg5_rho w = peripheralStandardMark n _›)).elim)
    | (have hij := peripheral_standard_waist_injective n
         ((‹hg5_rho w = peripheralStandardWaist n i›).symm.trans
           ‹hg5_rho w = peripheralStandardWaist n j›)
       subst j; rfl)
    | (guard_hyp hi : ¬ i.val < n + 1
       guard_hyp hj : ¬ j.val < n + 1
       have hij : i = j := Fin.ext (by omega)
       subst j; rfl)
    | (have hpi : hg5_rho w = peripheralStandardMark n ⟨i.val, hi⟩ := by assumption
       have hpj : hg5_rho w = peripheralStandardMark n ⟨j.val, hj⟩ := by assumption
       have hij := peripheral_standard_mark_injective n (hpi.symm.trans hpj)
       have he : i = j := Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) hij)
       subst j; rfl)

#print axioms peripheral_standard_edge_label_unique
end HodgeLean.Foundations.Program.G34Native
