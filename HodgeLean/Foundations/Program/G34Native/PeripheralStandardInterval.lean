module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileOrder

@[expose] public section

/-! # Selecting an adjacent pair of standard arc profiles -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every profile strictly between the outer arcs belongs to a finite sector. -/
theorem peripheral_standard_find_interval (n : ℕ) (x : ℝ)
    (hx : |x + 11 / 2| < ((n : ℝ) + 1) / 2) :
    ∃ i : Fin (n + 2), ∃ hi : i.val < n + 1,
      peripheralStandardWaist n i ≤ x ∧
        x < peripheralStandardWaist n (finRotate (n + 2) i) := by
  classical
  set J := (Finset.univ : Finset (Fin (n + 2))).filter
    (fun j => peripheralStandardWaist n j ≤ x) with hJ
  have hne : J.Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [peripheralStandardWaist]
    have h := (abs_lt.mp hx).1
    norm_num
    linarith
  set j := J.max' hne with hjdef
  have hjJ : j ∈ J := J.max'_mem hne
  have hj : peripheralStandardWaist n j ≤ x := by simpa [hJ] using hjJ
  have hjn : j.val < n + 1 := by
    by_contra hc
    have hjval : j.val = n + 1 := by omega
    have h := (abs_lt.mp hx).2
    dsimp [peripheralStandardWaist] at hj
    rw [hjval, Nat.cast_add, Nat.cast_one] at hj
    linarith
  refine ⟨j, hjn, hj, ?_⟩
  have hrj : (finRotate (n + 2) j).val = j.val + 1 := by
    rw [hg_finRotate_val]; split_ifs <;> omega
  by_contra hc
  push Not at hc
  have hmem : finRotate (n + 2) j ∈ J := by
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc
  have hmax := J.le_max' _ hmem
  rw [← hjdef, Fin.le_def] at hmax
  rw [hrj] at hmax
  omega

#print axioms peripheral_standard_find_interval
end HodgeLean.Foundations.Program.G34Native
