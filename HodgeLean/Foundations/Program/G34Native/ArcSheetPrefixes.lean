module

public import HodgeLean.Foundations.Program.G34Native.ArcMonodromyStep

@[expose] public section

/-! # Prefix products for sheet labels at arbitrary puncture count -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Adjacent sheet changes determine all sheet labels with the same prefix product
used by the cellular vertex labels. No total-product hypothesis is needed for this formula.
Source: G32 Figure 1; induction on the ordered arcs, as in `hg3_arc_endpoint_aux`. -/
theorem arc_sheet_prefixes {G U : Type*} [Group G] [MulAction G U]
    {r : ℕ} (hr : 0 < r) (g : Fin r → G) (T : Fin r → U)
    (hs : ∀ i, T i = g i • T (finRotate r i)) (i : Fin r) :
    T i = (hg2_Q g i)⁻¹ • T ⟨0, hr⟩ := by
  cases r with
  | zero => omega
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      simp only [hg2_Q_take, Fin.val_zero, List.take_zero, List.prod_nil,
        inv_one, one_smul]
      rfl
    | succ j ih =>
      have hj : finRotate (n + 1) j.castSucc = j.succ := by
        apply Fin.ext
        rw [hg_finRotate_val]
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      have h := hs j.castSucc
      rw [hj, ih] at h
      have hQ : hg2_Q g j.succ = hg2_Q g j.castSucc * g j.castSucc := by
        rw [hg2_Q_take, hg2_Q_take, Fin.val_succ, Fin.val_castSucc,
          List.prod_take_succ _ _ (by simpa using j.isLt)]
        rw [List.getElem_ofFn]
        rfl
      rw [hQ, mul_inv_rev, mul_smul]
      exact (eq_inv_smul_iff).mpr h.symm
#print axioms arc_sheet_prefixes
end HodgeLean.Foundations.Program.G34Native
