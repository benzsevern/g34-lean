module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalEndpointProduct
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalSubproduct
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeIntervalGenerator
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquare

@[expose] public section

/-! # Conjugating an interval twist across its right endpoint -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Crossing the right endpoint expresses the conjugated twist as four retained
interval factors, including the inner block and the extended block.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, pure braid generators. -/
theorem peripheral_hurwitz_interval_right_conjugation {n : ℕ} (a d b c : Fin n)
    (had : a ≤ d) (hdb : b.val = d.val + 1) (hbc : c.val = b.val + 1)
    (s p q r t : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hs : s.left = a.castSucc ∧ s.right = b.castSucc ∧ s.negative = false)
    (hp : p.left = a.castSucc ∧ p.right = b.castSucc ∧ p.negative = true)
    (hq : q.left = a.castSucc ∧ q.right = d.castSucc ∧ q.negative = false)
    (hr : r.left = a.castSucc ∧ r.right = c.castSucc ∧ r.negative = false)
    (ht : t.left = b.castSucc ∧ t.right = c.castSucc ∧ t.negative = true) :
    (peripheralHurwitzHom b c).comp (s.hom.comp (peripheralHurwitzInvHom b c)) =
      p.hom.comp (q.hom.comp (r.hom.comp t.hom)) := by
  let F : Fin n → FreeGroup (Fin n) := FreeGroup.of
  let U := peripheralIntervalProduct (peripheralFreeSphereTuple n) a.castSucc d.castSucc
  have hdb' : d < b := by change d.val < b.val; omega
  have hbc' : b < c := by change b.val < c.val; omega
  have hab : a ≤ b := le_trans had hdb'.le
  have hW : peripheralIntervalProduct (peripheralFreeSphereTuple n) a.castSucc b.castSucc = F b * U := by
    rw [peripheral_interval_product_succ _ a.castSucc d.castSucc b.castSucc
      (Fin.castSucc_le_castSucc_iff.mpr had) hdb]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] <;> rfl
  have hV : peripheralIntervalProduct (peripheralFreeSphereTuple n) a.castSucc c.castSucc =
      F c * (F b * U) := by
    rw [peripheral_interval_product_succ _ a.castSucc b.castSucc c.castSucc
      (Fin.castSucc_le_castSucc_iff.mpr hab) hbc, hW]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] <;> rfl
  have hL : peripheralIntervalProduct (peripheralFreeSphereTuple n) b.castSucc c.castSucc = F c * F b := by
    rw [peripheral_adjacent_interval_product _ b.castSucc c.castSucc hbc]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] <;> rfl
  have hmemW (k : Fin n) : (a ≤ k ∧ k ≤ b) ↔ (a ≤ k ∧ k ≤ d) ∨ k = b :=
    peripheral_interval_membership_succ a d b k had hdb
  have hmemV (k : Fin n) : (a ≤ k ∧ k ≤ c) ↔ (a ≤ k ∧ k ≤ d) ∨ k = b ∨ k = c := by
    rw [peripheral_interval_membership_succ a b c k hab hbc, hmemW, or_assoc]
  have hmemL (k : Fin n) : (b ≤ k ∧ k ≤ c) ↔ k = b ∨ k = c := by
    simp only [Fin.le_def, Fin.ext_iff]
    omega
  have hS (k : Fin n) : s.hom (F k) =
      if (a ≤ k ∧ k ≤ d) ∨ k = b then (F b * U) * F k * (F b * U)⁻¹ else F k := by
    simpa only [hs.2.2, Bool.false_eq_true, ite_false, hW, hmemW] using
      peripheral_free_interval_generator s a b k hs.1 hs.2.1
  have hP (k : Fin n) : p.hom (F k) =
      if (a ≤ k ∧ k ≤ d) ∨ k = b then (F b * U)⁻¹ * F k * (F b * U) else F k := by
    simpa only [hp.2.2, ite_true, hW, hmemW, inv_inv] using
      peripheral_free_interval_generator p a b k hp.1 hp.2.1
  have hQ (k : Fin n) : q.hom (F k) =
      if a ≤ k ∧ k ≤ d then U * F k * U⁻¹ else F k := by
    simpa only [hq.2.2, Bool.false_eq_true, ite_false] using
      peripheral_free_interval_generator q a d k hq.1 hq.2.1
  have hR (k : Fin n) : r.hom (F k) =
      if (a ≤ k ∧ k ≤ d) ∨ k = b ∨ k = c then
        (F c * (F b * U)) * F k * (F c * (F b * U))⁻¹ else F k := by
    simpa only [hr.2.2, Bool.false_eq_true, ite_false, hV, hmemV] using
      peripheral_free_interval_generator r a c k hr.1 hr.2.1
  have hT (k : Fin n) : t.hom (F k) =
      if k = b ∨ k = c then (F c * F b)⁻¹ * F k * (F c * F b) else F k := by
    simpa only [ht.2.2, ite_true, hL, hmemL, inv_inv] using
      peripheral_free_interval_generator t b c k ht.1 ht.2.1
  let H := peripheralHurwitzHom b c
  let K := peripheralHurwitzInvHom b c
  have hH (k : Fin n) : H (F k) =
      if k = b then F c else if k = c then F c * F b * (F c)⁻¹ else F k := by
    simp only [H, F, peripheralHurwitzHom, FreeGroup.lift_apply_of]
  have hK (k : Fin n) : K (F k) =
      if k = b then (F b)⁻¹ * F c * F b else if k = c then F b else F k := by
    simp only [K, F, peripheralHurwitzInvHom, FreeGroup.lift_apply_of]
  have hHU : H U = U := by
    apply peripheral_interval_product_fixed
    intro j hj
    induction j using Fin.lastCases with
    | last =>
        have hle : n ≤ d.val := hj.2
        have hlt := d.isLt
        omega
    | cast k =>
        simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc]
        change H (F k) = F k
        have hle : k.val ≤ d.val := hj.2
        have hkb : k ≠ b := by intro h; have := congrArg Fin.val h; omega
        have hkc : k ≠ c := by intro h; have := congrArg Fin.val h; omega
        rw [hH, if_neg hkb, if_neg hkc]
  have hPU : p.hom U = (F b * U)⁻¹ * U * (F b * U) := by
    have h := p.subproduct a.castSucc d.castSucc
      (by simpa only [hp.1] using (le_rfl : a.castSucc ≤ a.castSucc))
      (by simpa only [hp.2.1] using Fin.castSucc_le_castSucc_iff.mpr hdb'.le)
    simpa only [hp.1, hp.2.1, hp.2.2, hW, ite_true, inv_inv] using h
  have hQU : q.hom U = U := by
    simpa only [hq.1, hq.2.1] using q.boundary
  have hAb : ¬ (a ≤ b ∧ b ≤ d) := by
    intro h
    exact not_le.mpr hdb' h.2
  have hAc : ¬ (a ≤ c ∧ c ≤ d) := by
    intro h
    exact not_le.mpr (lt_trans hdb' hbc') h.2
  have hne : b ≠ c := hbc'.ne
  apply FreeGroup.ext_hom
  intro k
  change H (s.hom (K (F k))) = p.hom (q.hom (r.hom (t.hom (F k))))
  by_cases hkb : k = b
  · subst k
    simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAb, hAc,
      hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false, true_and, and_true, and_self,
      ite_true, ite_false, Bool.false_eq_true] <;> group
  · by_cases hkc : k = c
    · subst k
      simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAb, hAc,
        hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false, true_and, and_true, and_self,
        ite_true, ite_false, Bool.false_eq_true] <;> group
    · by_cases hk : a ≤ k ∧ k ≤ d
      · simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAb, hAc, hk,
          hkb, hkc, hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false, true_and, and_true, and_self,
          ite_true, ite_false, Bool.false_eq_true] <;> group
      · simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAb, hAc, hk,
          hkb, hkc, hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false, true_and, and_true, and_self,
          ite_true, ite_false, Bool.false_eq_true]

/-- Right-endpoint conjugation gives a finite signed interval word, with all
four factors strictly below the final sphere puncture. -/
theorem peripheral_hurwitz_interval_right_word {n : ℕ} (a d b c : Fin n)
    (had : a ≤ d) (hdb : b.val = d.val + 1) (hbc : c.val = b.val + 1)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hs : s.left = a.castSucc ∧ s.right = b.castSucc ∧ s.negative = false) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ u ∈ v, u.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzHom b c (s.hom (peripheralHurwitzInvHom b c x)) =
        peripheralActionWord v x := by
  have hab : a ≤ b := by
    change a.val ≤ b.val
    have had' : a.val ≤ d.val := had
    omega
  have hac : a ≤ c := by
    change a.val ≤ c.val
    have hab' : a.val ≤ b.val := hab
    omega
  have hlebc : b ≤ c := by change b.val ≤ c.val; omega
  obtain ⟨p, hpl, hpr, hpn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc b.castSucc (Fin.castSucc_le_castSucc_iff.mpr hab) true
  obtain ⟨q, hql, hqr, hqn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc d.castSucc (Fin.castSucc_le_castSucc_iff.mpr had) false
  obtain ⟨r, hrl, hrr, hrn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc c.castSucc (Fin.castSucc_le_castSucc_iff.mpr hac) false
  obtain ⟨t, htl, htr, htn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    b.castSucc c.castSucc (Fin.castSucc_le_castSucc_iff.mpr hlebc) true
  have heq := peripheral_hurwitz_interval_right_conjugation a d b c had hdb hbc s p q r t
    hs ⟨hpl, hpr, hpn⟩ ⟨hql, hqr, hqn⟩ ⟨hrl, hrr, hrn⟩ ⟨htl, htr, htn⟩
  refine ⟨[p, q, r, t], ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hpr]; exact Fin.castSucc_lt_last _
    · rw [hqr]; exact Fin.castSucc_lt_last _
    · rw [hrr]; exact Fin.castSucc_lt_last _
    · rw [htr]; exact Fin.castSucc_lt_last _
  · intro x
    exact DFunLike.congr_fun heq x

end HodgeLean.Foundations.Program.G34Native
