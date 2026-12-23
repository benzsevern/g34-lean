module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalEndpointProduct
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalSubproduct
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeIntervalGenerator
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquare

@[expose] public section

/-! # Conjugating an interval twist across its left endpoint -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Crossing the left endpoint retains four interval factors in their actual
composition order.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, pure braid generators. -/
theorem peripheral_hurwitz_interval_left_conjugation {n : ℕ} (a b d c : Fin n)
    (hdc : d ≤ c) (hab : b.val = a.val + 1) (hbd : d.val = b.val + 1)
    (s p q r t : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hs : s.left = b.castSucc ∧ s.right = c.castSucc ∧ s.negative = false)
    (hp : p.left = b.castSucc ∧ p.right = c.castSucc ∧ p.negative = true)
    (hq : q.left = d.castSucc ∧ q.right = c.castSucc ∧ q.negative = false)
    (hr : r.left = a.castSucc ∧ r.right = c.castSucc ∧ r.negative = false)
    (ht : t.left = a.castSucc ∧ t.right = b.castSucc ∧ t.negative = true) :
    (peripheralHurwitzHom a b).comp (s.hom.comp (peripheralHurwitzInvHom a b)) =
      p.hom.comp (q.hom.comp (r.hom.comp t.hom)) := by
  let F : Fin n → FreeGroup (Fin n) := FreeGroup.of
  let U := peripheralIntervalProduct (peripheralFreeSphereTuple n) d.castSucc c.castSucc
  have hab' : a < b := by change a.val < b.val; omega
  have hbd' : b < d := by change b.val < d.val; omega
  have hbc : b ≤ c := le_trans hbd'.le hdc
  have hW : peripheralIntervalProduct (peripheralFreeSphereTuple n) b.castSucc c.castSucc = U * F b := by
    rw [peripheral_interval_product_pred _ b.castSucc d.castSucc c.castSucc
      (Fin.castSucc_le_castSucc_iff.mpr hdc) hbd]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] <;> rfl
  have hV : peripheralIntervalProduct (peripheralFreeSphereTuple n) a.castSucc c.castSucc =
      (U * F b) * F a := by
    rw [peripheral_interval_product_pred _ a.castSucc b.castSucc c.castSucc
      (Fin.castSucc_le_castSucc_iff.mpr hbc) hab, hW]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] <;> rfl
  have hL : peripheralIntervalProduct (peripheralFreeSphereTuple n) a.castSucc b.castSucc = F b * F a := by
    rw [peripheral_adjacent_interval_product _ a.castSucc b.castSucc hab]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] <;> rfl
  have hmemW (k : Fin n) : (b ≤ k ∧ k ≤ c) ↔ (d ≤ k ∧ k ≤ c) ∨ k = b := by
    simp only [Fin.le_def, Fin.ext_iff]
    omega
  have hmemV (k : Fin n) : (a ≤ k ∧ k ≤ c) ↔ (d ≤ k ∧ k ≤ c) ∨ k = b ∨ k = a := by
    simp only [Fin.le_def, Fin.ext_iff]
    omega
  have hmemL (k : Fin n) : (a ≤ k ∧ k ≤ b) ↔ k = b ∨ k = a := by
    simp only [Fin.le_def, Fin.ext_iff]
    omega
  have hS (k : Fin n) : s.hom (F k) =
      if (d ≤ k ∧ k ≤ c) ∨ k = b then (U * F b) * F k * (U * F b)⁻¹ else F k := by
    simpa only [hs.2.2, Bool.false_eq_true, ite_false, hW, hmemW] using
      peripheral_free_interval_generator s b c k hs.1 hs.2.1
  have hP (k : Fin n) : p.hom (F k) =
      if (d ≤ k ∧ k ≤ c) ∨ k = b then (U * F b)⁻¹ * F k * (U * F b) else F k := by
    simpa only [hp.2.2, ite_true, hW, hmemW, inv_inv] using
      peripheral_free_interval_generator p b c k hp.1 hp.2.1
  have hQ (k : Fin n) : q.hom (F k) =
      if d ≤ k ∧ k ≤ c then U * F k * U⁻¹ else F k := by
    simpa only [hq.2.2, Bool.false_eq_true, ite_false] using
      peripheral_free_interval_generator q d c k hq.1 hq.2.1
  have hR (k : Fin n) : r.hom (F k) =
      if (d ≤ k ∧ k ≤ c) ∨ k = b ∨ k = a then
        ((U * F b) * F a) * F k * ((U * F b) * F a)⁻¹ else F k := by
    simpa only [hr.2.2, Bool.false_eq_true, ite_false, hV, hmemV] using
      peripheral_free_interval_generator r a c k hr.1 hr.2.1
  have hT (k : Fin n) : t.hom (F k) =
      if k = b ∨ k = a then (F b * F a)⁻¹ * F k * (F b * F a) else F k := by
    simpa only [ht.2.2, ite_true, hL, hmemL, inv_inv] using
      peripheral_free_interval_generator t a b k ht.1 ht.2.1
  let H := peripheralHurwitzHom a b
  let K := peripheralHurwitzInvHom a b
  have hH (k : Fin n) : H (F k) =
      if k = a then F b else if k = b then F b * F a * (F b)⁻¹ else F k := by
    simp only [H, F, peripheralHurwitzHom, FreeGroup.lift_apply_of]
  have hK (k : Fin n) : K (F k) =
      if k = a then (F a)⁻¹ * F b * F a else if k = b then F a else F k := by
    simp only [K, F, peripheralHurwitzInvHom, FreeGroup.lift_apply_of]
  have hHU : H U = U := by
    apply peripheral_interval_product_fixed
    intro j hj
    induction j using Fin.lastCases with
    | last =>
        have hle : n ≤ c.val := hj.2
        have hlt := c.isLt
        omega
    | cast k =>
        simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc]
        change H (F k) = F k
        have hge : d.val ≤ k.val := hj.1
        have hka : k ≠ a := by intro h; have := congrArg Fin.val h; omega
        have hkb : k ≠ b := by intro h; have := congrArg Fin.val h; omega
        rw [hH, if_neg hka, if_neg hkb]
  have hPU : p.hom U = (U * F b)⁻¹ * U * (U * F b) := by
    have h := p.subproduct d.castSucc c.castSucc
      (by simpa only [hp.1] using Fin.castSucc_le_castSucc_iff.mpr hbd'.le)
      (by simpa only [hp.2.1] using (le_rfl : c.castSucc ≤ c.castSucc))
    simpa only [hp.1, hp.2.1, hp.2.2, hW, ite_true, inv_inv] using h
  have hQU : q.hom U = U := by
    simpa only [hq.1, hq.2.1] using q.boundary
  have hAa : ¬ (d ≤ a ∧ a ≤ c) := by
    intro h
    exact not_le.mpr (lt_trans hab' hbd') h.1
  have hAb : ¬ (d ≤ b ∧ b ≤ c) := by
    intro h
    exact not_le.mpr hbd' h.1
  have hne : a ≠ b := hab'.ne
  apply FreeGroup.ext_hom
  intro k
  change H (s.hom (K (F k))) = p.hom (q.hom (r.hom (t.hom (F k))))
  by_cases hka : k = a
  · subst k
    simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAa, hAb,
      hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false,
      true_and, and_true, and_self, ite_true, ite_false, Bool.false_eq_true] <;> group
  · by_cases hkb : k = b
    · subst k
      simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAa, hAb,
        hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false,
        true_and, and_true, and_self, ite_true, ite_false, Bool.false_eq_true] <;> group
    · by_cases hk : d ≤ k ∧ k ≤ c
      · simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAa, hAb, hk,
          hka, hkb, hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false,
          true_and, and_true, and_self, ite_true, ite_false, Bool.false_eq_true] <;> group
      · simp only [hK, hH, hS, hP, hQ, hR, hT, hHU, hPU, hQU, hAa, hAb, hk,
          hka, hkb, hne, hne.symm, map_mul, map_inv, true_or, false_or, or_true, or_false,
          true_and, and_true, and_self, ite_true, ite_false, Bool.false_eq_true]

/-- Left-endpoint conjugation retains a finite signed interval word below the
final sphere puncture. -/
theorem peripheral_hurwitz_interval_left_word {n : ℕ} (a b d c : Fin n)
    (hdc : d ≤ c) (hab : b.val = a.val + 1) (hbd : d.val = b.val + 1)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hs : s.left = b.castSucc ∧ s.right = c.castSucc ∧ s.negative = false) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ u ∈ v, u.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzHom a b (s.hom (peripheralHurwitzInvHom a b x)) =
        peripheralActionWord v x := by
  have hbc : b ≤ c := by
    change b.val ≤ c.val
    have hdc' : d.val ≤ c.val := hdc
    omega
  have hac : a ≤ c := by
    change a.val ≤ c.val
    have hbc' : b.val ≤ c.val := hbc
    omega
  have hleab : a ≤ b := by change a.val ≤ b.val; omega
  obtain ⟨p, hpl, hpr, hpn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    b.castSucc c.castSucc (Fin.castSucc_le_castSucc_iff.mpr hbc) true
  obtain ⟨q, hql, hqr, hqn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    d.castSucc c.castSucc (Fin.castSucc_le_castSucc_iff.mpr hdc) false
  obtain ⟨r, hrl, hrr, hrn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc c.castSucc (Fin.castSucc_le_castSucc_iff.mpr hac) false
  obtain ⟨t, htl, htr, htn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc b.castSucc (Fin.castSucc_le_castSucc_iff.mpr hleab) true
  have heq := peripheral_hurwitz_interval_left_conjugation a b d c hdc hab hbd s p q r t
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
