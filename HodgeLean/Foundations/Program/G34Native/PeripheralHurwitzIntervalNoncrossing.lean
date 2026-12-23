module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalFixedBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalSubproduct
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeIntervalGenerator
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzBoundary

@[expose] public section

/-! # Noncrossing adjacent Hurwitz moves and retained interval twists -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An adjacent move wholly inside or wholly outside a finite block fixes its
literal boundary word. -/
theorem peripheral_hurwitz_noncrossing_boundary {n : ℕ} (a b l r : Fin n)
    (hab : b.val = a.val + 1) (hlr : l ≤ r)
    (hpair : ((l ≤ a ∧ a ≤ r) ∧ (l ≤ b ∧ b ≤ r)) ∨
      (¬(l ≤ a ∧ a ≤ r) ∧ ¬(l ≤ b ∧ b ≤ r))) :
    peripheralHurwitzHom a b
      (peripheralIntervalProduct (peripheralFreeSphereTuple n) l.castSucc r.castSucc) =
      peripheralIntervalProduct (peripheralFreeSphereTuple n) l.castSucc r.castSucc := by
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · apply peripheral_interval_boundary_fixed_of_exterior (peripheralFreeSphereTuple n)
      (peripheral_free_sphere_relation n) (peripheralHurwitzHom a b) l.castSucc r.castSucc
      (Fin.castSucc_le_castSucc_iff.mpr hlr)
    intro j hj
    induction j using Fin.lastCases with
    | last =>
        simp only [peripheralFreeSphereTuple, Fin.lastCases_last, map_inv,
          peripheral_hurwitz_boundary a b hab]
    | cast k =>
        simp only [Fin.castSucc_le_castSucc_iff] at hj
        have hka : k ≠ a := by intro h; subst k; exact hj ha
        have hkb : k ≠ b := by intro h; subst k; exact hj hb
        simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc,
          peripheralHurwitzHom, FreeGroup.lift_apply_of, hka, hkb, ite_false]
  · apply peripheral_interval_product_fixed
    intro j hj
    induction j using Fin.lastCases with
    | last =>
        have hle : n ≤ r.val := hj.2
        have hlt := r.isLt
        omega
    | cast k =>
        simp only [Fin.castSucc_le_castSucc_iff] at hj
        have hka : k ≠ a := by intro h; subst k; exact ha hj
        have hkb : k ≠ b := by intro h; subst k; exact hb hj
        simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc,
          peripheralHurwitzHom, FreeGroup.lift_apply_of, hka, hkb, ite_false]

/-- A noncrossing adjacent Hurwitz move commutes with either sign of the retained
finite interval action.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3. -/
theorem peripheral_hurwitz_noncrossing_commute {n : ℕ} (a b l r : Fin n)
    (hab : b.val = a.val + 1) (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hl : s.left = l.castSucc) (hr : s.right = r.castSucc)
    (hpair : ((l ≤ a ∧ a ≤ r) ∧ (l ≤ b ∧ b ≤ r)) ∨
      (¬(l ≤ a ∧ a ≤ r) ∧ ¬(l ≤ b ∧ b ≤ r))) :
    (peripheralHurwitzHom a b).comp s.hom = s.hom.comp (peripheralHurwitzHom a b) := by
  have hlr : l ≤ r := by simpa only [hl, hr, Fin.castSucc_le_castSucc_iff] using s.ordered
  let H := peripheralHurwitzHom a b
  let B := peripheralIntervalProduct (peripheralFreeSphereTuple n) l.castSucc r.castSucc
  let C := if s.negative then B⁻¹ else B
  have hB : H B = B := peripheral_hurwitz_noncrossing_boundary a b l r hab hlr hpair
  have hC : H C = C := by
    dsimp only [C]
    cases s.negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_inv, hB]
  have hS (k : Fin n) : s.hom (FreeGroup.of k) =
      if l ≤ k ∧ k ≤ r then C * FreeGroup.of k * C⁻¹ else FreeGroup.of k :=
    peripheral_free_interval_generator s l r k hl hr
  have hH (k : Fin n) : H (FreeGroup.of k) =
      if k = a then FreeGroup.of b else if k = b then
        FreeGroup.of b * FreeGroup.of a * (FreeGroup.of b)⁻¹ else FreeGroup.of k := by
    simp only [H, peripheralHurwitzHom, FreeGroup.lift_apply_of]
  have hne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  apply FreeGroup.ext_hom
  intro k
  change H (s.hom (FreeGroup.of k)) = s.hom (H (FreeGroup.of k))
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals
    by_cases hka : k = a
    · subst k
      simp only [hS, hH, hC, ha, hb, hne, hne.symm, map_mul, map_inv,
        true_and, and_true, ite_true, ite_false] <;> group
    · by_cases hkb : k = b
      · subst k
        simp only [hS, hH, hC, ha, hb, hne, hne.symm, map_mul, map_inv,
          true_and, and_true, ite_true, ite_false] <;> group
      · by_cases hk : l ≤ k ∧ k ≤ r
        · simp only [hS, hH, hC, hk, hka, hkb, map_mul, map_inv,
            true_and, and_true, ite_true, ite_false]
        · simp only [hS, hH, hC, hk, hka, hkb, map_mul, map_inv,
            true_and, and_true, ite_true, ite_false]

end HodgeLean.Foundations.Program.G34Native
