module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquareQuotient

@[expose] public section

/-! # Finite signed square factors in the actual normal subgroup -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual pair represented by one retained conjugated square. -/
def peripheralHurwitzPairSquareFactor {n : ℕ}
    (p : List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n) :
    MulAut (FreeGroup (Fin n)) × Equiv.Perm ℕ :=
  peripheralHurwitzPairWord p.1 * peripheralHurwitzPair p.2 * peripheralHurwitzPair p.2 *
    (peripheralHurwitzPairWord p.1)⁻¹

/-- Changing the square's sign retains the inverse factor with the same conjugator. -/
theorem peripheral_hurwitz_pair_square_factor_inverse {n : ℕ}
    (u : List (PeripheralHurwitzLetter n)) (e : PeripheralHurwitzLetter n) :
    peripheralHurwitzPairSquareFactor (u, e.reverse) =
      (peripheralHurwitzPairSquareFactor (u, e))⁻¹ := by
  simp only [peripheralHurwitzPairSquareFactor, peripheral_hurwitz_pair_reverse]
  group

/-- Reverse order and square signs to retain the inverse of the whole factor list. -/
theorem peripheral_hurwitz_pair_square_list_inverse {n : ℕ}
    (f : List (List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n)) :
    ((f.reverse.map (fun p => (p.1, p.2.reverse))).map peripheralHurwitzPairSquareFactor).prod =
      ((f.map peripheralHurwitzPairSquareFactor).prod)⁻¹ := by
  induction f with
  | nil => rfl
  | cons p f ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      rw [ih, peripheral_hurwitz_pair_square_factor_inverse, mul_inv_rev]

/-- Every element of the actual square normal subgroup retains a finite list of
signed square factors, whose conjugators are actual signed Hurwitz words. -/
theorem peripheral_hurwitz_normal_square_words {n : ℕ}
    (b : peripheralHurwitzPairGroup n) (hb : b ∈ peripheralHurwitzSquares n) :
    ∃ f : List (List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n),
      (f.map peripheralHurwitzPairSquareFactor).prod = b.val := by
  change b ∈ Subgroup.closure (Group.conjugatesOfSet
    (Set.range (fun e : PeripheralHurwitzLetter n =>
      peripheralHurwitzPairLetter e * peripheralHurwitzPairLetter e))) at hb
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
      obtain ⟨a, ⟨e, rfl⟩, ha⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨c, rfl⟩ := isConj_iff.mp ha
      obtain ⟨u, hu⟩ := peripheral_hurwitz_pair_group_word c
      refine ⟨[(u, e)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change peripheralHurwitzPairWord u * peripheralHurwitzPair e * peripheralHurwitzPair e *
        (peripheralHurwitzPairWord u)⁻¹ = c.val * (peripheralHurwitzPair e *
          peripheralHurwitzPair e) * c.val⁻¹
      rw [hu]
      group
  | one => exact ⟨[], rfl⟩
  | mul x y hx hy ihx ihy =>
      obtain ⟨u, hu⟩ := ihx
      obtain ⟨v, hv⟩ := ihy
      exact ⟨u ++ v, by rw [List.map_append, List.prod_append, hu, hv]; rfl⟩
  | inv x hx ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨u.reverse.map (fun p => (p.1, p.2.reverse)),
        by rw [peripheral_hurwitz_pair_square_list_inverse, hu]; rfl⟩

end HodgeLean.Foundations.Program.G34Native
