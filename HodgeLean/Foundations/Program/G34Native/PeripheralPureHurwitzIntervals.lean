module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPureSquareFactorization
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquareFactors
public import HodgeLean.Foundations.Program.G34Native.PeripheralThreePureHurwitz
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzConjugatedSquare
public import HodgeLean.Foundations.Program.G34Native.PeripheralTripleHurwitzInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeSphereTuple
public import HodgeLean.Foundations.Program.G34Native.PeripheralTwoHurwitz

@[expose] public section

/-! # Converting pure Hurwitz words to signed interval words -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A Hurwitz word retaining every generator conjugacy class is an interval word
avoiding the last sphere puncture, with the entire action retained.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, generators for the
pure braid group and the interval boundary twists. -/
theorem peripheral_pure_hurwitz_intervals_aux {n : ℕ} (hn : 2 ≤ n)
    (w : List (PeripheralHurwitzLetter n))
    (hc : ∀ j, IsConj (FreeGroup.of j) (peripheralHurwitzWord w (FreeGroup.of j))) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ s ∈ v, s.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzWord w x = peripheralActionWord v x := by
  by_cases htwo : n = 2
  · subst n
    exact peripheral_two_hurwitz_intervals w ((peripheral_hurwitz_word_pure_iff w).mp hc)
  · by_cases hthree : n = 3
    · subst n
      exact peripheral_three_pure_hurwitz_intervals w ((peripheral_hurwitz_word_pure_iff w).mp hc)
    · by_cases hpair : ∃ p : PeripheralHurwitzLetter n,
          ∀ t ∈ w, t.left = p.left ∧ t.right = p.right
      · obtain ⟨p, hp⟩ := hpair
        exact peripheral_same_pair_hurwitz_intervals p w hp
          ((peripheral_hurwitz_word_pure_iff w).mp hc)
      · by_cases hlocal : ∃ a b c : Fin n,
            b.val = a.val + 1 ∧ c.val = b.val + 1 ∧
            ∀ s ∈ w, (s.left = a ∧ s.right = b) ∨ (s.left = b ∧ s.right = c)
        · obtain ⟨a, b, c, hab, hbc, hw⟩ := hlocal
          exact peripheral_local_three_pure_hurwitz_intervals a b c hab hbc w hw
            ((peripheral_hurwitz_word_pure_iff w).mp hc)
        · obtain ⟨f, hf⟩ := peripheral_hurwitz_pure_square_factorization_aux hn w
            ((peripheral_hurwitz_word_pure_iff w).mp hc)
          obtain ⟨v, hv, he⟩ := peripheral_hurwitz_square_factor_words f
          refine ⟨v, hv, ?_⟩
          intro x
          rw [← peripheral_hurwitz_word_equiv_hom w]
          change peripheralHurwitzWordEquiv w x = _
          rw [hf]
          exact he x

end HodgeLean.Foundations.Program.G34Native
