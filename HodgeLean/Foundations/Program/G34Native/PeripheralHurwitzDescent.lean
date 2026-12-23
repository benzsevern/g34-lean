module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConnectorMinimum
public import HodgeLean.Foundations.Program.G34Native.PeripheralReverseAdjacentChain
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzConjugatorDescent
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzMinimum

@[expose] public section

/-! # The length descent in Artin's automorphism argument -/

set_option maxHeartbeats 400000
noncomputable section
open scoped BigOperators
namespace HodgeLean.Foundations.Program.G34Native

/-- A nonidentity boundary-preserving substitution of positive conjugates has an
adjacent signed Hurwitz move that strictly lowers total reduced image length.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115,
proof of Theorem 16, the two cases where cancellation reaches a middle letter. -/
theorem peripheral_hurwitz_length_descent_aux {n : ℕ} (hn : 2 ≤ n)
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (σ : Equiv.Perm (Fin n))
    (hc : ∀ j, IsConj (FreeGroup.of (σ j)) (β (FreeGroup.of j)))
    (hfix : β (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod)
    (hne : β ≠ MulEquiv.refl _) :
    ∃ s : PeripheralHurwitzLetter n,
      peripheralHurwitzLength (s.equiv.trans β).toMonoidHom <
        peripheralHurwitzLength β.toMonoidHom := by
  have hlarge := peripheral_hurwitz_above_minimum β σ hc hfix hne
  obtain ⟨c, hconj, hlast, hnorm⟩ :=
    peripheral_hurwitz_length_normal_form β σ hc
  apply peripheral_hurwitz_conjugator_descent β σ c hconj hlast
  classical
  by_contra hnot
  have hnone (s : PeripheralHurwitzLetter n) : ¬ (if s.negative then
      FreeGroup.norm ((β (FreeGroup.of s.left))⁻¹ * c s.right) < FreeGroup.norm (c s.right)
    else FreeGroup.norm (β (FreeGroup.of s.right) * c s.left) < FreeGroup.norm (c s.left)) :=
    fun h => hnot ⟨s, h⟩
  have hpair (i j : Fin n) (hij : j.val = i.val + 1) :
      FreeGroup.IsReduced (peripheralMiddleBridge (c j, σ j) (c i, σ i)) := by
    have hp := hnone ⟨i, j, hij, false⟩
    have hm := hnone ⟨i, j, hij, true⟩
    change ¬ FreeGroup.norm (β (FreeGroup.of j) * c i) < FreeGroup.norm (c i) at hp
    change ¬ FreeGroup.norm ((β (FreeGroup.of i))⁻¹ * c j) < FreeGroup.norm (c j) at hm
    apply peripheral_connector_middle_reduced (σ j) (σ i) (c j) (c i) (hlast j) (hlast i)
    · rw [hconj j]
      exact le_of_not_gt hp
    · rw [hconj i]
      exact le_of_not_gt hm
  let l := (List.finRange n).reverse.map (fun j => (c j, σ j))
  have hlastl : ∀ p ∈ l, ∀ b, p.1.toWord.getLast? ≠ some (p.2, b) := by
    intro p hp b
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact hlast j b
  have hbridgel : l.IsChain (fun p q => FreeGroup.IsReduced (peripheralMiddleBridge p q)) := by
    change ((List.finRange n).reverse.map (fun j => (c j, σ j))).IsChain _
    rw [List.isChain_map]
    exact peripheral_reverse_finRange_chain _ hpair
  have hprod : (l.map (fun p => p.1 * FreeGroup.of p.2 * p.1⁻¹)).prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod := by
    simpa only [l, List.map_map, Function.comp_def, hconj, List.ofFn_eq_map,
      List.map_reverse, map_list_prod, List.map_map] using hfix
  have hlen : FreeGroup.norm (l.map (fun p => p.1 * FreeGroup.of p.2 * p.1⁻¹)).prod = l.length := by
    rw [hprod]
    simp only [List.ofFn_eq_map]
    rw [← List.map_reverse, FreeGroup.norm, peripheral_positive_free_product_word]
    simp [l]
  have hall := peripheral_connector_chain_minimum l hlastl hbridgel hlen
  have hc1 (j : Fin n) : c j = 1 := by
    exact hall (c j, σ j) (List.mem_map.mpr ⟨j, by simp, rfl⟩)
  simp only [hc1, FreeGroup.norm_one, Finset.sum_const_zero, mul_zero, zero_add] at hnorm
  omega

end HodgeLean.Foundations.Program.G34Native
