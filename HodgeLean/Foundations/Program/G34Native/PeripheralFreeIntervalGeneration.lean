module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzGeneration
public import HodgeLean.Foundations.Program.G34Native.PeripheralPureHurwitzIntervals

@[expose] public section

/-! # Interval generation in the canonical free sphere presentation -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Product-fixing pure Artin automorphisms are words in signed interval twists.
The reversed product and the free-generator indices are retained literally.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), 101–126,
Theorems 15–16; Farb–Margalit, A Primer on Mapping Class Groups, §9.3. -/
theorem peripheral_free_interval_generation_aux {n : ℕ} (hn : 2 ≤ n)
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n))
    (hc : ∀ j, IsConj (FreeGroup.of j) (β (FreeGroup.of j)))
    (hfix : β (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod) :
    ∃ w : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ s ∈ w, s.right < Fin.last n) ∧ ∀ x, β x = peripheralActionWord w x := by
  obtain ⟨w, hw⟩ := peripheral_hurwitz_generation hn β (Equiv.refl _) hc hfix
  have hcw : ∀ j, IsConj (FreeGroup.of j) (peripheralHurwitzWord w (FreeGroup.of j)) := by
    intro j
    rw [← hw]
    exact hc j
  obtain ⟨v, hv, hword⟩ := peripheral_pure_hurwitz_intervals_aux hn w hcw
  exact ⟨v, hv, fun x => (hw x).trans (hword x)⟩

end HodgeLean.Foundations.Program.G34Native
