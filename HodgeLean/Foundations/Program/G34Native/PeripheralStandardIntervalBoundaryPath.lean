module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalEndpointProduct
public import HodgeLean.Foundations.Program.G34Native.PeripheralSingletonInterval

@[expose] public section

/-! # The literal endpoint paths of a finite interval boundary -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Finite adjacent differences retain both endpoints on every subinterval. -/
theorem peripheral_interval_chain_difference {G : Type} [Group G] {m : ℕ}
    (δ f : Fin (m + 1) → G)
    (hδ : ∀ j : Fin m, δ j.castSucc = (f j.succ)⁻¹ * f j.castSucc)
    (a b : Fin m) (hab : a ≤ b) :
    peripheralIntervalProduct δ a.castSucc b.castSucc = (f b.succ)⁻¹ * f a.castSucc := by
  suffices ∀ k (b : Fin m), b.val = k → ∀ a : Fin m, a ≤ b →
      peripheralIntervalProduct δ a.castSucc b.castSucc =
        (f b.succ)⁻¹ * f a.castSucc from this b.val b rfl a hab
  intro k
  induction k with
  | zero =>
    intro b hb a hab
    have he : a = b := Fin.ext (by have := a.isLt; change a.val ≤ b.val at hab; omega)
    subst a
    rw [peripheral_interval_product_singleton, hδ]
  | succ k ih =>
    intro b hb a hab
    by_cases he : a = b
    · subst a
      rw [peripheral_interval_product_singleton, hδ]
    · let c : Fin m := ⟨k, by omega⟩
      have hac : a ≤ c := by
        have hv : a.val ≠ b.val := fun h => he (Fin.ext h)
        change a.val ≤ b.val at hab
        change a.val ≤ k
        omega
      rw [peripheral_interval_product_succ δ a.castSucc c.castSucc b.castSucc hac
        (by change b.val = c.val + 1; exact hb)]
      rw [hδ, ih c rfl a hac]
      have hc : c.succ = b.castSucc := Fin.ext (by change k + 1 = b.val; omega)
      rw [hc]
      group

/-- The standard reversed interval word is the loop along its two endpoint arcs.
Source: Hatcher, Algebraic Topology, §1.2, adjacent cuts and concatenation. -/
theorem peripheral_standard_interval_boundary_path (n : ℕ)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    peripheralIntervalProduct (peripheralStandardTuple n) a.castSucc b.castSucc =
      FundamentalGroup.fromPath
        ⟦(peripheralStandardPath n a.castSucc).trans
          (peripheralStandardPath n b.succ).symm⟧ := by
  let R := peripheralStandardPath n 0
  let f := fun j => FundamentalGroup.fromPath
    ⟦(peripheralStandardPath n j).trans R.symm⟧
  have hd (j : Fin (n + 1)) : peripheralStandardTuple n j.castSucc =
      (f j.succ)⁻¹ * f j.castSucc := by
    have hr : finRotate (n + 2) j.castSucc = j.succ := by
      apply Fin.ext
      rw [coe_finRotate_of_ne_last (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      rfl
    unfold peripheralStandardTuple
    rw [hr]
    exact peripheral_arc_difference _ _ R
  rw [peripheral_interval_chain_difference (peripheralStandardTuple n) f hd a b hab]
  exact (peripheral_arc_difference _ _ R).symm

#print axioms peripheral_interval_chain_difference
#print axioms peripheral_standard_interval_boundary_path
end HodgeLean.Foundations.Program.G34Native
