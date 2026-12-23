module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalStemSteps
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardUniversal
public import HodgeLean.Foundations.Program.G34Native.PeripheralInverseBoundaryRealization

@[expose] public section

/-! # Assembly of the standard interval action from the crossing calculation -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained circles and crossing calculation give the entire interval action.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §§9.1–9.2. -/
theorem peripheral_standard_interval_stem_assembly {n : ℕ} (hn : 1 ≤ n)
    (s : PeripheralIntervalAction (peripheralStandardTuple n))
    (hs : s.negative = false) (hr : s.right < Fin.last (n + 1)) :
    ∃ (E : PeripheralBasedHomeomorph (peripheralStandardBranch n) (peripheralStandardBase n))
      (g : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n)),
      ∀ x, s.hom x = g * E.induced x * g⁻¹ := by
  let a : Fin (n + 1) := ⟨s.left.val, by have := s.ordered; have := hr; simp only [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_last] at *; omega⟩
  let b : Fin (n + 1) := ⟨s.right.val, hr⟩
  have ha : a.castSucc = s.left := Fin.ext rfl
  have hb : b.castSucc = s.right := Fin.ext rfl
  have hab : a ≤ b := s.ordered
  obtain ⟨C⟩ := peripheral_standard_interval_circles_aux hn a b hab
  obtain ⟨g, hg⟩ := peripheral_standard_interval_crossing_aux hn s hr a b ha hb C
  simp only [peripheralStandardSignedIntervalTwist, hs, Bool.false_eq_true, ite_false,
    inv_inv] at hg
  let E := peripheralStandardIntervalTwist n a b
  refine ⟨E.symm, (s.hom g)⁻¹, ?_⟩
  apply peripheral_inverse_boundary_realization (peripheralStandardTuple n)
    (peripheral_standard_tuple_product n)
    (peripheral_standard_universal_of_free_finite n (peripheral_standard_finite_universal n))
    s hs E g
  exact hg

end HodgeLean.Foundations.Program.G34Native
