module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardFinitePositiveIntervalRealization
public import HodgeLean.Foundations.Program.G34Native.PeripheralFiniteIntervalReduction
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardUniversal
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBaseCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

@[expose] public section

/-! # Positive interval twists on the literal standard frame -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A positive interval twist in the explicit standard frame retains its based
sphere representative and one common conjugator.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §§9.1–9.3. -/
theorem peripheral_standard_positive_interval_realization_aux {n : ℕ} (hn : 1 ≤ n)
    (s : PeripheralIntervalAction (peripheralStandardTuple n))
    (hs : s.negative = false) :
    ∃ (E : PeripheralBasedHomeomorph (peripheralStandardBranch n) (peripheralStandardBase n))
      (g : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n)),
      ∀ x, s.hom x = g * E.induced x * g⁻¹ := by
  exact peripheral_positive_interval_realization_of_finite
    (peripheralStandardBranch n) (peripheralStandardBase n) (peripheralStandardTuple n)
    (peripheral_standard_tuple_product n)
    (peripheral_standard_universal_of_free_finite n (peripheral_standard_finite_universal n))
    (fun t ht hr => peripheral_standard_finite_positive_interval_realization_aux hn t ht hr) s hs

end HodgeLean.Foundations.Program.G34Native
