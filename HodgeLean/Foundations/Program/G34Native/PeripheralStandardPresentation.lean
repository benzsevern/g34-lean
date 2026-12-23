module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardUniversal
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardFiniteLassos
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInfinityLasso

@[expose] public section

/-! # The peripheral interpretation of the explicit real-line cuts -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Identify the literal adjacent-cut tuple of the standard model with its positive
peripheral presentation, retaining every index and the actual upper base point.
Source: Hatcher, Algebraic Topology, §1.2, the punctured-plane cut presentation;
`RiemannRochTop_cut_loops_universal_property` and
`RiemannRochTop_cut_inverse_positive_circle`. -/
theorem peripheral_standard_presentation_aux (n : ℕ) :
    (∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      ∃! φ : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n) →* H,
        ∀ j, φ (peripheralStandardTuple n j.castSucc) = v j) ∧
    (∀ j, ∃ L : PeripheralLasso (Set.range (peripheralStandardBranch n))
        (peripheralStandardBase n) (peripheralStandardBranch n j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = peripheralStandardTuple n j) := by
  refine ⟨peripheral_standard_finite_universal n, ?_⟩
  intro j
  exact Fin.lastCases (peripheral_standard_infinity_lasso n)
    (fun i => peripheral_standard_finite_lasso n i) j

#print axioms peripheral_standard_presentation_aux
end HodgeLean.Foundations.Program.G34Native
