module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationLast

@[expose] public section

/-! # Eliminating the infinity entry of the standard peripheral tuple -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Freeness of the finite entries suffices for the literal standard tuple's universal
property; the already checked reversed product determines the infinity entry. -/
theorem peripheral_standard_universal_of_free_finite (n : ℕ)
    (hu : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      ∃! φ : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n) →* H,
        ∀ j, φ (peripheralStandardTuple n j.castSucc) = v j) :
    ∀ (H : Type) [Group H] (v : Fin (n + 2) → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n) →* H,
        ∀ j, φ (peripheralStandardTuple n j) = v j :=
  peripheral_presentation_of_free_init (peripheralStandardTuple n)
    (peripheral_standard_tuple_product n) hu

#print axioms peripheral_standard_universal_of_free_finite
end HodgeLean.Foundations.Program.G34Native
