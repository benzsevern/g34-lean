module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBaseCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCellsMap

@[expose] public section

/-! # The explicit standard cell frame in a retained ambient sphere coordinate -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Retain the mapped standard tuple at its actual image base point. -/
def peripheralStandardImageTuple (n : ℕ) (e : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    Fin (n + 2) → FundamentalGroup
      ((Set.range (e ∘ peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
      (peripheralComplementHomeomorph (peripheralStandardBranch n) e (peripheralStandardBase n)) :=
  fun i => FundamentalGroup.map
    ⟨peripheralComplementHomeomorph (peripheralStandardBranch n) e,
      (peripheralComplementHomeomorph (peripheralStandardBranch n) e).continuous⟩
    (peripheralStandardBase n) (peripheralStandardTuple n i)

/-- Move the explicit standard cells and their exact tuple through the same retained coordinate.
Source: Hatcher, Algebraic Topology, §2.2, transport of characteristic maps. -/
def peripheralStandardImageCells (n : ℕ) (e : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    PeripheralBaseCells (e ∘ peripheralStandardBranch n)
      (peripheralComplementHomeomorph (peripheralStandardBranch n) e (peripheralStandardBase n))
      (peripheralStandardImageTuple n e) :=
  (peripheralStandardBaseCells n).map e

end HodgeLean.Foundations.Program.G34Native
