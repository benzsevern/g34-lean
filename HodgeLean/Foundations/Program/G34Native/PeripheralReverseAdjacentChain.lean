module

public import Mathlib.Data.List.Chain
public import HodgeLean.Foundations.Program.G34Native.PeripheralOrderedSplit
public import Mathlib.Data.List.FinRange
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Retaining adjacent indices in the reversed peripheral order -/
set_option maxHeartbeats 400000
namespace HodgeLean.Foundations.Program.G34Native

/-- A relation on consecutive descending indices is a chain on the reversed range. -/
theorem peripheral_reverse_finRange_chain {n : ℕ} (R : Fin n → Fin n → Prop)
    (h : ∀ i j, j.val = i.val + 1 → R j i) :
    (List.finRange n).reverse.IsChain R := by
  rw [List.finRange_reverse, List.isChain_map]
  apply List.isChain_iff_getElem.mpr
  intro i hi
  apply h
  simp only [List.getElem_finRange, Fin.rev, Fin.val_cast]
  have hi' : i + 1 < n := by simpa using hi
  omega

end HodgeLean.Foundations.Program.G34Native
