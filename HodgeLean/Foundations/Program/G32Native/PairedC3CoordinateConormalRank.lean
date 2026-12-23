module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.ConormalBaseChange
public import HodgeLean.Foundations.Program.G32Native.PairedC3CoordinateChartConormal
public import HodgeLean.Foundations.Program.G32Native.PairedC3NormalizedCoordinateChart

@[expose] public section

/-! # The number of discarded projective conormal coordinates -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program

/-- Removing the retained projective coordinates leaves exactly the
codimension number of normal labels. -/
theorem paired_c3_coordinate_normal_card {n k : ℕ}
    (e : Fin (k + 1) ↪ Fin (n + 1)) :
    Fintype.card {j : Fin (n + 1) // j ∉ Set.range e} = n - k := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin,
    Fintype.card_fin]
  omega

end HodgeLean.Foundations.Program.G32Native
