module

public import HodgeLean.Foundations.Program.G34Native.AttachmentCellTransport

@[expose] public section

/-! # Transport of characteristic-map contracts -/

set_option maxHeartbeats 400000

namespace HodgeLean.Foundations.Program.G34Native

/-- Transport a family of embedded cells along a homeomorphism of its ambient space. -/
theorem peripheral_cells_homeomorph {X Y D J : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
    {A : Set X} {B : Set D} {Φ : J → C(D, X)}
    (h : hg8_Cells A B Φ) (e : X ≃ₜ Y) :
    hg8_Cells (e '' A) B (fun j => (⟨e, e.continuous⟩ : C(X, Y)).comp (Φ j)) :=
  attachment_cells_homeomorph h e

#print axioms peripheral_cells_homeomorph

end HodgeLean.Foundations.Program.G34Native
