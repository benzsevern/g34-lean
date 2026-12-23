module

public import HodgeLean.Foundations.Program.G34Native.AttachedH1Comparison

@[expose] public section

/-! # Transport of attachment contracts along a homeomorphism -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Transport all six attachment clauses together, retaining the original cell indices.
Source: Hatcher, Algebraic Topology, §2.2, characteristic maps of cells. -/
theorem attachment_cells_homeomorph {X Y D J : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
    {A : Set X} {B : Set D} {Φ : J → C(D, X)}
    (h : hg8_Cells A B Φ) (e : X ≃ₜ Y) :
    hg8_Cells (e '' A) B (fun j => (⟨e, e.continuous⟩ : C(X, Y)).comp (Φ j)) where
  closedA := e.isClosedMap A h.closedA
  emb j := e.isClosedEmbedding.comp (h.emb j)
  bdry j b hb := ⟨Φ j b, h.bdry j b hb, rfl⟩
  int j y hy := by
    rintro ⟨x, hx, he⟩
    exact h.int j y hy (e.injective he ▸ hx)
  disj j k y z hy hz he := h.disj j k y z hy hz (e.injective he)
  cov y hy := by
    have hx : e.symm y ∉ A := fun hx => hy ⟨e.symm y, hx, e.apply_symm_apply y⟩
    obtain ⟨j, z, hz⟩ := h.cov (e.symm y) hx
    exact ⟨j, z, by change e (Φ j z) = y; rw [hz, e.apply_symm_apply]⟩

#print axioms attachment_cells_homeomorph
end HodgeLean.Foundations.Program.G34Native
