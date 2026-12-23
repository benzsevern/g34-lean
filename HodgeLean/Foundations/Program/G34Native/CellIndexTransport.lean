module

public import HodgeLean.Foundations.Program.G34Native.PullbackGeometricCells

@[expose] public section

/-! # Changing the indices of characteristic maps -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

theorem cells_reindex {X K J I : Type} [TopologicalSpace X] [TopologicalSpace K]
    {A : Set X} {B : Set K} {L : J → C(K, X)}
    (h : hg8_Cells A B L) (e : I ≃ J) :
    hg8_Cells A B (fun i => L (e i)) where
  closedA := h.closedA
  emb i := h.emb (e i)
  bdry i := h.bdry (e i)
  int i := h.int (e i)
  disj i j a b ha hb he := e.injective (h.disj _ _ a b ha hb he)
  cov x hx := by
    obtain ⟨j, a, ha⟩ := h.cov x hx
    exact ⟨e.symm j, a, by rw [e.apply_symm_apply]; exact ha⟩

def triangleSheetEquiv (G : Type) (r : ℕ) :
    hg2_Tri G r ≃ hg2_Tri Unit r × G where
  toFun
    | Sum.inl (i, g) => (Sum.inl (i, ()), g)
    | Sum.inr (i, g) => (Sum.inr (i, ()), g)
  invFun
    | (Sum.inl (i, _), g) => Sum.inl (i, g)
    | (Sum.inr (i, _), g) => Sum.inr (i, g)
  left_inv := by rintro (⟨i, g⟩ | ⟨i, g⟩) <;> rfl
  right_inv := by rintro ⟨(⟨i, u⟩ | ⟨i, u⟩), g⟩ <;> cases u <;> rfl

#print axioms cells_reindex
#print axioms triangleSheetEquiv
end HodgeLean.Foundations.Program.G34Native
