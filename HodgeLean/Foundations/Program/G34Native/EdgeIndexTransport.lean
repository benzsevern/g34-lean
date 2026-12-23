module

public import HodgeLean.Foundations.Program.G34Native.CellIndexTransport

@[expose] public section

/-! # Sheet coordinates for the three kinds of edges -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

def edgeSheetEquiv (G : Type) (r : ℕ) : hg2_Edge G r ≃ hg2_Edge Unit r × G where
  toFun
    | Sum.inl (i, g) => (Sum.inl (i, ()), g)
    | Sum.inr (Sum.inl (i, g)) => (Sum.inr (Sum.inl (i, ())), g)
    | Sum.inr (Sum.inr (i, g)) => (Sum.inr (Sum.inr (i, ())), g)
  invFun
    | (Sum.inl (i, _), g) => Sum.inl (i, g)
    | (Sum.inr (Sum.inl (i, _)), g) => Sum.inr (Sum.inl (i, g))
    | (Sum.inr (Sum.inr (i, _)), g) => Sum.inr (Sum.inr (i, g))
  left_inv := by rintro (⟨i, g⟩ | ⟨i, g⟩ | ⟨i, g⟩) <;> rfl
  right_inv := by rintro ⟨(⟨i, u⟩ | ⟨i, u⟩ | ⟨i, u⟩), g⟩ <;> cases u <;> rfl

theorem edgeSheetEquiv_act {G : Type} [Group G] {r : ℕ} (h : G) (ε : hg2_Edge G r) :
    edgeSheetEquiv G r (hg2_actEdge h ε) =
      ((edgeSheetEquiv G r ε).1, h * (edgeSheetEquiv G r ε).2) := by
  rcases ε with ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, g⟩ <;> rfl

#print axioms edgeSheetEquiv
#print axioms edgeSheetEquiv_act
end HodgeLean.Foundations.Program.G34Native
