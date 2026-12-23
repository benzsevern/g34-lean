module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellTransport
public import HodgeLean.Foundations.Program.PrymParabolicSkeletaModels

@[expose] public section

/-! # Transport of sphere incidence maps -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Postcompose every characteristic map and vertex with the same continuous map. -/
def peripheralDeltaMap {G X Y : Type} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g X) (f : C(X, Y)) : hg8_DeltaMap g Y where
  tri τ := f.comp (F.tri τ)
  edge ε := f.comp (F.edge ε)
  vert v := f (F.vert v)
  faces τ := by
    obtain ⟨h0, h1, h2⟩ := F.faces τ
    exact ⟨congrArg (f.comp) h0, congrArg (f.comp) h1, congrArg (f.comp) h2⟩
  ends ε := ⟨congrArg f (F.ends ε).1, congrArg f (F.ends ε).2⟩

/-- The vertex set is transported literally, retaining its index labels. -/
theorem peripheralDeltaMap_skel0 {G X Y : Type} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g X) (f : C(X, Y)) :
    hg8_skel0 (peripheralDeltaMap F f) = f '' hg8_skel0 F := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨F.vert v, ⟨v, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, rfl⟩

/-- The union of vertices and edges is transported by the same map. -/
theorem peripheralDeltaMap_skel1 {G X Y : Type} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g X) (f : C(X, Y)) :
    hg8_skel1 (peripheralDeltaMap F f) = f '' hg8_skel1 F := by
  rw [hg8_skel1, peripheralDeltaMap_skel0, hg8_skel1, Set.image_union]
  congr 1
  ext y
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨ε, t, rfl⟩
    exact ⟨F.edge ε t, ⟨ε, t, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨ε, t, rfl⟩, rfl⟩
    exact ⟨ε, t, rfl⟩

/-- An ambient homeomorphism retains embedded triangle contracts. -/
theorem peripheralDeltaMap_triangle_cells {G X Y : Type} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g X) (e : X ≃ₜ Y)
    (h : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) :
    hg8_Cells (hg8_skel1 (peripheralDeltaMap F ⟨e, e.continuous⟩)) hg8_bd
      (peripheralDeltaMap F ⟨e, e.continuous⟩).tri := by
  rw [peripheralDeltaMap_skel1]
  exact peripheral_cells_homeomorph h e

#print axioms peripheralDeltaMap
#print axioms peripheralDeltaMap_skel0
#print axioms peripheralDeltaMap_skel1
#print axioms peripheralDeltaMap_triangle_cells

end HodgeLean.Foundations.Program.G34Native
