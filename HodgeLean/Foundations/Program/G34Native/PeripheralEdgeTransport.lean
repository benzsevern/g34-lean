module

public import HodgeLean.Foundations.Program.G34Native.PeripheralDeltaTransport

@[expose] public section

/-! # Transport of the edge attachment contract -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Restrict the ambient homeomorphism to the indexed one-skeleton. -/
def peripheralSkeletonHomeomorph {G X Y : Type} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g X) (e : X ≃ₜ Y) :
    hg8_skel1 F ≃ₜ hg8_skel1 (peripheralDeltaMap F ⟨e, e.continuous⟩) :=
  (e.image (hg8_skel1 F)).trans
    (Homeomorph.setCongr (peripheralDeltaMap_skel1 F ⟨e, e.continuous⟩).symm)

/-- A point of the one-skeleton is a vertex after transport exactly when it was a vertex. -/
theorem peripheralSkeletonHomeomorph_vertex {G X Y : Type} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g X) (e : X ≃ₜ Y) (x : hg8_skel1 F) :
    (peripheralSkeletonHomeomorph F e x : Y) ∈
        hg8_skel0 (peripheralDeltaMap F ⟨e, e.continuous⟩) ↔
      (x : X) ∈ hg8_skel0 F := by
  change e (x : X) ∈ hg8_skel0 (peripheralDeltaMap F ⟨e, e.continuous⟩) ↔ _
  rw [peripheralDeltaMap_skel0]
  exact e.injective.mem_set_image

/-- Transporting the ambient space retains the edge contract on the actual one-skeleton. -/
theorem peripheralDeltaMap_edge_cells {G X Y : Type} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g X) (e : X ≃ₜ Y)
    (h : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F)) :
    hg8_Cells
      (Subtype.val ⁻¹' hg8_skel0 (peripheralDeltaMap F ⟨e, e.continuous⟩) :
        Set (hg8_skel1 (peripheralDeltaMap F ⟨e, e.continuous⟩)))
      hg8_Iends (hg8_edge1 (peripheralDeltaMap F ⟨e, e.continuous⟩)) := by
  have ht := peripheral_cells_homeomorph h (peripheralSkeletonHomeomorph F e)
  have hA : peripheralSkeletonHomeomorph F e ''
      (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) =
      (Subtype.val ⁻¹' hg8_skel0 (peripheralDeltaMap F ⟨e, e.continuous⟩) :
        Set (hg8_skel1 (peripheralDeltaMap F ⟨e, e.continuous⟩))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (peripheralSkeletonHomeomorph_vertex F e x).2 hx
    · intro hy
      refine ⟨(peripheralSkeletonHomeomorph F e).symm y, ?_,
        (peripheralSkeletonHomeomorph F e).apply_symm_apply y⟩
      apply (peripheralSkeletonHomeomorph_vertex F e _).1
      change (y : Y) ∈ hg8_skel0 (peripheralDeltaMap F ⟨e, e.continuous⟩) at hy
      simpa only [Homeomorph.apply_symm_apply] using hy
  have hΦ : (fun j =>
      (⟨peripheralSkeletonHomeomorph F e, (peripheralSkeletonHomeomorph F e).continuous⟩ :
        C(hg8_skel1 F, hg8_skel1 (peripheralDeltaMap F ⟨e, e.continuous⟩))).comp
        (hg8_edge1 F j)) = hg8_edge1 (peripheralDeltaMap F ⟨e, e.continuous⟩) := by
    funext j
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    rfl
  rw [hA, hΦ] at ht
  exact ht

#print axioms peripheralSkeletonHomeomorph
#print axioms peripheralSkeletonHomeomorph_vertex
#print axioms peripheralDeltaMap_edge_cells

end HodgeLean.Foundations.Program.G34Native
