module

public import HodgeLean.Foundations.Program.G34Native.PeripheralGeometricCells
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverGeometricComparison

@[expose] public section

/-! # Marked attachments and realization through the geometric cell steps -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Apply the two geometric cell steps to the actual marked cover and its peripheral export.
Source: Hatcher, Algebraic Topology, §§1.2–1.3, 2.2; Fried, Israel J. Math.
179 (2010), §§1.1–1.2; `marked_cover_peripheral_presentation`. -/
theorem marked_selected_cover_attachments {G : Type} [Group G] [Finite G]
    {r : ℕ} {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (s : NielsenCoverIndex g) :
    let D := s.markedCover hr hg hne
    ∃ F : hg8_DeltaMap D.root D.C,
      Function.Injective F.vert ∧
      hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
        hg8_Iends (hg8_edge1 F) ∧
      hg8_Cells (hg8_skel1 F) hg8_bd F.tri ∧
      ∀ (h : G) ε,
        (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
          (F.edge ε) = F.edge (hg2_actEdge h ε) := by
  let D := s.markedCover hr hg hne
  obtain ⟨y, x, γ, hp, hu, hm, hl⟩ := marked_cover_peripheral_presentation hr hg hne s
  obtain ⟨B⟩ := peripheral_base_cells_aux hr D.branch D.branch_injective y γ hp hu
    (fun j => by obtain ⟨L, hL, _⟩ := hl j; exact ⟨L, hL⟩)
  exact D.peripheral_cells_lift_aux hr y x γ hm B

/-- The marked realization comparison follows from the same geometric cells.
Source: Hatcher, Algebraic Topology, §2.2; `marked_cover_realization_of_cells`. -/
theorem marked_selected_cover_realization_comparison {G : Type} [Group G] [Finite G]
    {r : ℕ} {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (s : NielsenCoverIndex g) :
    let D := s.markedCover hr hg hne
    ∃ e : AttachmentRealization D.root ≃ₜ D.C,
      ∀ (h : G) ε,
        (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
          ((⟨e, e.continuous⟩ : C(AttachmentRealization D.root, D.C)).comp
            ((attachmentDelta D.root).edge ε)) =
        (⟨e, e.continuous⟩ : C(AttachmentRealization D.root, D.C)).comp
          ((attachmentDelta D.root).edge (hg2_actEdge h ε)) := by
  obtain ⟨F, hv, he, ht, hd⟩ := marked_selected_cover_attachments hr hg hne s
  exact marked_cover_realization_of_cells hr hg hne s F hv he ht hd

#print axioms marked_selected_cover_attachments
#print axioms marked_selected_cover_realization_comparison
end HodgeLean.Foundations.Program.G34Native
