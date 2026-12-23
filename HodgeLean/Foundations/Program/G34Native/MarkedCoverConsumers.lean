module

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationCells
public import HodgeLean.Foundations.Program.G34Native.AttachmentDeltaTransport
public import HodgeLean.Papers.G34BoundaryDefs

@[expose] public section

/-! # Consumers of the downstream marked cover family -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The O4c boundary record interface on the marked family, with its actual factor fibres.
Source: G34 Lemmas 8.1–8.3, Proposition 8.5; `g34b_BoundaryPeriodMap`.
This names the record type and does not supply a boundary record. -/
abbrev MarkedPrintedBoundaryPeriodMap (F : HodgeLean.Papers.wtr_UniversalFamily 4 1) :=
  HodgeLean.Papers.g34b_BoundaryPeriodMap F markedPrintedGeometricPrymFamily.toPrymFamily.fiber

/-- An oriented realization comparison supplies the O5 attachments for the marked selection.
Source: Hatcher, Algebraic Topology, §§2.1–2.2; G34 Proposition 7.1.
The geometric homeomorphism is an explicit input of this implication. -/
theorem marked_cover_attachments_of_realization {G : Type} [Group G] [Finite G]
    {r : ℕ} {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (s : NielsenCoverIndex g)
    (comparison : let D := s.markedCover hr hg hne
      ∃ e : AttachmentRealization D.root ≃ₜ D.C,
        ∀ (h : G) ε,
          (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
            ((⟨e, e.continuous⟩ : C(AttachmentRealization D.root, D.C)).comp
              ((attachmentDelta D.root).edge ε)) =
          (⟨e, e.continuous⟩ : C(AttachmentRealization D.root, D.C)).comp
            ((attachmentDelta D.root).edge (hg2_actEdge h ε))) :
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
  have hN : b4_Nielsen D.root := by
    rw [(s.markedCover_marking hr hg hne).1]
    exact b4_nielsen_of_sameComponent s.component hg
  obtain ⟨hv, he, ht⟩ := attachment_realization_cells_aux D.root hr hN D.root_nontrivial
  obtain ⟨e, hd⟩ := comparison
  let F := hga_mapDelta (attachmentDelta D.root)
    (⟨e, e.continuous⟩ : C(AttachmentRealization D.root, D.C))
  obtain ⟨hv', he', ht'⟩ := attachment_contracts_homeomorph (attachmentDelta D.root) hv he ht e
  exact ⟨F, hv', he', ht', hd⟩

#print axioms MarkedPrintedBoundaryPeriodMap
#print axioms marked_cover_attachments_of_realization
end HodgeLean.Foundations.Program.G34Native
