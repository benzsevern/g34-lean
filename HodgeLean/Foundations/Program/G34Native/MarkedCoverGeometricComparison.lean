module

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverConsumers
public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationComparison

@[expose] public section

/-! # The marked-cover realization from geometric characteristic maps -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The marked selection has the requested realization comparison whenever its geometric
characteristic maps have been constructed. The cells and their original oriented edges are
retained in the statement.
Source: Hatcher, Algebraic Topology, §§1.3, 2.1; G34 Proposition 7.1;
`attachment_realization_of_cells`. -/
theorem marked_cover_realization_of_cells {G : Type} [Group G] [Finite G]
    {r : ℕ} {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (s : NielsenCoverIndex g)
    (F : hg8_DeltaMap (s.markedCover hr hg hne).root (s.markedCover hr hg hne).C)
    (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (hd : ∀ (h : G) ε,
      (⟨fun c : (s.markedCover hr hg hne).C => h • c,
        ((s.markedCover hr hg hne).holomorphic_action h).continuous⟩ :
          C((s.markedCover hr hg hne).C, (s.markedCover hr hg hne).C)).comp
        (F.edge ε) = F.edge (hg2_actEdge h ε)) :
    let D := s.markedCover hr hg hne
    ∃ e : AttachmentRealization D.root ≃ₜ D.C,
      ∀ (h : G) ε,
        (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
          ((⟨e, e.continuous⟩ : C(AttachmentRealization D.root, D.C)).comp
            ((attachmentDelta D.root).edge ε)) =
        (⟨e, e.continuous⟩ : C(AttachmentRealization D.root, D.C)).comp
          ((attachmentDelta D.root).edge (hg2_actEdge h ε)) :=
  attachment_realization_of_cells F hv he ht
    (fun h => ((s.markedCover hr hg hne).holomorphic_action h).continuous) hd

#print axioms marked_cover_realization_of_cells
end HodgeLean.Foundations.Program.G34Native
