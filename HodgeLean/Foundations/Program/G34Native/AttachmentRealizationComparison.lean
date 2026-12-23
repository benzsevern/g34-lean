module

public import HodgeLean.Foundations.Program.G34Native.AttachmentStrata
public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationCompact

@[expose] public section

/-! # A homeomorphism from compatible geometric characteristic maps -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The quotient map evaluates on the geometric vertex.
Source: Hatcher, Algebraic Topology, §2.1; `attachmentRealizationMap`. -/
theorem attachmentRealizationMap_vert {G T : Type} [Group G] [TopologicalSpace T]
    {r : ℕ} {g : Fin r → G} (F : hg8_DeltaMap g T) (v : hg2_Vert g) :
    attachmentRealizationMap F ((attachmentDelta g).vert v) = F.vert v := rfl

/-- The quotient map evaluates on the geometric edge.
Source: Hatcher, Algebraic Topology, §2.1; `attachmentRealizationMap`. -/
theorem attachmentRealizationMap_edge {G T : Type} [Group G] [TopologicalSpace T]
    {r : ℕ} {g : Fin r → G} (F : hg8_DeltaMap g T) (ε : hg2_Edge G r) (t : unitInterval) :
    attachmentRealizationMap F ((attachmentDelta g).edge ε t) = F.edge ε t := rfl

/-- The quotient map evaluates on the geometric triangle.
Source: Hatcher, Algebraic Topology, §2.1; `attachmentRealizationMap`. -/
theorem attachmentRealizationMap_tri {G T : Type} [Group G] [TopologicalSpace T]
    {r : ℕ} {g : Fin r → G} (F : hg8_DeltaMap g T) (τ : hg2_Tri G r)
    (a : StdSimplex ℝ (Fin 3)) :
    attachmentRealizationMap F ((attachmentDelta g).tri τ a) = F.tri τ a := rfl

/-- The geometric cell contracts make the universal realization map bijective.
Source: Hatcher, Algebraic Topology, §2.1; disjoint interiors and coverage of the skeleta. -/
theorem attachmentRealizationMap_bijective {G T : Type} [Group G] [TopologicalSpace T]
    {r : ℕ} {g : Fin r → G} (F : hg8_DeltaMap g T) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) :
    Function.Bijective (attachmentRealizationMap F) := by
  have hvertex (v : hg2_Vert g) : F.vert v ∈ hg8_skel1 F := Or.inl ⟨v, rfl⟩
  have hedge (ε : hg2_Edge G r) (t : unitInterval) : F.edge ε t ∈ hg8_skel1 F :=
    Or.inr (Set.mem_iUnion.mpr ⟨ε, t, rfl⟩)
  have hei (ε : hg2_Edge G r) (t : unitInterval) (hi : t ∉ hg8_Iends) :
      F.edge ε t ∉ hg8_skel0 F := he.int ε t hi
  constructor
  · intro x y hxy
    rcases attachment_strata_cover g x with ⟨v, rfl⟩ | ⟨ε, s, hs, rfl⟩ | ⟨τ, a, ha, rfl⟩
    · rcases attachment_strata_cover g y with ⟨w, rfl⟩ | ⟨δ, t, ht', rfl⟩ | ⟨σ, b, hb, rfl⟩
      · exact congrArg (attachmentDelta g).vert (hv hxy)
      · exact False.elim (hei δ t ht' (hxy ▸ (show F.vert v ∈ hg8_skel0 F from ⟨v, rfl⟩)))
      · exact False.elim (ht.int σ b hb (hxy ▸ hvertex v))
    · rcases attachment_strata_cover g y with ⟨w, rfl⟩ | ⟨δ, t, ht', rfl⟩ | ⟨σ, b, hb, rfl⟩
      · exact False.elim (hei ε s hs (hxy.symm ▸ (show F.vert w ∈ hg8_skel0 F from ⟨w, rfl⟩)))
      · have hd : ε = δ := he.disj ε δ s t hs ht' (Subtype.ext hxy)
        subst δ
        have hst := (he.emb ε).injective (Subtype.ext hxy)
        exact congrArg ((attachmentDelta g).edge ε) hst
      · exact False.elim (ht.int σ b hb (hxy ▸ hedge ε s))
    · rcases attachment_strata_cover g y with ⟨w, rfl⟩ | ⟨δ, t, ht', rfl⟩ | ⟨σ, b, hb, rfl⟩
      · exact False.elim (ht.int τ a ha (hxy.symm ▸ hvertex w))
      · exact False.elim (ht.int τ a ha (hxy.symm ▸ hedge δ t))
      · have hd := ht.disj τ σ a b ha hb hxy
        subst σ
        exact congrArg ((attachmentDelta g).tri τ) ((ht.emb τ).injective hxy)
  · intro y
    by_cases hy : y ∈ hg8_skel1 F
    · rcases hy with ⟨v, rfl⟩ | hy
      · exact ⟨(attachmentDelta g).vert v, rfl⟩
      · obtain ⟨ε, t, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨(attachmentDelta g).edge ε t, rfl⟩
    · obtain ⟨τ, a, rfl⟩ := ht.cov y hy
      exact ⟨(attachmentDelta g).tri τ a, rfl⟩

/-- A finite labelled realization with geometric characteristic maps is homeomorphic to its surface.
Source: Hatcher, Algebraic Topology, §2.1; compact-to-Hausdorff continuous bijections. -/
def attachmentRealizationHomeomorph {G T : Type} [Group G] [Finite G]
    [TopologicalSpace T] [T2Space T] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g T) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) : AttachmentRealization g ≃ₜ T := by
  letI := attachment_realization_compact g
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (attachmentRealizationMap F) (attachmentRealizationMap_bijective F hv he ht))
    (attachmentRealizationMap F).continuous

/-- The realization comparison retains the original oriented edge maps.
Source: the definition of `attachmentRealizationHomeomorph`. -/
theorem attachmentRealizationHomeomorph_edge {G T : Type} [Group G] [Finite G]
    [TopologicalSpace T] [T2Space T] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g T) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) (ε : hg2_Edge G r) (t : unitInterval) :
    attachmentRealizationHomeomorph F hv he ht ((attachmentDelta g).edge ε t) =
      F.edge ε t := rfl

/-- Equivariant geometric edges give the exact deck equation in the realization comparison.
Source: Hatcher, Algebraic Topology, §§1.3, 2.1; the characteristic-map construction. -/
theorem attachment_realization_of_cells {G T : Type} [Group G] [Finite G]
    [TopologicalSpace T] [T2Space T] [MulAction G T] {r : ℕ} {g : Fin r → G}
    (F : hg8_DeltaMap g T) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (hC : ∀ h : G, Continuous (fun c : T => h • c))
    (hd : ∀ (h : G) ε, (⟨fun c : T => h • c, hC h⟩ : C(T, T)).comp
      (F.edge ε) = F.edge (hg2_actEdge h ε)) :
    ∃ e : AttachmentRealization g ≃ₜ T,
      ∀ (h : G) ε,
        (⟨fun c : T => h • c, hC h⟩ : C(T, T)).comp
          ((⟨e, e.continuous⟩ : C(AttachmentRealization g, T)).comp
            ((attachmentDelta g).edge ε)) =
        (⟨e, e.continuous⟩ : C(AttachmentRealization g, T)).comp
          ((attachmentDelta g).edge (hg2_actEdge h ε)) := by
  refine ⟨attachmentRealizationHomeomorph F hv he ht, ?_⟩
  intro h ε
  ext t
  exact congrArg (fun f : C(unitInterval, T) => f t) (hd h ε)

#print axioms attachmentRealizationMap_vert
#print axioms attachmentRealizationMap_edge
#print axioms attachmentRealizationMap_tri
#print axioms attachmentRealizationMap_bijective
#print axioms attachmentRealizationHomeomorph
#print axioms attachmentRealizationHomeomorph_edge
#print axioms attachment_realization_of_cells
end HodgeLean.Foundations.Program.G34Native
