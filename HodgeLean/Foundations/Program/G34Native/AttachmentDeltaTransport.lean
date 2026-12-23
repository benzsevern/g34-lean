module

public import HodgeLean.Foundations.Program.G34Native.AttachmentCellTransport
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionDefs

@[expose] public section

/-! # Transport of the actual delta maps and their skeleta -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The vertex skeleton of the pushed characteristic maps is the image of the original one.
Source: Hatcher, Algebraic Topology, §2.1; images of characteristic maps. -/
theorem attachment_skel0_image {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : hg8_DeltaMap g X) (φ : C(X, Y)) :
    hg8_skel0 (hga_mapDelta F φ) = φ '' hg8_skel0 F := by
  change Set.range (φ ∘ F.vert) = φ '' Set.range F.vert
  exact Set.range_comp φ F.vert

#print axioms attachment_skel0_image

/-- The edge skeleton also transports as its literal image, with all edge indices retained.
Source: Hatcher, Algebraic Topology, §2.1; images of the characteristic maps. -/
theorem attachment_skel1_image {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : hg8_DeltaMap g X) (φ : C(X, Y)) :
    hg8_skel1 (hga_mapDelta F φ) = φ '' hg8_skel1 F := by
  rw [hg8_skel1, attachment_skel0_image, hg8_skel1, Set.image_union, Set.image_iUnion]
  congr 1
  apply congrArg Set.iUnion
  funext ε
  change Set.range (φ ∘ F.edge ε) = φ '' Set.range (F.edge ε)
  exact Set.range_comp φ (F.edge ε)

#print axioms attachment_skel1_image

/-- Both attachment contracts transport on the actual pushed characteristic maps.
Source: Hatcher, Algebraic Topology, §§2.1–2.2; homeomorphic realizations of a delta complex. -/
theorem attachment_contracts_homeomorph {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : hg8_DeltaMap g X) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) (e : X ≃ₜ Y) :
    let F' := hga_mapDelta F (⟨e, e.continuous⟩ : C(X, Y))
    Function.Injective F'.vert ∧
      hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F' : Set (hg8_skel1 F'))
        hg8_Iends (hg8_edge1 F') ∧
      hg8_Cells (hg8_skel1 F') hg8_bd F'.tri := by
  let φ : C(X, Y) := ⟨e, e.continuous⟩
  let F' := hga_mapDelta F φ
  let es : hg8_skel1 F ≃ₜ hg8_skel1 F' := e.subtype (fun x => by
    change x ∈ hg8_skel1 F ↔ e x ∈ hg8_skel1 F'
    rw [attachment_skel1_image]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => e.injective hzx ▸ hz⟩)
  have hA : es '' (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) =
      (Subtype.val ⁻¹' hg8_skel0 F' : Set (hg8_skel1 F')) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e x.val ∈ hg8_skel0 F'
      rw [attachment_skel0_image]
      exact ⟨x.val, hx, rfl⟩
    · intro hy
      refine ⟨es.symm y, ?_, es.apply_symm_apply y⟩
      change e.symm y.val ∈ hg8_skel0 F
      change y.val ∈ hg8_skel0 F' at hy
      rw [attachment_skel0_image] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      change e z = y.val at hzy
      rwa [← hzy, e.symm_apply_apply]
  refine ⟨e.injective.comp hv, ?_, ?_⟩
  · have hh := attachment_cells_homeomorph he es
    rw [hA] at hh
    exact hh
  · have hh := attachment_cells_homeomorph ht e
    change hg8_Cells (φ '' hg8_skel1 F) hg8_bd (fun j => φ.comp (F.tri j)) at hh
    rw [← attachment_skel1_image F φ] at hh
    exact hh

#print axioms attachment_contracts_homeomorph
end HodgeLean.Foundations.Program.G34Native
