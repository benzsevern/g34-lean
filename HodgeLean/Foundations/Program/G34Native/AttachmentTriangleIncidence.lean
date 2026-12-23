module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealization
public import HodgeLean.Foundations.Program.PrymParabolicRealizationProofs

@[expose] public section

/-! # Vertex incidence of every labelled triangle -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The ordered three vertices of a labelled triangle, with the actual cyclic prefix product.
Source: G32 v0.16, Figure 1; `hg2_src`, `hg2_tgt` and `hg2_Q_rotate`. -/
def attachmentTriangleVertices {G : Type} [Group G] {r : ℕ} (g : Fin r → G) :
    hg2_Tri G r → Fin 3 → hg2_Vert g
  | Sum.inl (i, x) => ![Sum.inl x,
      Sum.inr (Sum.inr ⟨i, (x : G ⧸ Subgroup.zpowers (g i))⟩),
      Sum.inr (Sum.inl (x * (hg2_Q g i)⁻¹))]
  | Sum.inr (i, x) => ![Sum.inl x,
      Sum.inr (Sum.inr ⟨i, (x : G ⧸ Subgroup.zpowers (g i))⟩),
      Sum.inr (Sum.inl (x * (hg2_Q g (finRotate r i))⁻¹))]

/-- Every face has exactly the ordered endpoints of its triangle, including the last cyclic face.
Source: G32 v0.16, Figure 1; Hatcher, Algebraic Topology, §2.1, delta-complex incidences. -/
theorem attachment_face_endpoints {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (hprod : (List.ofFn g).prod = 1) (τ : hg2_Tri G r) (k : Fin 3) :
    hg2_src g (attachmentFace g τ k) = attachmentTriangleVertices g τ (k.succAbove 0) ∧
      hg2_tgt g (attachmentFace g τ k) = attachmentTriangleVertices g τ (k.succAbove 1) := by
  have hs : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by decide
  rcases τ with ⟨i, x⟩ | ⟨i, x⟩
  · fin_cases k <;> simp [attachmentFace, attachmentTriangleVertices, hg2_face0,
      hg2_face1, hg2_face2, hg2_src, hg2_tgt, hs]
  · have hc : ((x * (g i)⁻¹ : G) : G ⧸ Subgroup.zpowers (g i)) =
        (x : G ⧸ Subgroup.zpowers (g i)) := by
      apply QuotientGroup.eq.mpr
      simp
    have ht : x * (g i)⁻¹ * (hg2_Q g i)⁻¹ = x * (hg2_Q g (finRotate r i))⁻¹ := by
      rw [hg2_Q_rotate g hprod, mul_inv_rev, mul_assoc]
    fin_cases k <;> simp [attachmentFace, attachmentTriangleVertices, hg2_face0,
      hg2_face1, hg2_face2, hg2_src, hg2_tgt, hc, ht, hs]

#print axioms attachment_face_endpoints

/-- The three vertices of each model triangle are distinct, independently of the group labels.
Source: G32 v0.16, Figure 1; the free and branch vertex summands are disjoint. -/
theorem attachment_triangle_vertices_injective {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (τ : hg2_Tri G r) :
    Function.Injective (attachmentTriangleVertices g τ) := by
  intro a b he
  rcases τ with ⟨i, x⟩ | ⟨i, x⟩ <;> fin_cases a <;> fin_cases b <;>
    simp_all [attachmentTriangleVertices]

#print axioms attachment_triangle_vertices_injective
end HodgeLean.Foundations.Program.G34Native
