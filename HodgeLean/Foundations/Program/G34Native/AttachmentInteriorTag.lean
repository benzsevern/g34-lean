module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealization

@[expose] public section

/-! # Interior triangle labels survive the quotient identifications -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The interior triangle label of a raw piece, absent on the entire boundary.
Source: Hatcher, Algebraic Topology, §2.1, open cells in a delta-complex realization. -/
def attachmentPieceInteriorTag {G : Type} [Group G] {r : ℕ} (g : Fin r → G) :
    AttachmentPieces g → Option (hg2_Tri G r × StdSimplex ℝ (Fin 3)) := by
  classical
  exact Sum.elim (fun _ => none) (Sum.elim (fun _ => none)
    (fun z => if z.2 ∈ hg8_bd then none else some (z.1, z.2)))

/-- The raw interior label is constant on every generated gluing class.
Source: Hatcher, Algebraic Topology, §2.1; faces lie in the boundary of the standard simplex. -/
theorem attachment_piece_interior_tag_respects {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (p q : AttachmentPieces g) (h : (attachmentSetoid g).r p q) :
    attachmentPieceInteriorTag g p = attachmentPieceInteriorTag g q := by
  classical
  induction h with
  | rel p q h =>
      rcases h with ⟨ε, rfl, rfl⟩ | ⟨ε, rfl, rfl⟩ | ⟨τ, k, t, rfl, rfl⟩
      · rfl
      · rfl
      · have hb : hg8_facePt k t ∈ hg8_bd := ⟨k, hg8_facePt_weight_self k t⟩
        change (if hg8_facePt k t ∈ hg8_bd then none else some (τ, hg8_facePt k t)) = none
        rw [if_pos hb]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

#print axioms attachment_piece_interior_tag_respects
end HodgeLean.Foundations.Program.G34Native
