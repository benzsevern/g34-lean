module

public import HodgeLean.Foundations.Program.G34Native.AttachmentInteriorTag

@[expose] public section

/-! # Separation of triangle interiors from the edge skeleton -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The interior triangle label descended to the actual quotient.
Source: Hatcher, Algebraic Topology, §2.1, distinct open cells of a realization. -/
def attachmentInteriorTag {G : Type} [Group G] {r : ℕ} (g : Fin r → G) :
    AttachmentRealization g → Option (hg2_Tri G r × StdSimplex ℝ (Fin 3)) :=
  Quotient.lift (attachmentPieceInteriorTag g) (attachment_piece_interior_tag_respects g)

/-- The entire edge skeleton has no interior triangle label.
Source: Hatcher, Algebraic Topology, §2.1; the zero- and one-dimensional strata. -/
theorem attachment_interior_tag_skel1 {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (z : AttachmentRealization g) (hz : z ∈ hg8_skel1 (attachmentDelta g)) :
    attachmentInteriorTag g z = none := by
  rcases hz with ⟨v, rfl⟩ | hz
  · rfl
  · obtain ⟨ε, t, rfl⟩ := Set.mem_iUnion.mp hz
    rfl

#print axioms attachment_interior_tag_skel1

/-- An interior triangle retains its exact label and simplex parameter in the quotient.
Source: Hatcher, Algebraic Topology, §2.1; interiors are unaffected by boundary identifications. -/
theorem attachment_interior_tag_triangle {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (τ : hg2_Tri G r) (a : StdSimplex ℝ (Fin 3)) (ha : a ∉ hg8_bd) :
    attachmentInteriorTag g ((attachmentDelta g).tri τ a) = some (τ, a) := by
  classical
  change (if a ∈ hg8_bd then none else some (τ, a)) = some (τ, a)
  rw [if_neg ha]

#print axioms attachment_interior_tag_triangle

/-- An interior triangle point has a unique triangle representative, even among boundary points.
Source: Hatcher, Algebraic Topology, §2.1; only boundary points are glued. -/
theorem attachment_triangle_interior_unique {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (τ σ : hg2_Tri G r) (a b : StdSimplex ℝ (Fin 3))
    (ha : a ∉ hg8_bd) (h : (attachmentDelta g).tri τ a = (attachmentDelta g).tri σ b) :
    τ = σ ∧ a = b := by
  classical
  have ht := congrArg (attachmentInteriorTag g) h
  rw [attachment_interior_tag_triangle g τ a ha] at ht
  change some (τ, a) = (if b ∈ hg8_bd then none else some (σ, b)) at ht
  by_cases hb : b ∈ hg8_bd
  · rw [if_pos hb] at ht
    contradiction
  · rw [if_neg hb] at ht
    exact Prod.mk.inj (Option.some.inj ht)

#print axioms attachment_triangle_interior_unique

/-- A triangle interior cannot meet any vertex or parametrized edge of the realization.
Source: Hatcher, Algebraic Topology, §2.1, disjointness of open cells from lower skeleta. -/
theorem attachment_triangle_interior_not_skel1 {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (τ : hg2_Tri G r) (a : StdSimplex ℝ (Fin 3)) (ha : a ∉ hg8_bd) :
    (attachmentDelta g).tri τ a ∉ hg8_skel1 (attachmentDelta g) := by
  intro hz
  have he := attachment_interior_tag_skel1 g _ hz
  rw [attachment_interior_tag_triangle g τ a ha] at he
  contradiction

#print axioms attachment_triangle_interior_not_skel1
end HodgeLean.Foundations.Program.G34Native
