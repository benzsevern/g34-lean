module

public import HodgeLean.Foundations.Program.G34Native.AttachmentQuadraticCoordinates

@[expose] public section

/-! # Continuous functions selecting individual open edges -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Edge quadratics extended compatibly across every triangle by barycentric products.
Source: Hatcher, Algebraic Topology, §2.1; polynomial functions compatible with simplex faces. -/
def attachmentEdgeBubbleDelta {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (ε₀ : hg2_Edge G r) : hg8_DeltaMap g ℝ := by
  classical
  let e (ε : hg2_Edge G r) : C(unitInterval, ℝ) :=
    ⟨fun t => if ε = ε₀ then (t : ℝ) * (1 - (t : ℝ)) else 0, by
      by_cases h : ε = ε₀
      · simp only [if_pos h]
        fun_prop
      · simp only [if_neg h]
        exact continuous_const⟩
  let f (τ : hg2_Tri G r) : C(StdSimplex ℝ (Fin 3), ℝ) :=
    ⟨fun a => ∑ k : Fin 3, (if attachmentFace g τ k = ε₀ then (1 : ℝ) else 0) *
      ∏ j : Fin 2, a.weights (k.succAbove j),
      continuous_finsetSum _ (fun k _ => continuous_const.mul
        (continuous_finsetProd _ (fun j _ => hg8_weights_continuous (k.succAbove j))))⟩
  refine ⟨f, e, fun _ => 0, ?_, ?_⟩
  · intro τ
    have hf (k : Fin 3) : hg5_face (f τ) k = e (attachmentFace g τ k) := by
      ext t
      change (∑ l : Fin 3, (if attachmentFace g τ l = ε₀ then (1 : ℝ) else 0) *
        ∏ j : Fin 2, (hg8_facePt k t).weights (l.succAbove j)) =
          (if attachmentFace g τ k = ε₀ then (t : ℝ) * (1 - (t : ℝ)) else 0)
      rw [attachment_quadratic_face]
      split_ifs <;> ring
    exact ⟨by simpa [attachmentFace] using hf 0,
      by simpa [attachmentFace] using hf 1,
      by simpa [attachmentFace] using hf 2⟩
  · intro ε
    constructor <;> simp [e]

/-- The continuous edge-selecting function on the actual quotient.
Source: Hatcher, Algebraic Topology, §2.1; the universal property of the realization. -/
def attachmentEdgeBubble {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (ε : hg2_Edge G r) : C(AttachmentRealization g, ℝ) :=
  attachmentRealizationMap (attachmentEdgeBubbleDelta g ε)

#print axioms attachmentEdgeBubble

/-- Edge functions vanish on vertices and other edge labels and recover their chosen quadratic.
Source: Hatcher, Algebraic Topology, §2.1; the endpoint-vanishing edge interpolation. -/
theorem attachment_edge_bubble_values {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (ε : hg2_Edge G r) :
    (∀ v, attachmentEdgeBubble g ε ((attachmentDelta g).vert v) = 0) ∧
      (∀ t, attachmentEdgeBubble g ε ((attachmentDelta g).edge ε t) = (t : ℝ) * (1 - (t : ℝ))) ∧
      ∀ δ, δ ≠ ε → ∀ t, attachmentEdgeBubble g ε ((attachmentDelta g).edge δ t) = 0 := by
  classical
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro t
    change (if ε = ε then (t : ℝ) * (1 - (t : ℝ)) else 0) = _
    rw [if_pos rfl]
  · intro δ hd t
    change (if δ = ε then (t : ℝ) * (1 - (t : ℝ)) else 0) = 0
    rw [if_neg hd]

#print axioms attachment_edge_bubble_values

/-- The chosen edge function is strictly positive at every interior point of that edge.
Source: Hatcher, Algebraic Topology, §2.1; positivity of the interval quadratic away from endpoints. -/
theorem attachment_edge_bubble_pos {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (ε : hg2_Edge G r) (t : unitInterval) (ht : t ∉ hg8_Iends) :
    0 < attachmentEdgeBubble g ε ((attachmentDelta g).edge ε t) := by
  rw [(attachment_edge_bubble_values g ε).2.1]
  rcases hg8_unit_endpoint' t with h | h | h
  · exact False.elim (ht (Or.inl h))
  · exact False.elim (ht (Or.inr h))
  · exact mul_pos h.1 (sub_pos.mpr h.2)

#print axioms attachment_edge_bubble_pos
end HodgeLean.Foundations.Program.G34Native
