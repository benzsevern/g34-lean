module

public import HodgeLean.Foundations.Program.G34Native.AttachmentRealizationMap

@[expose] public section

/-! # Continuous functions supported on individual open triangles -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A compatible family whose only nonzero triangle is a product of its three barycentric weights.
Source: Hatcher, Algebraic Topology, §2.1; a simplex function vanishing on the entire boundary. -/
def attachmentTriangleBubbleDelta {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (σ : hg2_Tri G r) : hg8_DeltaMap g ℝ := by
  classical
  let f (τ : hg2_Tri G r) : C(StdSimplex ℝ (Fin 3), ℝ) :=
    ⟨fun a => if τ = σ then ∏ j : Fin 3, a.weights j else 0, by
      by_cases h : τ = σ
      · simp only [if_pos h]
        exact continuous_finsetProd _ (fun j _ => hg8_weights_continuous j)
      · simp only [if_neg h]
        exact continuous_const⟩
  refine ⟨f, fun _ => ContinuousMap.const _ 0, fun _ => 0, ?_, ?_⟩
  · intro τ
    have hf (k : Fin 3) : hg5_face (f τ) k = ContinuousMap.const _ 0 := by
      ext t
      change (if τ = σ then ∏ j : Fin 3, (hg8_facePt k t).weights j else 0) = 0
      have hp : (∏ j : Fin 3, (hg8_facePt k t).weights j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (hg8_facePt_weight_self k t)
      rw [hp]
      simp
    exact ⟨hf 0, hf 1, hf 2⟩
  · intro ε
    exact ⟨rfl, rfl⟩

/-- A continuous scalar function on the actual quotient, supported on one open triangle.
Source: Hatcher, Algebraic Topology, §2.1; the universal property of a realization. -/
def attachmentTriangleBubble {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (σ : hg2_Tri G r) : C(AttachmentRealization g, ℝ) :=
  attachmentRealizationMap (attachmentTriangleBubbleDelta g σ)

#print axioms attachmentTriangleBubble

/-- Triangle functions vanish on the edge skeleton and all other triangle labels.
Source: Hatcher, Algebraic Topology, §2.1; barycentric functions vanishing on the boundary. -/
theorem attachment_triangle_bubble_values {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (σ : hg2_Tri G r) :
    (∀ z, z ∈ hg8_skel1 (attachmentDelta g) → attachmentTriangleBubble g σ z = 0) ∧
      (∀ a, attachmentTriangleBubble g σ ((attachmentDelta g).tri σ a) =
        ∏ j : Fin 3, a.weights j) ∧
      ∀ τ, τ ≠ σ → ∀ a, attachmentTriangleBubble g σ ((attachmentDelta g).tri τ a) = 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases hz with ⟨v, rfl⟩ | hz
    · rfl
    · obtain ⟨ε, t, rfl⟩ := Set.mem_iUnion.mp hz
      rfl
  · intro a
    change (if σ = σ then ∏ j : Fin 3, a.weights j else 0) = _
    rw [if_pos rfl]
  · intro τ ht a
    change (if τ = σ then ∏ j : Fin 3, a.weights j else 0) = 0
    rw [if_neg ht]

#print axioms attachment_triangle_bubble_values

/-- The selected triangle function is strictly positive at each interior point of that triangle.
Source: Hatcher, Algebraic Topology, §2.1; positivity of interior barycentric coordinates. -/
theorem attachment_triangle_bubble_pos {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (τ : hg2_Tri G r) (a : StdSimplex ℝ (Fin 3)) (ha : a ∉ hg8_bd) :
    0 < attachmentTriangleBubble g τ ((attachmentDelta g).tri τ a) := by
  rw [(attachment_triangle_bubble_values g τ).2.1]
  apply Finset.prod_pos
  intro i _
  have hn : a.weights i ≠ 0 := fun h => ha ⟨i, h⟩
  exact lt_of_le_of_ne (a.nonneg i) (Ne.symm hn)

#print axioms attachment_triangle_bubble_pos
end HodgeLean.Foundations.Program.G34Native
