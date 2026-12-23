module

public import HodgeLean.Foundations.Program.G34Native.LiftedDeltaMap

@[expose] public section

/-! # Local incidence equations for lifted triangles at arbitrary puncture count -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The A-faces are read directly; the three B-face comparisons give all face equations.
Source: G32 Figure 1; G34 Proposition 7.1; `hg2_face0`, `hg2_face1`, `hg2_face2`. -/
theorem lifted_faces_of_B {G T : Type} [Group G] [TopologicalSpace T] {r : ℕ}
    (g : Fin r → G) (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), T))
    (h0 : ∀ i x, hg5_face (L (Sum.inr (i, x))) 0 =
      hg5_face (L (Sum.inl (i, x * (g i)⁻¹))) 0)
    (h1 : ∀ i x, hg5_face (L (Sum.inr (i, x))) 1 =
      hg5_face (L (Sum.inl (finRotate r i, x))) 1)
    (h2 : ∀ i x, hg5_face (L (Sum.inr (i, x))) 2 =
      hg5_face (L (Sum.inl (i, x))) 2) :
    ∀ τ, hg5_face (L τ) 0 = liftedEdge L (hg2_face0 g τ) ∧
      hg5_face (L τ) 1 = liftedEdge L (hg2_face1 τ) ∧
      hg5_face (L τ) 2 = liftedEdge L (hg2_face2 τ) := by
  rintro (⟨i, x⟩ | ⟨i, x⟩)
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨h0 i x, h1 i x, h2 i x⟩

/-- The three local vertex comparisons give all endpoints, including the inertia coset representative.
Source: G32 Figure 1; G34 Proposition 7.1; `hg5_face_vertex` and `hg2_src`, `hg2_tgt`. -/
theorem lifted_ends_of_vertices {G T : Type} [Group G] [TopologicalSpace T] {r : ℕ}
    (hr : 0 < r) (g : Fin r → G)
    (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), T))
    (h0 : ∀ i x, L (Sum.inl (i, x)) (StdSimplex.single 0) =
      L (Sum.inl (⟨0, hr⟩, x)) (StdSimplex.single 0))
    (h1 : ∀ i x, L (Sum.inl (i, x)) (StdSimplex.single 1) =
      L (Sum.inl (i, (x : G ⧸ Subgroup.zpowers (g i)).out)) (StdSimplex.single 1))
    (h2 : ∀ i x, L (Sum.inl (i, x)) (StdSimplex.single 2) =
      L (Sum.inl (⟨0, hr⟩, x * (hg2_Q g i)⁻¹)) (StdSimplex.single 2)) :
    ∀ ε, liftedEdge L ε 0 = liftedVert hr g L (hg2_src g ε) ∧
      liftedEdge L ε 1 = liftedVert hr g L (hg2_tgt g ε) := by
  rintro (⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩)
  · exact ⟨(hg5_face_vertex _).1.trans (h0 i x),
      (hg5_face_vertex _).2.1.trans (h1 i x)⟩
  · exact ⟨(hg5_face_vertex _).2.2.1.trans (h0 i x),
      (hg5_face_vertex _).2.2.2.1.trans (h2 i x)⟩
  · exact ⟨(hg5_face_vertex _).2.2.2.2.1.trans (h1 i x),
      (hg5_face_vertex _).2.2.2.2.2.trans (h2 i x)⟩

/-- Equivariance of the triangle maps gives the exact equivariance of their oriented edges.
Source: Hatcher, Algebraic Topology, §1.3; restriction to a parametrized face. -/
theorem lifted_edges_deck {G T : Type} [Group G] [TopologicalSpace T] [MulAction G T]
    {r : ℕ} (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), T))
    (hC : ∀ h : G, Continuous (fun c : T => h • c))
    (hL : ∀ h τ a, L (hg2_actTri h τ) a = h • L τ a) :
    ∀ (h : G) ε, (⟨fun c : T => h • c, hC h⟩ : C(T, T)).comp
      (liftedEdge L ε) = liftedEdge L (hg2_actEdge h ε) := by
  intro h ε
  rcases ε with ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ <;> ext t
  · exact (hL h (Sum.inl (i, x)) _).symm
  · exact (hL h (Sum.inl (i, x)) _).symm
  · exact (hL h (Sum.inl (i, x)) _).symm

#print axioms lifted_faces_of_B
#print axioms lifted_ends_of_vertices
#print axioms lifted_edges_deck
end HodgeLean.Foundations.Program.G34Native
