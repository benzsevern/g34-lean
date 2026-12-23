module

public import HodgeLean.Foundations.Program.G34Native.BranchedEdgeUniqueness
public import HodgeLean.Foundations.Program.G34Native.LiftedDeltaIncidence

@[expose] public section

/-! # Face incidence from base projection and unramified endpoints -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- For every puncture count, the three base-edge comparisons and their normalized
unramified endpoints determine the lifted face equations, including at the branch vertex.
Source: Hatcher, Algebraic Topology, §1.3, uniqueness of lifts;
`hg5_lift_faces_proof` and `lifted_faces_of_B`. -/
theorem GaloisCurveCover.lifted_faces_from_projection {G : Type} [Group G] [Finite G]
    {r : ℕ} (D : GaloisCurveCover G r)
    (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), D.C))
    (hp0 : ∀ i x t, D.map (hg5_face (L (Sum.inr (i, x))) 0 t) =
      D.map (hg5_face (L (Sum.inl (i, x * (D.root i)⁻¹))) 0 t))
    (hp1 : ∀ i x t, D.map (hg5_face (L (Sum.inr (i, x))) 1 t) =
      D.map (hg5_face (L (Sum.inl (finRotate r i, x))) 1 t))
    (hp2 : ∀ i x t, D.map (hg5_face (L (Sum.inr (i, x))) 2 t) =
      D.map (hg5_face (L (Sum.inl (i, x))) 2 t))
    (hu0 : ∀ i x (t : unitInterval), t ≠ 0 →
      D.map (hg5_face (L (Sum.inr (i, x))) 0 t) ∉ Set.range D.branch)
    (hu1 : ∀ i x (t : unitInterval), t ≠ 1 →
      D.map (hg5_face (L (Sum.inr (i, x))) 1 t) ∉ Set.range D.branch)
    (hu2 : ∀ i x (t : unitInterval), t ≠ 1 →
      D.map (hg5_face (L (Sum.inr (i, x))) 2 t) ∉ Set.range D.branch)
    (he0 : ∀ i x, L (Sum.inr (i, x)) (StdSimplex.single 2) =
      L (Sum.inl (i, x * (D.root i)⁻¹)) (StdSimplex.single 2))
    (he1 : ∀ i x, L (Sum.inr (i, x)) (StdSimplex.single 0) =
      L (Sum.inl (finRotate r i, x)) (StdSimplex.single 0))
    (he2 : ∀ i x, L (Sum.inr (i, x)) (StdSimplex.single 0) =
      L (Sum.inl (i, x)) (StdSimplex.single 0)) :
    ∀ τ, hg5_face (L τ) 0 = liftedEdge L (hg2_face0 D.root τ) ∧
      hg5_face (L τ) 1 = liftedEdge L (hg2_face1 τ) ∧
      hg5_face (L τ) 2 = liftedEdge L (hg2_face2 τ) := by
  apply lifted_faces_of_B D.root L
  · intro i x
    apply D.edge_unique_end _ _ (hp0 i x) (hu0 i x)
    exact (hg5_face_vertex _).2.2.2.2.2.trans
      ((he0 i x).trans (hg5_face_vertex _).2.2.2.2.2.symm)
  · intro i x
    apply D.edge_unique_start _ _ (hp1 i x) (hu1 i x)
    exact (hg5_face_vertex _).2.2.1.trans
      ((he1 i x).trans (hg5_face_vertex _).2.2.1.symm)
  · intro i x
    apply D.edge_unique_start _ _ (hp2 i x) (hu2 i x)
    exact (hg5_face_vertex _).1.trans
      ((he2 i x).trans (hg5_face_vertex _).1.symm)

#print axioms GaloisCurveCover.lifted_faces_from_projection
end HodgeLean.Foundations.Program.G34Native
