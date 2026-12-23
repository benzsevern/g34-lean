module

public import HodgeLean.Foundations.Program.PrymParabolicSkeletaDefs

@[expose] public section

/-! # Reading characteristic maps from lifted triangles at any puncture count -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Read the three kinds of edges from the A-triangles, at any puncture count.
Source: G32 Figure 1; G34 Proposition 7.1; `hg2_face0`, `hg2_face1`, `hg2_face2`. -/
def liftedEdge {G T : Type} [TopologicalSpace T] {r : ℕ}
    (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), T)) : hg2_Edge G r → C(unitInterval, T)
  | Sum.inl (i, x) => hg5_face (L (Sum.inl (i, x))) 2
  | Sum.inr (Sum.inl (i, x)) => hg5_face (L (Sum.inl (i, x))) 1
  | Sum.inr (Sum.inr (i, x)) => hg5_face (L (Sum.inl (i, x))) 0

/-- Read vertices from lifted triangles, retaining the chosen representative of each inertia coset.
Source: G32 Figure 1; G34 Proposition 7.1; `hg5_liftVert`. -/
def liftedVert {G T : Type} [Group G] [TopologicalSpace T] {r : ℕ}
    (hr : 0 < r) (g : Fin r → G)
    (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), T)) : hg2_Vert g → T
  | Sum.inl x => L (Sum.inl (⟨0, hr⟩, x)) (StdSimplex.single 0)
  | Sum.inr (Sum.inl z) => L (Sum.inl (⟨0, hr⟩, z)) (StdSimplex.single 2)
  | Sum.inr (Sum.inr ⟨i, c⟩) => L (Sum.inl (i, c.out)) (StdSimplex.single 1)

/-- Assemble the characteristic maps from lifted triangles and their geometric incidence equations.
Source: Hatcher, Algebraic Topology, §2.1; `hg8_DeltaMap`.
The incidence equations are explicit inputs; this constructor does not construct geometric lifts. -/
def liftedDeltaMap {G T : Type} [Group G] [TopologicalSpace T] {r : ℕ}
    (hr : 0 < r) (g : Fin r → G)
    (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), T))
    (hfaces : ∀ τ, hg5_face (L τ) 0 = liftedEdge L (hg2_face0 g τ) ∧
      hg5_face (L τ) 1 = liftedEdge L (hg2_face1 τ) ∧
      hg5_face (L τ) 2 = liftedEdge L (hg2_face2 τ))
    (hends : ∀ ε, liftedEdge L ε 0 = liftedVert hr g L (hg2_src g ε) ∧
      liftedEdge L ε 1 = liftedVert hr g L (hg2_tgt g ε)) : hg8_DeltaMap g T :=
  ⟨L, liftedEdge L, liftedVert hr g L, hfaces, hends⟩

/-- At thirteen punctures the edges are exactly the existing ones.
Source: the definitions of `liftedEdge` and `hg5_liftEdge`. -/
theorem liftedEdge_thirteen {G T : Type} [TopologicalSpace T]
    (L : hg2_Tri G 13 → C(StdSimplex ℝ (Fin 3), T)) :
    liftedEdge L = hg5_liftEdge L := by
  funext ε
  rcases ε with ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ <;> rfl

/-- At thirteen punctures the vertices are exactly the existing ones.
Source: the definitions of `liftedVert` and `hg5_liftVert`. -/
theorem liftedVert_thirteen {G T : Type} [Group G] [TopologicalSpace T]
    (g : Fin 13 → G) (L : hg2_Tri G 13 → C(StdSimplex ℝ (Fin 3), T)) :
    liftedVert (by omega) g L = hg5_liftVert g L := by
  funext v
  rcases v with x | z | ⟨i, c⟩ <;> rfl

#print axioms liftedEdge
#print axioms liftedVert
#print axioms liftedDeltaMap
#print axioms liftedEdge_thirteen
#print axioms liftedVert_thirteen
end HodgeLean.Foundations.Program.G34Native
