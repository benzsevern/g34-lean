module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionPlaneClass

@[expose] public section

/-! # Local triangle classes with a unique central fibre -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Only uniqueness of the central fibre is needed to map punctured simplex
pairs; the triangle may identify points elsewhere on its boundary.
Source: Hatcher, Algebraic Topology, §§2.1, 3.3. -/
def singularTriangleCenterPairMap {X : Type} [TopologicalSpace X]
    (σ : C(StdSimplex ℝ (Fin 3), X)) (b : StdSimplex ℝ (Fin 3))
    (hσ : ∀ a, σ a = σ b → a = b) :
    pointComplementPair b ⟶ pointComplementPair (σ b) :=
  TopPair.ofSubsetHom (TopCat.ofHom σ) (by
    intro a ha he
    exact ha (hσ a he))

/-- The boundary avoids an interior point with unique simplex preimage.
Source: Hatcher, Algebraic Topology, §2.1, relative simplex classes. -/
theorem singularTriangle_unique_center_cycle {X : Type} [TopologicalSpace X]
    (σ : C(StdSimplex ℝ (Fin 3), X)) (b : StdSimplex ℝ (Fin 3))
    (hb : ∀ i, 0 < b.weights i) (hσ : ∀ a, σ a = σ b → a = b) :
    (((relativeChainFunctor ℤ).obj (pointComplementPair (σ b))).sc 2).g.hom
      (((relativeChainProjection ℤ (pointComplementPair (σ b))).f 2).hom
        (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ))) = 0 := by
  apply hga_triangle_relative_cycle
  intro k t he
  have hi := hσ (StdSimplex.map k.succAbove (StdSimplex.homeomorphI.symm t)) he
  exact hga_triangle_face_ne_interior (ContinuousMap.id _) Function.injective_id b hb k t hi

end HodgeLean.Foundations.Program.G34Native
