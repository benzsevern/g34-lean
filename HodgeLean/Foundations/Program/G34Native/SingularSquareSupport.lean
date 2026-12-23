module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareRelativeCycle

@[expose] public section

/-! # Support of the actual square chains -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Mapping a square maps both of its ordered singular triangles.
Source: Hatcher, Algebraic Topology, §2.1, functoriality of singular chains. -/
theorem singularSquareChain_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (H : C(unitInterval × unitInterval, X)) :
    hg8_chainMap f 2 (singularSquareChain H) = singularSquareChain (f.comp H) := by
  simp only [singularSquareChain, map_add, Simplicial.chainOfSimplex_map]
  rfl

/-- A square carried by a subspace vanishes in its relative chain quotient.
Source: Hatcher, Algebraic Topology, §2.1, relative singular chains. -/
theorem singularSquare_relative_projection_zero {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) (A : Set X)
    (hH : ∀ a, H a ∈ A) :
    ((relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of X) A)).f 2).hom
      (singularSquareChain H) = 0 := by
  let H' : C(unitInterval × unitInterval, A) :=
    ⟨fun a ↦ ⟨H a, hH a⟩, H.continuous.subtype_mk _⟩
  let j : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : j.comp H' = H := rfl
  rw [← he, ← singularSquareChain_map]
  exact congrArg (fun f ↦ (f.f 2).hom (singularSquareChain H'))
    (subspaceChainMap_relativeChainProjection ℤ
      (TopPair.ofSubset (X := TopCat.of X) A))

/-- A singular triangle carried by a subspace has zero relative projection.
Source: Hatcher, Algebraic Topology, §2.1, relative singular chains. -/
theorem singularTriangle_relative_projection_zero {X : Type} [TopologicalSpace X]
    (σ : C(StdSimplex ℝ (Fin 3), X)) (A : Set X) (hσ : ∀ a, σ a ∈ A) :
    ((relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of X) A)).f 2).hom
      (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ)) = 0 := by
  let σ' : C(StdSimplex ℝ (Fin 3), A) :=
    ⟨fun a ↦ ⟨σ a, hσ a⟩, σ.continuous.subtype_mk _⟩
  have he : hg8_chainMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) 2
      (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ')) =
      Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ) := by
    rw [Simplicial.chainOfSimplex_map]
    rfl
  exact (congrArg
      ((relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of X) A)).f 2).hom
      he.symm).trans
    (congrArg (fun f ↦ (f.f 2).hom (Simplicial.chainOfSimplex ℤ (b3Rest2_triSimplex σ')))
      (subspaceChainMap_relativeChainProjection ℤ
        (TopPair.ofSubset (X := TopCat.of X) A)))

end HodgeLean.Foundations.Program.G34Native
