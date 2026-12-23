module

public import HodgeLean.Foundations.Program.G34Native.BranchedTriangleDeck
public import HodgeLean.Foundations.Program.G34Native.PullbackCoverCells

@[expose] public section

/-! # Actual lifted triangle cells at arbitrary puncture count -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Pull back embedded base triangles along a retained branched cover. Only the base
triangulation is supplied: all lifted triangles, their attachment contract and their deck
translates are constructed. The skeleton is the literal inverse image of the base skeleton.
Source: Hatcher, Algebraic Topology, §§1.3, 2.2; `triangle_lift_existsUnique` and
`cells_of_base_lifts`. -/
theorem GaloisCurveCover.triangle_cells_exists {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) {J : Type}
    (β : J → C(StdSimplex ℝ (Fin 3), OnePoint ℂ))
    {A : Set (OnePoint ℂ)} (hc : hg8_Cells A hg8_bd β)
    (hbranch : Set.range D.branch ⊆ A)
    (hmem : ∀ j a, a ∈ hg5_P → β j a ∉ Set.range D.branch)
    (ux : D.puncturedSurface)
    (hβ0 : ∀ j, β j (StdSimplex.single 0) = D.map ux) :
    ∃ L : J × G → C(StdSimplex ℝ (Fin 3), D.C),
      hg8_Cells (D.map ⁻¹' A) hg8_bd L ∧
      (∀ j h a, D.map (L (j, h) a) = β j a) ∧
      (∀ j h, L (j, h) (StdSimplex.single 0) = h • (ux : D.C)) ∧
      ∀ k j h a, L (j, k * h) a = k • L (j, h) a := by
  let σ : J → C(StdSimplex ℝ (Fin 3), D.C) :=
    fun j => D.triangleLift (β j) (hmem j) ux (hβ0 j)
  refine ⟨D.deckCells σ, D.cells_of_base_lifts hc hbranch σ
    (fun j => (D.triangleLift_spec (β j) (hmem j) ux (hβ0 j)).1), ?_, ?_, ?_⟩
  · intro j h a
    exact (D.galois.1 h _).trans ((D.triangleLift_spec (β j) (hmem j) ux (hβ0 j)).1 a)
  · intro j h
    change h • σ j (StdSimplex.single 0) = h • (ux : D.C)
    rw [(D.triangleLift_spec (β j) (hmem j) ux (hβ0 j)).2]
  · intro k j h a
    exact mul_smul k h (σ j a)

#print axioms GaloisCurveCover.triangle_cells_exists
end HodgeLean.Foundations.Program.G34Native
