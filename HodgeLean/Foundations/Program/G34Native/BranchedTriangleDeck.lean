module

public import HodgeLean.Foundations.Program.G34Native.BranchedCellLiftExistence

@[expose] public section

/-! # Normalized triangle lifts and their deck action -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The lift of an arbitrary base triangle through its specified unramified initial point.
Source: `GaloisCurveCover.triangle_lift_existsUnique`. -/
def GaloisCurveCover.triangleLift {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r)
    (β : C(StdSimplex ℝ (Fin 3), OnePoint ℂ))
    (hmem : ∀ a ∈ hg5_P, β a ∉ Set.range D.branch)
    (ux : D.puncturedSurface) (hβ0 : β (StdSimplex.single 0) = D.map ux) :
    C(StdSimplex ℝ (Fin 3), D.C) :=
  Classical.choose (D.triangle_lift_existsUnique β hmem ux hβ0)

/-- Projection and the initial value of the chosen lift refer to the same triangle.
Source: `GaloisCurveCover.triangle_lift_existsUnique`. -/
theorem GaloisCurveCover.triangleLift_spec {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r)
    (β : C(StdSimplex ℝ (Fin 3), OnePoint ℂ))
    (hmem : ∀ a ∈ hg5_P, β a ∉ Set.range D.branch)
    (ux : D.puncturedSurface) (hβ0 : β (StdSimplex.single 0) = D.map ux) :
    (∀ a, D.map (D.triangleLift β hmem ux hβ0 a) = β a) ∧
      D.triangleLift β hmem ux hβ0 (StdSimplex.single 0) = (ux : D.C) :=
  (Classical.choose_spec (D.triangle_lift_existsUnique β hmem ux hβ0)).1

/-- Changing the initial sheet by a deck transformation changes the entire lift by that
same transformation, including at its branch vertex.
Source: Hatcher, Algebraic Topology, §1.3, uniqueness of lifts;
`GaloisCurveCover.lift_unique_dense`. -/
theorem GaloisCurveCover.triangleLift_deck {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r)
    (β : C(StdSimplex ℝ (Fin 3), OnePoint ℂ))
    (hmem : ∀ a ∈ hg5_P, β a ∉ Set.range D.branch)
    (ux : D.puncturedSurface) (hβ0 : β (StdSimplex.single 0) = D.map ux) (h : G) :
    D.triangleLift β hmem (h • ux) (hβ0.trans (D.galois.1 h ux).symm) =
      (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
        (D.triangleLift β hmem ux hβ0) := by
  have hu := Classical.choose_spec (D.triangle_lift_existsUnique β hmem (h • ux)
    (hβ0.trans (D.galois.1 h ux).symm))
  apply Eq.symm
  apply hu.2
  constructor
  · intro a
    exact (D.galois.1 h _).trans ((D.triangleLift_spec β hmem ux hβ0).1 a)
  · change h • D.triangleLift β hmem ux hβ0 (StdSimplex.single 0) = h • (ux : D.C)
    rw [(D.triangleLift_spec β hmem ux hβ0).2]

#print axioms GaloisCurveCover.triangleLift
#print axioms GaloisCurveCover.triangleLift_spec
#print axioms GaloisCurveCover.triangleLift_deck
end HodgeLean.Foundations.Program.G34Native
