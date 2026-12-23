module

public import HodgeLean.Foundations.Program.G34Native.CircleWindingCocycle

@[expose] public section

/-! # Winding cocycle evaluations on actual continuous paths -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Convexity AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

/-- The winding cocycle of a path is its lift displacement corrected by the
same branch values at its endpoints. -/
theorem circleWindingCocycle_path
    {X : Type} [TopologicalSpace X] (f : C(X, UnitAddCircle)) (cut : ℝ)
    (g : C(unitInterval, X)) (H : C(unitInterval, ℝ))
    (hH : ∀ t, unitCircleProjection (H t) = f (g t)) :
    ((circleWindingCocycle f cut).1
        (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex g)) : ℝ) =
      H 1 - H 0 - circleBranch cut (f (g 1)) + circleBranch cut (f (g 0)) := by
  let J : C(StdSimplex ℝ (Fin 2), ℝ) :=
    H.comp ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩
  have hJ : ∀ s, unitCircleProjection (J s) =
      f ((TopCat.of X).toSSetObjEquiv _ (b3Rest2_pathSimplex g) s) := by
    intro s
    simp only [J, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hH]
    rfl
  rw [circleWindingCocycle_apply, circleWindingValue_cast,
    circleWindingDisplacement_eq f cut _ J hJ]
  simp [J, b3Rest2_pathSimplex]

/-- On a loop the endpoint branch corrections cancel, leaving the displacement
of any continuous real lift.
Source: Hatcher, Algebraic Topology, §1.3, circle covering lifts. -/
theorem circleWindingCocycle_loop
    {X : Type} [TopologicalSpace X] (f : C(X, UnitAddCircle)) (cut : ℝ)
    (p : C(UnitAddCircle, X)) (H : C(unitInterval, ℝ))
    (hH : ∀ t, unitCircleProjection (H t) = f (p ((t : ℝ) : UnitAddCircle))) :
    ((circleWindingCocycle f cut).1 (loopCycle ℤ p).1 : ℝ) = H 1 - H 0 := by
  let g := simplexPath (loopSimplex p)
  have hg (t : unitInterval) : g t = p ((t : ℝ) : UnitAddCircle) := by
    simp [g, spec_simplexPath_loopSimplex_aux]
  have hh : ∀ t, unitCircleProjection (H t) = f (g t) := by
    intro t
    rw [hg]
    exact hH t
  have he := circleWindingCocycle_path f cut g H hh
  rw [show b3Rest2_pathSimplex g = loopSimplex p from
    b3Rest2_pathSimplex_simplexPath _] at he
  change ((circleWindingCocycle f cut).1
    (Simplicial.chainOfSimplex ℤ (loopSimplex p)) : ℝ) = _
  rw [he, hg, hg]
  simp [AddCircle.coe_period]

end HodgeLean.Foundations.Program.G34Native
