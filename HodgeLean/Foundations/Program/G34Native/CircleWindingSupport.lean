module

public import HodgeLean.Foundations.Program.G34Native.CircleWindingCocycle
public import HodgeLean.Foundations.Program.G34Native.SingularCochainExtension

@[expose] public section

/-! # Vanishing of winding away from the chosen circle fibre -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Convexity AlgebraicTopology AlgebraicTopology.Singular
open scoped Simplicial
namespace HodgeLean.Foundations.Program.G34Native

/-- A simplex avoiding the branch cut has zero winding value: its continuous
branch is itself an admissible lift.
Source: Hatcher, Algebraic Topology, §§1.3, 3.1, the relative circle cocycle. -/
theorem circleWindingValue_zero_of_avoids
    {X : Type} [TopologicalSpace X] (f : C(X, UnitAddCircle)) (cut : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1)))
    (hσ : ∀ s, f ((TopCat.of X).toSSetObjEquiv _ σ s) ≠ (cut : UnitAddCircle)) :
    circleWindingValue f cut σ = 0 := by
  let S := (TopCat.of X).toSSetObjEquiv _ σ
  let H : C(StdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s ↦ circleBranch cut (f (S s)), by
      rw [continuous_iff_continuousAt]
      intro s
      have hb : ContinuousAt (circleBranch cut) (f (S s)) :=
        continuous_subtype_val.continuousAt.comp
          (AddCircle.continuousAt_equivIco (p := (1 : ℝ)) (a := cut) (hσ s))
      have hf : ContinuousAt (fun t ↦ f (S t)) s :=
        f.continuous.continuousAt.comp S.continuous.continuousAt
      exact ContinuousAt.comp (f := fun t ↦ f (S t)) hb hf⟩
  have hH : ∀ s, unitCircleProjection (H s) = f (S s) :=
    fun s ↦ circleBranch_projection cut _
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_zero, circleWindingValue_cast, circleWindingDisplacement_eq f cut σ H hH]
  change circleBranch cut (f (S (StdSimplex.single 1))) -
      circleBranch cut (f (S (StdSimplex.single 0))) -
        circleBranch cut (f (S (StdSimplex.single 1))) +
        circleBranch cut (f (S (StdSimplex.single 0))) = 0
  ring

/-- Pullback of the winding cocycle vanishes on every space mapped away from
its specified branch fibre.
Source: Hatcher, Algebraic Topology, §§1.3, 3.1, relative circle cochains. -/
theorem circleWindingCocycle_pullback_zero
    {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(X, UnitAddCircle)) (cut : ℝ) (g : C(A, X))
    (hg : ∀ a, f (g a) ≠ (cut : UnitAddCircle)) :
    (circleWindingCocycle f cut).1.comp (hg8_chainMap g 1) = 0 := by
  apply b6m_chainMap_ext _ 1 ℤ
  intro σ
  change (circleWindingCocycle f cut).1
    (hg8_chainMap g 1 (Simplicial.chainOfSimplex ℤ σ)) = 0
  rw [Simplicial.chainOfSimplex_map ℤ (TopCat.toSSet.map (TopCat.ofHom g)) σ,
    circleWindingCocycle_apply]
  apply circleWindingValue_zero_of_avoids
  intro s
  exact hg _

end HodgeLean.Foundations.Program.G34Native
