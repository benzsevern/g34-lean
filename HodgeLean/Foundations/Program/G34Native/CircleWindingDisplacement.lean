module

public import HodgeLean.Foundations.Program.CurveJacobianRest2Integ
public import Mathlib.Topology.Covering.AddCircle

@[expose] public section

/-! # Integral winding displacements with a fixed circle branch -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Convexity AddSubgroup
open scoped Simplicial
namespace HodgeLean.Foundations.Program.G34Native

def unitCircleProjection : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (zmultiples (1 : ℝ))

theorem unitCircleProjection_cover :
    IsCoveringMap unitCircleProjection ∧ Function.Surjective unitCircleProjection :=
  ⟨AddCircle.isCoveringMap_coe 1, QuotientAddGroup.mk_surjective⟩

/-- The representative in the half-open interval starting at the specified cut. -/
def circleBranch (cut : ℝ) (z : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) cut z).val

@[simp]
theorem circleBranch_projection (cut : ℝ) (z : UnitAddCircle) :
    unitCircleProjection (circleBranch cut z) = z := AddCircle.coe_equivIco

variable {X : Type} [TopologicalSpace X]

/-- The lifted displacement after correcting both endpoints to the same branch.
Source: Hatcher, Algebraic Topology, §§1.3, 3.1, winding and the integral circle cocycle. -/
def circleWindingDisplacement (f : C(X, UnitAddCircle)) (cut : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1))) : ℝ :=
  let S := (TopCat.of X).toSSetObjEquiv _ σ
  let H := (b3Rest2_exists_lift unitCircleProjection unitCircleProjection_cover
    f f.continuous S).choose
  H (StdSimplex.single 1) - H (StdSimplex.single 0) -
    circleBranch cut (f (S (StdSimplex.single 1))) +
    circleBranch cut (f (S (StdSimplex.single 0)))

/-- The winding displacement may be computed using any continuous lift. -/
theorem circleWindingDisplacement_eq
    (f : C(X, UnitAddCircle)) (cut : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1)))
    (H : C(StdSimplex ℝ (Fin 2), ℝ))
    (hH : ∀ s, unitCircleProjection (H s) = f ((TopCat.of X).toSSetObjEquiv _ σ s)) :
    circleWindingDisplacement f cut σ =
      H (StdSimplex.single 1) - H (StdSimplex.single 0) -
        circleBranch cut (f ((TopCat.of X).toSSetObjEquiv _ σ (StdSimplex.single 1))) +
        circleBranch cut (f ((TopCat.of X).toSSetObjEquiv _ σ (StdSimplex.single 0))) := by
  let S := (TopCat.of X).toSSetObjEquiv _ σ
  let L := (b3Rest2_exists_lift unitCircleProjection unitCircleProjection_cover
    f f.continuous S).choose
  have hL := (b3Rest2_exists_lift unitCircleProjection unitCircleProjection_cover
    f f.continuous S).choose_spec
  have he := b3Rest2_lift_sub_const unitCircleProjection unitCircleProjection_cover
    f f.continuous S L H hL hH (StdSimplex.single 0) (StdSimplex.single 1)
  change L (StdSimplex.single 1) - L (StdSimplex.single 0) - _ + _ = _
  rw [← he]

/-- Correcting the endpoints by a common circle branch gives an integer
winding displacement, with no rational rescaling. -/
theorem circleWindingDisplacement_integral
    (f : C(X, UnitAddCircle)) (cut : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1))) :
    ∃ n : ℤ, circleWindingDisplacement f cut σ = (n : ℝ) := by
  let S := (TopCat.of X).toSSetObjEquiv _ σ
  obtain ⟨H, hH⟩ := b3Rest2_exists_lift unitCircleProjection unitCircleProjection_cover
    f f.continuous S
  rw [circleWindingDisplacement_eq f cut σ H hH]
  let D := H (StdSimplex.single 1) - H (StdSimplex.single 0) -
    circleBranch cut (f (S (StdSimplex.single 1))) +
    circleBranch cut (f (S (StdSimplex.single 0)))
  have hD : unitCircleProjection D = 0 := by
    dsimp only [D]
    rw [map_add, map_sub, map_sub, hH, hH, circleBranch_projection, circleBranch_projection]
    abel
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hD
  refine ⟨n, ?_⟩
  simpa only [zsmul_eq_mul, mul_one] using hn.symm

end HodgeLean.Foundations.Program.G34Native
