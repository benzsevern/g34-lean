module

public import HodgeLean.Foundations.Program.G34Native.CircleWindingDisplacement

@[expose] public section

/-! # The integral circle winding cocycle at a specified branch cut -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Convexity AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
open scoped Simplicial
namespace HodgeLean.Foundations.Program.G34Native

variable {X : Type} [TopologicalSpace X]

def circleWindingValue (f : C(X, UnitAddCircle)) (cut : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1))) : ℤ :=
  ⌊circleWindingDisplacement f cut σ⌋

/-- The integer winding value is exactly the corrected lifted displacement. -/
theorem circleWindingValue_cast (f : C(X, UnitAddCircle)) (cut : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1))) :
    (circleWindingValue f cut σ : ℝ) = circleWindingDisplacement f cut σ := by
  obtain ⟨n, hn⟩ := circleWindingDisplacement_integral f cut σ
  simp only [circleWindingValue, hn, Int.floor_intCast]

/-- Face winding values can be computed from one common lift of the triangle. -/
theorem circleWindingValue_face_cast
    (f : C(X, UnitAddCircle)) (cut : ℝ)
    (τ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 2)))
    (H : C(StdSimplex ℝ (Fin 3), ℝ))
    (hH : ∀ s, unitCircleProjection (H s) = f ((TopCat.of X).toSSetObjEquiv _ τ s))
    (k : Fin 3) :
    (circleWindingValue f cut ((TopCat.toSSet.obj (TopCat.of X)).δ k τ) : ℝ) =
      H (StdSimplex.single (k.succAbove 1)) - H (StdSimplex.single (k.succAbove 0)) -
        circleBranch cut (f ((TopCat.of X).toSSetObjEquiv _ τ
          (StdSimplex.single (k.succAbove 1)))) +
        circleBranch cut (f ((TopCat.of X).toSSetObjEquiv _ τ
          (StdSimplex.single (k.succAbove 0)))) := by
  let e : C(StdSimplex ℝ (Fin 2), StdSimplex ℝ (Fin 3)) :=
    ⟨StdSimplex.map k.succAbove, StdSimplex.continuous_map (R := ℝ) k.succAbove⟩
  have he : ∀ s, unitCircleProjection ((H.comp e) s) =
      f ((TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).δ k τ) s) := by
    intro s
    simp only [ContinuousMap.comp_apply, hH]
    rfl
  rw [circleWindingValue_cast, circleWindingDisplacement_eq f cut _ (H.comp e) he]
  change H (StdSimplex.map k.succAbove (StdSimplex.single 1)) -
      H (StdSimplex.map k.succAbove (StdSimplex.single 0)) -
        circleBranch cut (f ((TopCat.of X).toSSetObjEquiv _ τ
          (StdSimplex.map k.succAbove (StdSimplex.single 1)))) +
        circleBranch cut (f ((TopCat.of X).toSSetObjEquiv _ τ
          (StdSimplex.map k.succAbove (StdSimplex.single 0)))) = _
  rw [StdSimplex.map_single, StdSimplex.map_single]

/-- The integral winding values satisfy the alternating triangle relation. -/
theorem circleWindingValue_triangle
    (f : C(X, UnitAddCircle)) (cut : ℝ)
    (τ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 2))) :
    circleWindingValue f cut ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) -
      circleWindingValue f cut ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) +
      circleWindingValue f cut ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) = 0 := by
  obtain ⟨H, hH⟩ := b3Rest2_exists_lift unitCircleProjection unitCircleProjection_cover
    f f.continuous ((TopCat.of X).toSSetObjEquiv _ τ)
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [circleWindingValue_face_cast f cut τ H hH 0,
    circleWindingValue_face_cast f cut τ H hH 1,
    circleWindingValue_face_cast f cut τ H hH 2]
  have h10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have h00 : (0 : Fin 3).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 3).succAbove 1 = 2 := rfl
  rw [h10, h11, h20, h21, h00, h01]
  ring

/-- The integral winding cocycle for a circle-valued map and a fixed branch cut.
Source: Hatcher, Algebraic Topology, §3.1, the generator of integral circle cohomology. -/
def circleWindingCocycle (f : C(X, UnitAddCircle)) (cut : ℝ) :
    Simplicial.Cocycle ℤ (TopCat.toSSet.obj (TopCat.of X)) 1 :=
  ⟨simplexCochain ℤ _ 1 (circleWindingValue f cut), by
    refine LinearMap.mem_ker.mpr (cochain_ext_simplex_b3Rest2 _ _ fun τ ↦ ?_)
    rw [Simplicial.coboundary_chainOfSimplex, LinearMap.zero_apply]
    simpa [Fin.sum_univ_succ, spec_simplexCochain_chainOfSimplex_aux,
      sub_eq_add_neg, add_assoc] using circleWindingValue_triangle f cut τ⟩

@[simp]
theorem circleWindingCocycle_apply
    (f : C(X, UnitAddCircle)) (cut : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk 1))) :
    (circleWindingCocycle f cut).1 (Simplicial.chainOfSimplex ℤ σ) =
      circleWindingValue f cut σ :=
  spec_simplexCochain_chainOfSimplex_aux ℤ _ 1 _ σ

end HodgeLean.Foundations.Program.G34Native
