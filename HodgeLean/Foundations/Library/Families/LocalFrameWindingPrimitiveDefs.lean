module

public import HodgeLean.Foundations.Library.Singular.CircleSimplexLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicSimplexValue

/-! # The edge value of a frame on a pulled-back torus open -/

@[expose] public section

open CategoryTheory Convexity HodgeLean.Adapters
open HodgeLean.Foundations.LefschetzOneOne.StageTwo
open TopologicalSpace
open scoped Simplicial

namespace HodgeLean.Foundations.Library.Families

/-- On a singular edge in the pulled-back open, take the rational logarithmic increment
of the frame at the lift normalized at the initial vertex. Subtract the rationalized
factor logarithm for the winding vector, evaluated at the fractional terminal lift.
Source: Hatcher, *Algebraic Topology* (2002), §1.1, proof of Theorem 1.7 for circle lifts;
the normalization and logarithmic correction use the displayed endpoint floors. -/
noncomputable def localFrameWindingPrimitive
    {J L X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(UnitAddTorus J, X)) (cover : Y → X) (lift : C((J → ℝ), Y))
    (deck : (J → ℤ) → L)
    (hcover : ∀ v : J → ℝ, cover (lift v) = p (fun j ↦ (v j : UnitAddCircle)))
    (f : L → Y → ℂ) {U : Opens X}
    (frame : C({y : Y // cover y ∈ U}, {z : ℂ // z ≠ 0}))
    (σ : C(StdSimplex ℝ (Fin 2), UnitAddTorus J)) (hσ : ∀ s, p (σ s) ∈ U) : ℚ := by
  let edge (j : J) : (TopCat.toSSet.obj (TopCat.of UnitAddCircle)) _⦋1⦌ :=
    ((TopCat.of UnitAddCircle).toSSetObjEquiv _).symm
      ((⟨fun t ↦ t j, continuous_apply j⟩ : C(UnitAddTorus J, UnitAddCircle)).comp σ)
  let normalized : C(StdSimplex ℝ (Fin 2), J → ℝ) :=
    ContinuousMap.pi fun j ↦
      ⟨fun s ↦ circleSimplexLift (edge j) s -
          (Int.floor (circleSimplexLift (edge j) (StdSimplex.single 0)) : ℝ),
        (circleSimplexLift (edge j)).continuous.sub continuous_const⟩
  have hmem (s : StdSimplex ℝ (Fin 2)) : cover (lift (normalized s)) ∈ U := by
    have hproj (j : J) (t : StdSimplex ℝ (Fin 2)) :
        (circleSimplexLift (edge j) t : UnitAddCircle) = σ t j := by
      simpa only [edge, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk] using
        circleSimplexLift_spec (edge j) t
    have hquot : (fun j ↦ (normalized s j : UnitAddCircle)) = σ s := by
      funext j
      change ((circleSimplexLift (edge j) s -
        (Int.floor (circleSimplexLift (edge j) (StdSimplex.single 0)) : ℝ) : ℝ) :
          UnitAddCircle) = σ s j
      have hfloor :
          ((Int.floor (circleSimplexLift (edge j) (StdSimplex.single 0)) : ℝ) :
            UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
          ⟨Int.floor (circleSimplexLift (edge j) (StdSimplex.single 0)), by simp⟩
      rw [AddCircle.coe_sub, hfloor, sub_zero]
      exact hproj j s
    rw [hcover, hquot]
    exact hσ s
  let lifted : C(StdSimplex ℝ (Fin 2), {y : Y // cover y ∈ U}) :=
    ⟨fun s ↦ ⟨lift (normalized s), hmem s⟩,
      (lift.continuous.comp normalized.continuous).subtype_mk _⟩
  let terminal (j : J) : ℝ := Int.fract (circleSimplexLift (edge j) (StdSimplex.single 1))
  exact logarithmicSimplexValue frame lifted -
    rationalComplexRetraction (f (deck (fun j ↦ circleWinding (edge j))) (lift terminal))

#print axioms localFrameWindingPrimitive

end HodgeLean.Foundations.Library.Families
