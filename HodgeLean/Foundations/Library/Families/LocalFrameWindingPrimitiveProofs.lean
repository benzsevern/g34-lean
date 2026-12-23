module

public import HodgeLean.Foundations.Library.Families.LocalFrameWindingPrimitiveDefs
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogIncrementProduct

/-! # Proofs for the local frame winding overlap -/

public section

open CategoryTheory Convexity HodgeLean.Adapters
open HodgeLean.Foundations.LefschetzOneOne.StageTwo TopologicalSpace
open scoped Simplicial

namespace HodgeLean.Foundations.Library.Families

theorem localFrameWindingPrimitive_overlap_aux
    {J L X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(UnitAddTorus J, X)) (cover : Y → X) (lift : C((J → ℝ), Y))
    (deck : (J → ℤ) → L)
    (hcover : ∀ v : J → ℝ, cover (lift v) = p (fun j ↦ (v j : UnitAddCircle)))
    (f : L → Y → ℂ) {U V : Opens X}
    (frameU : C({y : Y // cover y ∈ U}, {z : ℂ // z ≠ 0}))
    (frameV : C({y : Y // cover y ∈ V}, {z : ℂ // z ≠ 0}))
    (transition : C(↑(U ⊓ V), {z : ℂ // z ≠ 0}))
    (factorZero : Y → ℂ) (hne : ∀ y, factorZero y ≠ 0)
    (hcocycle : ∀ y, factorZero y = factorZero y * factorZero y)
    (htransition : ∀ y (hy : cover y ∈ U ⊓ V),
      (transition ⟨cover y, hy⟩).val * (frameV ⟨y, hy.2⟩).val =
        factorZero y * (frameU ⟨y, hy.1⟩).val)
    (σ : C(StdSimplex ℝ (Fin 2), UnitAddTorus J))
    (hσ : ∀ s, p (σ s) ∈ U ⊓ V) :
    localFrameWindingPrimitive p cover lift deck hcover f frameU σ (fun s ↦ (hσ s).1) -
        localFrameWindingPrimitive p cover lift deck hcover f frameV σ (fun s ↦ (hσ s).2) =
      logarithmicSimplexValue transition
        ⟨fun s ↦ ⟨p (σ s), hσ s⟩, (p.continuous.comp σ.continuous).subtype_mk _⟩ := by
  have hzero (y : Y) : factorZero y = 1 :=
    mul_right_cancel₀ (hne y) ((hcocycle y).symm.trans (one_mul _).symm)
  let edge (j : J) : (TopCat.toSSet.obj (TopCat.of UnitAddCircle)) _⦋1⦌ :=
    ((TopCat.of UnitAddCircle).toSSetObjEquiv _).symm
      ((⟨fun t ↦ t j, continuous_apply j⟩ : C(UnitAddTorus J, UnitAddCircle)).comp σ)
  let normalized : C(StdSimplex ℝ (Fin 2), J → ℝ) :=
    ContinuousMap.pi fun j ↦
      ⟨fun s ↦ circleSimplexLift (edge j) s -
          (Int.floor (circleSimplexLift (edge j) (StdSimplex.single 0)) : ℝ),
        (circleSimplexLift (edge j)).continuous.sub continuous_const⟩
  have hbase (s : StdSimplex ℝ (Fin 2)) : cover (lift (normalized s)) = p (σ s) := by
    rw [hcover]
    apply congrArg p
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
    simpa only [edge, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk] using circleSimplexLift_spec (edge j) s
  have hmem (s : StdSimplex ℝ (Fin 2)) : cover (lift (normalized s)) ∈ U ⊓ V := by
    rw [hbase]
    exact hσ s
  let simplexU : C(StdSimplex ℝ (Fin 2), {y : Y // cover y ∈ U}) :=
    ⟨fun s ↦ ⟨lift (normalized s), (hmem s).1⟩,
      (lift.continuous.comp normalized.continuous).subtype_mk _⟩
  let simplexV : C(StdSimplex ℝ (Fin 2), {y : Y // cover y ∈ V}) :=
    ⟨fun s ↦ ⟨lift (normalized s), (hmem s).2⟩,
      (lift.continuous.comp normalized.continuous).subtype_mk _⟩
  let simplexOverlap : C(StdSimplex ℝ (Fin 2), ↑(U ⊓ V)) :=
    ⟨fun s ↦ ⟨p (σ s), hσ s⟩, (p.continuous.comp σ.continuous).subtype_mk _⟩
  let param := toContinuousMap StdSimplex.homeomorphI.symm
  let pathU := frameU.comp (simplexU.comp param)
  let pathV := frameV.comp (simplexV.comp param)
  let pathTransition := transition.comp (simplexOverlap.comp param)
  have hproduct : pathU = puncturedPathProduct pathTransition pathV := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    let s := param t
    let y : Y := lift (normalized s)
    have hp : (⟨cover y, hmem s⟩ : ↑(U ⊓ V)) = ⟨p (σ s), hσ s⟩ :=
      Subtype.ext (hbase s)
    have heq := htransition y (hmem s)
    rw [hp, hzero y, one_mul] at heq
    exact heq.symm
  let terminal (j : J) : ℝ := Int.fract (circleSimplexLift (edge j) (StdSimplex.single 1))
  let correction :=
    rationalComplexRetraction (f (deck (fun j ↦ circleWinding (edge j))) (lift terminal))
  unfold localFrameWindingPrimitive logarithmicSimplexValue
  change (rationalLogIncrement pathU - correction) -
    (rationalLogIncrement pathV - correction) = rationalLogIncrement pathTransition
  rw [hproduct, rationalLogIncrement_product]
  abel

#print axioms localFrameWindingPrimitive_overlap_aux

end HodgeLean.Foundations.Library.Families
