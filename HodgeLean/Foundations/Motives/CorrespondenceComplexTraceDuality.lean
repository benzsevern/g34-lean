module

public import HodgeLean.Foundations.Motives.CorrespondenceGradedTraceDuality
public import HodgeLean.Foundations.Motives.CorrespondenceComplexifiedTrace
public import HodgeLean.RealDefs.CupFiltered
public import Mathlib.LinearAlgebra.Dual.BaseChange

@[expose] public section

/-! # Actual complex trace duality in arbitrary complementary degrees
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Extending the actual rational trace duality gives complex duality with the
retained complexified cup and trace, in their original order.
Source: Hatcher, Algebraic Topology, Theorem 3.30; Mathlib,
`IsBaseChange.toDualBaseChange` and `IsBaseChange.toDualBaseChange_tmul`. -/
theorem exists_complex_trace_duality (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n i j : ℕ) (hX : TopologicalSpace.dim X.left = n) (hij : i + j = 2 * n) :
    ∃ E : (ℂ ⊗[ℚ] HQ X i) ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℚ] HQ X j),
      ∀ (a : ℂ ⊗[ℚ] HQ X i) (b : ℂ ⊗[ℚ] HQ X j),
        E a b = complexifiedTrace X n ((cupProductOf X).cupC hij a b) := by
  obtain ⟨E₀, hE₀⟩ := exists_graded_trace_duality X n i j hX hij
  letI : FiniteDimensional ℚ (HQ X j) := (finbetti_finiteBetti X).finite j
  let D := (TensorProduct.isBaseChange ℚ (HQ X j) ℂ).toDualBaseChange
  have hD (z : ℂ) (φ : Module.Dual ℚ (HQ X j)) (t : ℂ) (b : HQ X j) :
      D (z ⊗ₜ[ℚ] φ) (t ⊗ₜ[ℚ] b) = z * t * (φ b : ℂ) := by
    have ht : t ⊗ₜ[ℚ] b = t • (TensorProduct.mk ℚ ℂ (HQ X j) 1 b) := by
      change t ⊗ₜ[ℚ] b = t • ((1 : ℂ) ⊗ₜ[ℚ] b)
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul]
    have he := IsBaseChange.toDualBaseChange_tmul
      (TensorProduct.isBaseChange ℚ (HQ X j) ℂ) z φ b
    change t • (D (z ⊗ₜ[ℚ] φ) (TensorProduct.mk ℚ ℂ (HQ X j) 1 b)) = _
    rw [he]
    change t * (z * (φ b : ℂ)) = z * t * (φ b : ℂ)
    ring
  let E := (E₀.baseChange ℚ ℂ _ _).trans D
  refine ⟨E, ?_⟩
  intro a b
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul z a =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul t b =>
      change D (z ⊗ₜ[ℚ] E₀ a) (t ⊗ₜ[ℚ] b) = _
      rw [hD, CupProduct.cupC_tmul, complexifiedTrace_tmul, hE₀ a b]

#print axioms exists_complex_trace_duality
end HodgeLean.Foundations.Motives
