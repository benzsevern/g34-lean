module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinal

@[expose] public section

/-! Existing vocabulary and independent nontriviality checks for the implication
from global G34 Theorem A to Theorem B. No additional definitions are needed. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

/-- Geometric curve input with positive dimension and nonzero rational first cohomology.
Source: Curves.E_dim and Curves.finrank_HQ_cubic. -/
example : TopologicalSpace.dim Curves.E.left = 1 ∧
    Module.finrank ℚ (HQ Curves.E 1) = 2 ∧
    Module.finrank ℚ (HQ Curves.E 1) ≠ 0 := by
  refine ⟨Curves.E_dim, ?_, ?_⟩
  · rw [Curves.finrank_HQ_cubic]; norm_num
  · rw [Curves.finrank_HQ_cubic]; norm_num

/-- The CM curve input exists and its cubic action moves a point.
Source: Silverman, The Arithmetic of Elliptic Curves, III.10.1; cp_exists_cm_curve. -/
example : ∃ (E : Over (Spec ↧ℂ)) (_ : GrpObj E) (_ : IsIntegral E.left)
    (ρ : E ⟶ E), Smooth E.hom ∧ IsProjective E.hom ∧
      TopologicalSpace.dim E.left = 1 ∧ IsMonHom ρ ∧
      𝟙 E * ρ * (ρ ≫ ρ) = 1 ∧ ρ ≠ 𝟙 E := by
  obtain ⟨E, G, hI, ρ, hS, hP, hd, hM, hρ, e, -, he⟩ := cp_exists_cm_curve
  refine ⟨E, G, hI, ρ, hS, hP, hd, hM, hρ, fun h => ?_⟩
  obtain ⟨P, hP⟩ := e.surjective (.some 2 3 cp_W_nonsingular_two_three)
  have hh := he P
  rw [h, Category.comp_id, hP] at hh
  have h' : cp_cubicAut (.some 2 3 cp_W_nonsingular_two_three) =
      .some (cp_zeta * 2) 3 _ := rfl
  rw [h', WeierstrassCurve.Affine.Point.some.injEq] at hh
  have hz : cp_zeta = 1 := by linear_combination -hh.1 / 2
  have ht := cp_zeta_sq_add
  rw [hz] at ht
  norm_num at ht


end HodgeLean.Foundations.Program
