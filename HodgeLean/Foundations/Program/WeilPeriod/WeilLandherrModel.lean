module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilLandherrBalanced
public import HodgeLean.Foundations.Program.WeilPeriod.WeilHermitianModel

@[expose] public section

/-! Balanced Landherr isometries to the shared rational model. -/
noncomputable section
open HodgeLean.Foundations.HermitianForm HodgeLean.Foundations.HermitianClass
namespace HodgeLean.Foundations.Program

/-- The balanced model has the specified determinant class before clearing denominators.
Source: van Geemen, LNM 1594, §5.4. -/
theorem weil_model_det_class (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ)) :
    detClass (diagForm (a := -3) (b := 0) (weil_model_diagonal m q))
      (diagForm_isSymm _) (diagForm_nondegenerate (weil_model_diagonal_ne m q hq)) =
      (((-1 : ℚˣ) ^ (m + 1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) := by
  rw [detClass_diagForm (weil_model_diagonal_ne m q hq)]
  congr 1
  apply Units.ext
  change (∏ i, weil_model_diagonal m q i) = (-1 : ℚ) ^ (m + 1) * (q : ℚ)
  rw [← gramDetℚ_diagForm, weil_model_determinant]

/-- A balanced Hermitian space with the model invariants has a rational quadratic-linear marking.
Source: Landherr, Abh. Math. Sem. Hamburg 11 (1936), 245–248;
van Geemen, LNM 1594, §5.4; Scharlau, Chapter 10, Theorem 6.9. -/
theorem weil_landherr_model (m : ℕ) (q : ℚˣ) (hq : 0 < (q : ℚ))
    (W : Type*) [AddCommGroup W] [Module (QuadraticAlgebra ℚ (-3) 0) W] [Module ℚ W]
    [IsScalarTower ℚ (QuadraticAlgebra ℚ (-3) 0) W]
    [FiniteDimensional ℚ W] [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) W]
    (h : W →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hh : h.IsSymm) (hn : h.Nondegenerate)
    (hr : Module.finrank (QuadraticAlgebra ℚ (-3) 0) W = 2 * (m + 1))
    (hs : hermSignature h = (m + 1, m + 1))
    (hd : detClass h hh hn =
      (((-1 : ℚˣ) ^ (m + 1) * q : ℚˣ) :
        ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0))) :
    ∃ e : W ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
      (Fin (m + 1) ⊕ Fin (m + 1) → QuadraticAlgebra ℚ (-3) 0),
      ∀ x y, diagForm (weil_model_diagonal m q) (e x) (e y) = h x y := by
  apply weil_landherr_balanced m W _ h hh hn _
    (diagForm_isSymm _) (diagForm_nondegenerate (weil_model_diagonal_ne m q hq)) hr
  · simp [two_mul]
  · exact hs
  · exact weil_model_signature m q hq
  · exact hd.trans (weil_model_det_class m q hq).symm

#print axioms weil_model_det_class
#print axioms weil_landherr_model
end HodgeLean.Foundations.Program
