module

public import HodgeLean.Foundations.Library.Hilbert.GlobalEquations

@[expose] public section

/-! # Coordinate multiplication on equations and native global sections -/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- The degree-one coordinate operator between adjacent twists.
Source: Nitsure §2, multiplication of twisted sheaves by homogeneous coordinates. -/
def coordinateTwistHom {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) (j : Fin (n + 1)) :
    GradedModule.Hom (D.shift t) (D.shift (t + 1)) where
  toLinearMap := D.xMul j
  mem_grade d a ha := by
    change D.xMul j a ∈ D.grade (d + (t + 1))
    rw [← add_assoc]
    exact D.xMul_mem_grade j (d + t) a ha
  xMul_comm k := D.xMul_comm j k

/-- Coordinate multiplication on the actual homogeneous grades.
Source: Nitsure §2, homogeneous multiplication. -/
def gradeCoordinate {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) (j : Fin (n + 1)) :
    D.grade t →ₗ[ℂ] D.grade (t + 1) where
  toFun a := ⟨D.xMul j a.1, D.xMul_mem_grade j t a.1 a.2⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' c a := Subtype.ext (map_smul _ _ _)

/-- Coordinate multiplication on native global sections.
Source: Nitsure Lemma 2.1(a), the global-section multiplication map. -/
def globalCoordinate {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) (j : Fin (n + 1)) :
    GradedModule.H (D.shift t) 0 →ₗ[ℂ] GradedModule.H (D.shift (t + 1)) 0 :=
  GradedModule.Hom.HMap (coordinateTwistHom D t j) 0

/-- Checked: coordinate multiplication commutes with the canonical passage from
homogeneous elements to native global sections.
Source: Hartshorne II.5; Nitsure Lemma 2.1(a). -/
theorem globalCoordinate_gradeToGlobal {n : ℕ} (D : GradedModule ℂ n) (t : ℤ)
    (j : Fin (n + 1)) (a : D.grade t) :
    globalCoordinate D t j (gradeToGlobal D t a) =
      gradeToGlobal D (t + 1) (gradeCoordinate D t j a) := by
  apply Subtype.ext
  funext s
  rfl

/-- The sum of all coordinate multiplication maps on native global sections.
Source: Nitsure Lemma 2.1(a), multiplication by H⁰(O(1)). -/
def globalCoordinateSum {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) :
    (Fin (n + 1) → GradedModule.H (D.shift t) 0) →ₗ[ℂ]
      GradedModule.H (D.shift (t + 1)) 0 :=
  ∑ j, (globalCoordinate D t j).comp (LinearMap.proj j)

/-- Checked: surjectivity of the native global-section multiplication map gives
surjectivity of multiplication on saturated polynomial equations. This is the
comparison needed to apply the cohomological regularity lemma to ideal generation.
Source: Hartshorne II.5, saturated equations; Nitsure Lemma 2.1(a). -/
theorem equation_mul_of_global_surjective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (d : ℕ) (hn : 1 ≤ n)
    (hmul : Function.Surjective (globalCoordinateSum (idealCechModule n I) (d : ℤ))) :
    I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ (d + 1) ≤
      homogeneousSubmodule (Fin (n + 1)) ℂ 1 *
        (I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ d) := by
  intro a ha
  let D := idealCechModule n I
  have haD : a ∈ D.grade ((d : ℤ) + 1) := by
    change a ∈ (idealCechModule n I).grade ((d : ℤ) + 1)
    rw [show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by omega, idealCechModule_grade]
    exact ha
  obtain ⟨f, hf⟩ := hmul (gradeToGlobal D ((d : ℤ) + 1) ⟨a, haD⟩)
  let b := fun j => (saturated_gradeGlobalEquiv n I hsat (d : ℤ) hn).symm (f j)
  have hb : ∀ j, gradeToGlobal D (d : ℤ) (b j) = f j := by
    intro j
    exact (saturated_gradeGlobalEquiv n I hsat (d : ℤ) hn).apply_symm_apply (f j)
  have heq : (∑ j, gradeCoordinate D (d : ℤ) j (b j)) = ⟨a, haD⟩ := by
    apply (saturated_gradeToGlobal_bijective n I hsat ((d : ℤ) + 1) hn).1
    rw [map_sum]
    calc
      _ = ∑ j, globalCoordinate D (d : ℤ) j (gradeToGlobal D (d : ℤ) (b j)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (globalCoordinate_gradeToGlobal D (d : ℤ) j (b j)).symm
      _ = ∑ j, globalCoordinate D (d : ℤ) j (f j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hb j]
      _ = _ := by
        simpa only [globalCoordinateSum, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.proj_apply] using hf
  let p : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun j => (b j).1
  have heqa : (∑ j, X j * p j) = a := by
    have h := congrArg (fun z : D.grade ((d : ℤ) + 1) => z.1) heq
    simp only [Submodule.coe_sum] at h
    exact h
  rw [← heqa]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.mul_mem_mul (isHomogeneous_X ℂ j)
  exact Eq.mp (congrArg (fun K : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) =>
    p j ∈ K) (idealCechModule_grade n d I)) (b j).2

#print axioms coordinateTwistHom
#print axioms gradeCoordinate
#print axioms globalCoordinate
#print axioms globalCoordinate_gradeToGlobal
#print axioms globalCoordinateSum
#print axioms equation_mul_of_global_surjective

end HodgeLean.Foundations.Library.Hilbert
