module

public import HodgeLean.Foundations.Library.Hilbert.RegularitySteps

@[expose] public section

/-! # The carrier quotient used in the native hyperplane restriction

Checked: if every grade lies in the image of the equation on the ambient
carrier, the native restriction is zero. A regular-equation hypothesis on the
coordinate quotient is therefore necessary when using this object in ideal
sheaf arguments.
-/
noncomputable section
open ProjSpaceCech MvPolynomial
open scoped Pointwise
namespace HodgeLean.Foundations.Library.Hilbert

/-- If all graded numerators vanish, every native section and cohomology class
vanishes, independently of the unused ambient carrier. -/
theorem native_H_subsingleton_of_grades_zero {n : ℕ} (D : GradedModule ℂ n)
    (hzero : ∀ d a, a ∈ D.grade d → a = 0) (i : ℕ) :
    Subsingleton (GradedModule.H D i) := by
  have hs : ∀ S, Subsingleton (GradedModule.sec D S) := by
    intro S
    constructor
    rintro ⟨x⟩ ⟨y⟩
    apply (GradedModule.sec_mk_eq D S).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    rw [hzero _ _ x.hnum, hzero _ _ y.hnum, map_zero, map_zero]
  haveI : ∀ S, Subsingleton (GradedModule.sec D S) := hs
  haveI : Subsingleton (GradedModule.cochain D i) := inferInstance
  cases i with
  | zero => exact inferInstanceAs (Subsingleton ↥(LinearMap.ker (GradedModule.d D 0)))
  | succ j =>
    exact ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
      congrArg _ (Subtype.ext (Subsingleton.elim a.1 b.1))⟩

/-- The native linear restriction is zero if every grade is already killed by
the quotient of the ambient carrier. This uses no regularity assumption. -/
theorem linearHyperplane_H_subsingleton_of_grade_le_range {n : ℕ}
    (D : GradedModule ℂ n) (v : Fin (n + 1) → ℂ)
    (hgrade : ∀ d, D.grade d ≤ LinearMap.range (linearEquationOperator D v))
    (t : ℤ) (i : ℕ) :
    Subsingleton (GradedModule.H ((linearHyperplane D v).shift t) i) := by
  apply native_H_subsingleton_of_grades_zero
  intro d a ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hgrade _ hb)

theorem linearEquationOperator_single {n : ℕ} (D : GradedModule ℂ n)
    (j : Fin (n + 1)) : linearEquationOperator D (Pi.single j 1) = D.xMul j := by
  classical
  unfold linearEquationOperator
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj, zero_smul]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- An ideal contained in the coordinate equation restricts to zero in the
ambient-carrier quotient, even when its true sheaf restriction is nonzero. -/
theorem ideal_linearHyperplane_zero_of_le_coordinate (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (j : Fin (n + 1))
    (hI : I ≤ Ideal.span {X j}) (t : ℤ) (i : ℕ) :
    Subsingleton (GradedModule.H
      ((linearHyperplane (idealCechModule n I) (Pi.single j 1)).shift t) i) := by
  apply linearHyperplane_H_subsingleton_of_grade_le_range
  intro d a ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hI ha.2)
  refine ⟨b, ?_⟩
  rw [linearEquationOperator_single]
  change X j * b = a
  exact (mul_comm (X j : MvPolynomial (Fin (n + 1)) ℂ) b).trans hb

/-- The seven-degree rational parametrization has four independent linear
monomials and nine independent quadratic monomials. -/
theorem rational_septic_monomial_counts :
    ({0, 1, 6, 7} : Finset ℕ).card = 4 ∧
      (({0, 1, 6, 7} : Finset ℕ) + {0, 1, 6, 7}).card = 9 := by
  decide

/-- Checked: the coordinate equation on its own ideal has no homogeneous
preimage property on the ambient carrier: X₀ belongs to degree one of (X₀),
but its preimage 1 does not belong to degree zero. This is the exactness failure
excluded by the amended regular-equation hypothesis. -/
theorem coordinate_ideal_homogeneous_preimage_failure :
    let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 0}
    let D := idealCechModule 1 I
    linearEquationOperator D (Pi.single 0 1) (1 : MvPolynomial (Fin 2) ℂ) ∈ D.grade (0 + 1) ∧
      (1 : MvPolynomial (Fin 2) ℂ) ∉ D.grade 0 := by
  dsimp only
  constructor
  · rw [linearEquationOperator_single]
    change (X 0 : MvPolynomial (Fin 2) ℂ) * 1 ∈
      (idealCechModule 1 (Ideal.span {X 0})).grade (1 : ℤ)
    rw [mul_one]
    change (X 0 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 ∧
      (X 0 : MvPolynomial (Fin 2) ℂ) ∈ Ideal.span {X 0}
    exact ⟨isHomogeneous_X ℂ 0, Ideal.subset_span (Set.mem_singleton _)⟩
  · intro h
    have hI : (1 : MvPolynomial (Fin 2) ℂ) ∈ Ideal.span {X 0} := h.2
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hI
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))) hq
    simpa only [map_mul, eval_X, zero_mul, map_one, zero_ne_one, one_ne_zero] using he

#print axioms coordinate_ideal_homogeneous_preimage_failure

#print axioms native_H_subsingleton_of_grades_zero
#print axioms linearHyperplane_H_subsingleton_of_grade_le_range
#print axioms linearEquationOperator_single
#print axioms ideal_linearHyperplane_zero_of_le_coordinate
#print axioms rational_septic_monomial_counts
end HodgeLean.Foundations.Library.Hilbert
