module

public import HodgeLean.Foundations.Library.Hilbert.OrderedHyperplaneNormalization
public import HodgeLean.Foundations.Library.Hilbert.CechPivotFractions
public import HodgeLean.Foundations.Library.Hilbert.GradedCarrierTransport
public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateCohomology

@[expose] public section

/-! # Carrier and grade transport for the ordered hyperplane substitution -/
noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert
/-- Coordinate multiplication on a native ideal carrier is polynomial multiplication. -/
theorem nativeIdealCoordinate_apply {m : ℕ}
    (A : Ideal (MvPolynomial (Fin (m + 1)) ℂ)) (j : Fin (m + 1))
    (a : MvPolynomial (Fin (m + 1)) ℂ) :
    (idealCechModule m A).xMul j a = X j * a := rfl

/-- Coordinate multiplication descends literally to the ambient quotient. -/
theorem nativeHyperplaneCoordinate_mk {m : ℕ} (D : GradedModule ℂ m)
    (w : Fin (m + 1) → ℂ) (j : Fin (m + 1)) (a : D.M) :
    (linearHyperplane D w).xMul j (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (D.xMul j a) := rfl

variable {n : ℕ} (I : SaturatedIdeal (n + 1)) (v : Fin (n + 1 + 1) → ℂ)
  (k : Fin (n + 1 + 1)) (hk : v k ≠ 0)

/-- The substitution intertwines the literal equation multiplications. -/
theorem orderedEquation_operator (a : MvPolynomial (Fin (n + 1 + 1)) ℂ) :
    orderedEquationEquiv v k hk
      (linearEquationOperator (idealCechModule (n + 1)
        (orderedNormalizedIdeal I v k hk).ideal) (Pi.single 0 1) a) =
    linearEquationOperator (idealCechModule (n + 1) I.ideal) v
      (orderedEquationEquiv v k hk a) := by
  rw [linearEquationOperator_single
    (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal) 0]
  rw [ideal_linearEquation_apply (n + 1) I.ideal v (orderedEquationEquiv v k hk a)]
  rw [nativeIdealCoordinate_apply]
  erw [map_mul, orderedEquationEquiv_zero]
  exact mul_comm _ _

/-- The actual quotient carrier equivalence induced by the substitution. -/
def orderedHyperplaneCarrierEquiv :
    (linearHyperplane (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal)
      (Pi.single 0 1)).M ≃ₗ[ℂ]
    (linearHyperplane (idealCechModule (n + 1) I.ideal) v).M := by
  apply Submodule.Quotient.equiv _ _ (orderedEquationEquiv v k hk).toLinearEquiv
  ext a
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨orderedEquationEquiv v k hk b, (orderedEquation_operator I v k hk b).symm⟩
  · rintro ⟨b, rfl⟩
    change MvPolynomial (Fin (n + 1 + 1)) ℂ at b
    refine ⟨linearEquationOperator (idealCechModule (n + 1)
      (orderedNormalizedIdeal I v k hk).ideal) (Pi.single 0 1)
      ((orderedEquationEquiv v k hk).symm b), ⟨_, rfl⟩, ?_⟩
    change orderedEquationEquiv v k hk
      (linearEquationOperator (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal)
        (Pi.single 0 1) ((orderedEquationEquiv v k hk).symm b)) = _
    rw [orderedEquation_operator, AlgEquiv.apply_symm_apply]

/-- The quotient equivalence keeps the literal polynomial substitution. -/
theorem orderedHyperplaneCarrierEquiv_mk (a : MvPolynomial (Fin (n + 1 + 1)) ℂ) :
    orderedHyperplaneCarrierEquiv I v k hk (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (orderedEquationEquiv v k hk a) := rfl

/-- The polynomial substitution preserves and reflects every ideal grade. -/
theorem orderedNormalized_grade_iff (t : ℤ) (a : MvPolynomial (Fin (n + 1 + 1)) ℂ) :
    a ∈ (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal).grade t ↔
      orderedEquationEquiv v k hk a ∈ (idealCechModule (n + 1) I.ideal).grade t := by
  change (a ∈ GradedModule.freeGrade ℂ (n + 1) t ∧
    a ∈ I.ideal.map (orderedEquationEquiv v k hk).symm.toRingHom) ↔
    (orderedEquationEquiv v k hk a ∈ GradedModule.freeGrade ℂ (n + 1) t ∧
      orderedEquationEquiv v k hk a ∈ I.ideal)
  rw [homogeneous_map_mem_iff, AlgEquiv.symm_symm]
  have hgrade : a ∈ GradedModule.freeGrade ℂ (n + 1) t ↔
      orderedEquationEquiv v k hk a ∈ GradedModule.freeGrade ℂ (n + 1) t := by
    by_cases ht : 0 ≤ t
    · rw [GradedModule.freeGrade_of_nonneg ℂ (n + 1) ht]
      constructor
      · exact fun ha => (orderedEquationEquiv_homogeneous v k hk _ a ha).1
      · intro ha
        have h := (orderedEquationEquiv_homogeneous v k hk _ _ ha).2
        rw [AlgEquiv.symm_apply_apply] at h
        exact h
    · simp only [GradedModule.freeGrade, ht, ite_false, Submodule.mem_bot,
        EmbeddingLike.map_eq_zero_iff]
  exact and_congr_left (fun _ => hgrade)

/-- Checked: the actual quotient carrier equivalence preserves and reflects
all integer grades of the native hyperplane restrictions.
Source: Hartshorne II.5, homogeneous localization under a coordinate substitution. -/
theorem orderedHyperplaneCarrierEquiv_grade (t : ℤ)
    (q : (linearHyperplane
      (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal) (Pi.single 0 1)).M) :
    q ∈ (linearHyperplane
      (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal) (Pi.single 0 1)).grade t ↔
      orderedHyperplaneCarrierEquiv I v k hk q ∈
        (linearHyperplane (idealCechModule (n + 1) I.ideal) v).grade t := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨orderedEquationEquiv v k hk a, (orderedNormalized_grade_iff I v k hk t a).mp ha, rfl⟩
  · rintro ⟨a, ha, he⟩
    change MvPolynomial (Fin (n + 1 + 1)) ℂ at a
    refine ⟨(orderedEquationEquiv v k hk).symm a,
      (orderedNormalized_grade_iff I v k hk t _).mpr ?_, ?_⟩
    · rw [AlgEquiv.apply_symm_apply]
      exact ha
    · apply (orderedHyperplaneCarrierEquiv I v k hk).injective
      change orderedHyperplaneCarrierEquiv I v k hk
        (Submodule.Quotient.mk ((orderedEquationEquiv v k hk).symm a)) = _
      rw [orderedHyperplaneCarrierEquiv_mk, AlgEquiv.apply_symm_apply]
      exact he

/-- The remaining coordinate operators agree in their original order. -/
theorem orderedHyperplaneCarrierEquiv_xMul (j : Fin (n + 1))
    (q : (linearHyperplane
      (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal) (Pi.single 0 1)).M) :
    orderedHyperplaneCarrierEquiv I v k hk
      ((linearHyperplane (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal)
        (Pi.single 0 1)).xMul j.succ q) =
    (linearHyperplane (idealCechModule (n + 1) I.ideal) v).xMul (k.succAbove j)
      (orderedHyperplaneCarrierEquiv I v k hk q) := by
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change MvPolynomial (Fin (n + 1 + 1)) ℂ at a
    let D₀ := idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal
    let D := idealCechModule (n + 1) I.ideal
    let Q₀ := (LinearMap.range (linearEquationOperator D₀ (Pi.single 0 1))).mkQ
    let Q := (LinearMap.range (linearEquationOperator D v)).mkQ
    have h₀ : (linearHyperplane D₀ (Pi.single 0 1)).xMul j.succ (Q₀ a) =
        Q₀ (X j.succ * a) := by
      exact (nativeHyperplaneCoordinate_mk D₀ (Pi.single 0 1) j.succ a).trans
        (congrArg Q₀ (nativeIdealCoordinate_apply _ j.succ a))
    have h₁ : (linearHyperplane D v).xMul (k.succAbove j)
        (Q (orderedEquationEquiv v k hk a)) =
        Q (X (k.succAbove j) * orderedEquationEquiv v k hk a) := by
      exact (nativeHyperplaneCoordinate_mk D v (k.succAbove j) _).trans
        (congrArg Q (nativeIdealCoordinate_apply _ (k.succAbove j) _))
    have he : orderedEquationEquiv v k hk (X j.succ * a) =
        X (k.succAbove j) * orderedEquationEquiv v k hk a := by
      rw [map_mul, orderedEquationEquiv_succ]
    exact (congrArg (orderedHyperplaneCarrierEquiv I v k hk) h₀).trans
      ((orderedHyperplaneCarrierEquiv_mk I v k hk _).trans ((congrArg Q he).trans h₁.symm))

#print axioms nativeIdealCoordinate_apply
#print axioms nativeHyperplaneCoordinate_mk
#print axioms orderedEquation_operator
#print axioms orderedHyperplaneCarrierEquiv
#print axioms orderedHyperplaneCarrierEquiv_mk
#print axioms orderedNormalized_grade_iff
#print axioms orderedHyperplaneCarrierEquiv_grade
#print axioms orderedHyperplaneCarrierEquiv_xMul
end HodgeLean.Foundations.Library.Hilbert
