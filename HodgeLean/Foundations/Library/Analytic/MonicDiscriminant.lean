module

public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Nonzero discriminants of monic squarefree polynomials

Scope. Over an integrally closed domain, a monic squarefree polynomial stays squarefree over the
fraction field; over a characteristic-zero field a monic squarefree polynomial has nonzero
discriminant; together, a monic squarefree polynomial over a characteristic-zero integrally closed
domain has nonzero discriminant. Used by step 1 of `MonicRootHolomorphicSteps` and by
`AnalyticDivisorAlgebraic6Proofs`. Mathlib imports only.
-/

public section

open Polynomial

namespace HodgeLean.Foundations.Library.Analytic.MonicDiscriminant

/-- Over an integrally closed domain, a monic squarefree polynomial stays squarefree over the
fraction field. Source: Lang, *Algebra* (3rd ed., 2002), Ch. IV, §2 (Gauss lemma; citation not
checked against the text). -/
theorem squarefree_map_fractionRing_of_monic {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {P : R[X]} (hP : P.Monic) (hs : Squarefree P) :
    Squarefree (P.map (algebraMap R (FractionRing R))) := by
  intro q hq
  have hqd : q ∣ P.map (algebraMap R (FractionRing R)) := (dvd_mul_right q q).trans hq
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero (hP.map _).ne_zero hqd
  obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing R) hP hqd
  have hQm : Q.Monic := by
    apply Polynomial.monic_of_injective (IsFractionRing.injective R (FractionRing R))
    have he : Q.map (algebraMap R (FractionRing R)) = q * C q.leadingCoeff⁻¹ := by
      calc
        _ = (Q.map (algebraMap R (FractionRing R)) * C q.leadingCoeff) * C q.leadingCoeff⁻¹ := by
          rw [mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq0), C_1, mul_one]
        _ = _ := by rw [hQ]
    rw [he]
    exact monic_mul_leadingCoeff_inv hq0
  have hQQ : Q * Q ∣ P := hP.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing R)
    (hQm.mul hQm) (by
      rw [Polynomial.map_mul]
      exact (mul_dvd_mul (show Q.map (algebraMap R (FractionRing R)) ∣ q from ⟨_, hQ.symm⟩)
        (show Q.map (algebraMap R (FractionRing R)) ∣ q from ⟨_, hQ.symm⟩)).trans hq)
  rw [← hQ]
  exact ((hs Q hQQ).map (Polynomial.mapRingHom _)).mul
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq0)))

/-- Over a characteristic-zero field, a monic squarefree polynomial has nonzero discriminant.
Source: Lang, *Algebra* (3rd ed., 2002), Ch. IV, §8 (discriminant and separability; citation not
checked against the text). -/
theorem discr_ne_zero_of_monic_of_squarefree_of_field {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (hP : P.Monic) (hs : Squarefree P) : P.discr ≠ 0 := by
  have hsep : P.Separable := PerfectField.separable_iff_squarefree.mpr hs
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · have he : P = C 1 := by
      rw [eq_C_of_natDegree_eq_zero h0, ← hP.leadingCoeff, leadingCoeff, h0]
    rw [he, discr_C]
    exact one_ne_zero
  have he := resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos)
  rw [← natDegree_derivative, hP.leadingCoeff, mul_one] at he
  intro hz
  have hr : P.resultant P.derivative = 0 := by rw [he, hz, mul_zero]
  exact (resultant_eq_zero_iff.mp hr).2 hsep

/-- For a monic polynomial of positive degree, the resultant with its derivative is a sign times
the discriminant. -/
private theorem resultant_deriv_of_monic {R : Type*} [CommRing R] {P : R[X]} (hP : P.Monic)
    (hpos : 0 < P.natDegree) :
    resultant P P.derivative P.natDegree (P.natDegree - 1) =
      (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.discr := by
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hP.leadingCoeff, mul_one]

/-- Over a characteristic-zero integrally closed domain, a monic squarefree polynomial has
nonzero discriminant.
Source: Lang, *Algebra* (3rd ed., 2002), Ch. IV, §2 (Gauss lemma) and §8 (discriminant and
separability; citation not checked against the text). -/
theorem discr_ne_zero_of_monic_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] {P : R[X]} (hP : P.Monic) (hs : Squarefree P) :
    P.discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · have he : P = C 1 := by
      rw [eq_C_of_natDegree_eq_zero h0, ← hP.leadingCoeff, leadingCoeff, h0]
    rw [he, discr_C]
    exact one_ne_zero
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hPm : (P.map φ).Monic := hP.map φ
  have hdeg : (P.map φ).natDegree = P.natDegree := hP.natDegree_map φ
  have hK := discr_ne_zero_of_monic_of_squarefree_of_field hPm
    (squarefree_map_fractionRing_of_monic hP hs)
  intro hz
  apply hK
  have hres := resultant_deriv_of_monic hPm (by rw [hdeg]; exact hpos)
  rw [hdeg, derivative_map, resultant_map_map, resultant_deriv_of_monic hP hpos, hz,
    mul_zero, map_zero] at hres
  have hu : IsUnit ((-1 : FractionRing R) ^ (P.natDegree * (P.natDegree - 1) / 2)) :=
    isUnit_one.neg.pow _
  exact (hu.mul_right_eq_zero).mp hres.symm

#print axioms squarefree_map_fractionRing_of_monic
#print axioms discr_ne_zero_of_monic_of_squarefree_of_field
#print axioms discr_ne_zero_of_monic_of_squarefree

end HodgeLean.Foundations.Library.Analytic.MonicDiscriminant
