module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateHomogeneousPreimages
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneQuotientChecks

@[expose] public section

/-! # The actual carrier of the native coordinate ideal restriction -/
noncomputable section
open MvPolynomial ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The coordinate projection on the actual ambient-carrier quotient. -/
def coordinateIdealCarrierMap (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ)) :
    (linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).M →ₗ[ℂ]
      MvPolynomial (Fin (n + 1)) ℂ :=
  (LinearMap.range (linearEquationOperator (idealCechModule (n + 1) I) (Pi.single 0 1))).liftQ
    (coordinateProjection n).toLinearMap (by
      rintro a ⟨b, rfl⟩
      change MvPolynomial (Fin (n + 1 + 1)) ℂ at b
      rw [linearEquationOperator_single]
      change coordinateProjection n ((X 0 : MvPolynomial (Fin (n + 1 + 1)) ℂ) * (b : MvPolynomial (Fin (n + 1 + 1)) ℂ)) = 0
      rw [map_mul, coordinateProjection_zero, zero_mul])

/-- Checked: the native ambient-carrier quotient is linearly equivalent to
the smaller polynomial ring under the actual coordinate projection.
Source: Hartshorne II.5, coordinate hyperplane restriction and homogeneous localization. -/
theorem coordinateIdealCarrierMap_bijective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ)) :
    Function.Bijective (coordinateIdealCarrierMap n I) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      change MvPolynomial (Fin (n + 1 + 1)) ℂ at a
      have ha : coordinateProjection n a = 0 := hq
      have hmem : (a : MvPolynomial (Fin (n + 1 + 1)) ℂ) ∈ Ideal.span ({X 0} : Set (MvPolynomial (Fin (n + 1 + 1)) ℂ)) := by
        rw [← coordinateProjection_ker]
        exact ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨b, ?_⟩
      rw [linearEquationOperator_single]
      change (X 0 : MvPolynomial (Fin (n + 1 + 1)) ℂ) * (b : MvPolynomial (Fin (n + 1 + 1)) ℂ) = a
      exact (mul_comm _ _).trans hb
  · intro a
    refine ⟨Submodule.Quotient.mk (MvPolynomial.rename Fin.succ a), ?_⟩
    exact coordinateProjection_rightInverse n a

/-- The literal carrier equivalence, retaining the projection as its forward map. -/
def coordinateIdealCarrierEquiv (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ)) :
    (linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).M ≃ₗ[ℂ]
      MvPolynomial (Fin (n + 1)) ℂ :=
  LinearEquiv.ofBijective (coordinateIdealCarrierMap n I)
    (coordinateIdealCarrierMap_bijective n I)

theorem coordinateIdealCarrierEquiv_mk (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (a : MvPolynomial (Fin (n + 1 + 1)) ℂ) :
    coordinateIdealCarrierEquiv n I (Submodule.Quotient.mk a) = coordinateProjection n a := rfl

/-- The carrier projection intertwines the remaining actual coordinate operators. -/
theorem coordinateIdealCarrierEquiv_xMul (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ)) (j : Fin (n + 1))
    (q : (linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).M) :
    coordinateIdealCarrierEquiv n I
        ((linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).xMul j.succ q) =
      X j * coordinateIdealCarrierEquiv n I q := by
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change MvPolynomial (Fin (n + 1 + 1)) ℂ at a
    change coordinateProjection n ((X j.succ : MvPolynomial (Fin (n + 1 + 1)) ℂ) * (a : MvPolynomial (Fin (n + 1 + 1)) ℂ)) = X j * coordinateProjection n a
    rw [map_mul, coordinateProjection_succ]

#print axioms coordinateIdealCarrierMap
#print axioms coordinateIdealCarrierMap_bijective
#print axioms coordinateIdealCarrierEquiv
#print axioms coordinateIdealCarrierEquiv_mk
#print axioms coordinateIdealCarrierEquiv_xMul
end HodgeLean.Foundations.Library.Hilbert
