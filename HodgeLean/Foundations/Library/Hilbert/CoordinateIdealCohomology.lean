module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateIdealCarrier
public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateCohomology
public import HodgeLean.Foundations.Library.Hilbert.GradedCarrierTransport
public import HodgeLean.Foundations.Library.Hilbert.CoordinateHyperplaneRanks

@[expose] public section

/-! # Native ideal cohomology on a coordinate hyperplane -/
noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the carrier projection preserves and reflects every integer
grade of the actual native ideal restriction. Natural degrees use homogeneous
ideal preimages, and negative grades are zero on both sides.
Source: Hartshorne II.5, graded coordinate hyperplane quotients. -/
theorem coordinateIdealCarrierEquiv_grade (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ))
    (t : ℤ) (q : (linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).M) :
    q ∈ (linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).grade t ↔
      coordinateIdealCarrierEquiv n I q ∈ (idealCechModule n (coordinateHyperplaneImageIdeal n I)).grade t := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    change MvPolynomial (Fin (n + 1 + 1)) ℂ at a
    change coordinateProjection n a ∈ GradedModule.freeGrade ℂ n t ⊓
      (coordinateHyperplaneImageIdeal n I).restrictScalars ℂ
    change a ∈ GradedModule.freeGrade ℂ (n + 1) t ⊓ I.restrictScalars ℂ at ha
    refine ⟨?_, Ideal.mem_map_of_mem (coordinateProjection n).toRingHom ha.2⟩
    by_cases ht : 0 ≤ t
    · have hh := ha.1
      rw [GradedModule.freeGrade_of_nonneg ℂ (n + 1) ht] at hh
      rw [GradedModule.freeGrade_of_nonneg ℂ n ht]
      exact coordinateProjection_homogeneous n t.toNat a hh
    · have hz : a = 0 := by
        have hh := ha.1
        simp only [GradedModule.freeGrade, ht, ite_false] at hh
        exact hh
      rw [hz, map_zero]
      exact Submodule.zero_mem _
  · intro hq
    change coordinateIdealCarrierEquiv n I q ∈ GradedModule.freeGrade ℂ n t ⊓
      (coordinateHyperplaneImageIdeal n I).restrictScalars ℂ at hq
    by_cases ht : 0 ≤ t
    · have hh := hq.1
      rw [GradedModule.freeGrade_of_nonneg ℂ n ht] at hh
      obtain ⟨b, hb, heq⟩ := coordinateProjection_ideal_homogeneous_preimage n I hI t.toNat
        ⟨coordinateIdealCarrierEquiv n I q, hh⟩ hq.2
      refine ⟨b.1, ?_, ?_⟩
      · change b.1 ∈ GradedModule.freeGrade ℂ (n + 1) t ⊓ I.restrictScalars ℂ
        rw [GradedModule.freeGrade_of_nonneg ℂ (n + 1) ht]
        exact ⟨b.2, hb⟩
      · apply (coordinateIdealCarrierEquiv n I).injective
        change coordinateProjection n b.1 = coordinateIdealCarrierEquiv n I q
        exact heq
    · have hz : coordinateIdealCarrierEquiv n I q = 0 := by
        have hh := hq.1
        simp only [GradedModule.freeGrade, ht, ite_false] at hh
        exact hh
      have hq0 : q = 0 := (coordinateIdealCarrierEquiv n I).injective
        (hz.trans (map_zero _).symm)
      rw [hq0]
      exact Submodule.zero_mem _

/-- Checked: the native coordinate ideal restriction has the cohomology of
the actual raw image ideal in the lower-dimensional polynomial ring.
Source: Hartshorne II.5 and III.4, coordinate hyperplane restriction and Čech cohomology. -/
def coordinateIdealRestrictionCohomologyEquiv (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ)) (t : ℤ) (i : ℕ) :
    GradedModule.H ((linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).shift t) i ≃ₗ[ℂ]
      GradedModule.H ((idealCechModule n (coordinateHyperplaneImageIdeal n I)).shift t) i :=
  (coordinateHyperplaneCohomologyEquiv (idealCechModule (n + 1) I) t i).trans
    (gradedCarrierCohomologyEquiv
      ((dropFirstCoordinate (linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1))).shift t)
      ((idealCechModule n (coordinateHyperplaneImageIdeal n I)).shift t)
      (coordinateIdealCarrierEquiv n I)
      (fun u a => coordinateIdealCarrierEquiv_grade n I hI (u + t) a)
      (fun j a => coordinateIdealCarrierEquiv_xMul n I j a) i)

/-- Checked: saturation supplies the coordinate-equation instance of the
hyperplane cohomology comparison, in every twist and degree.
Source: Hartshorne II.5 and III.4; Nitsure §2, saturation of hyperplane sections. -/
def saturatedCoordinateIdealRestrictionCohomologyEquiv (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ)) (t : ℤ) (i : ℕ) :
    GradedModule.H ((linearHyperplane (idealCechModule (n + 1) I) (Pi.single 0 1)).shift t) i ≃ₗ[ℂ]
      GradedModule.H ((idealCechModule n (saturatedCoordinateHyperplaneIdeal n I hI).ideal).shift t) i :=
  (coordinateIdealRestrictionCohomologyEquiv n I hI t i).trans
    (saturation_cohomology_equiv n (coordinateHyperplaneImageIdeal n I) t i)

/-- Checked: the full coordinate-equation instance of the hyperplane comparison, including its
backward-difference polynomial. Source: Nitsure §2, regular hyperplane sections; Hartshorne II.5 and
III.4. -/
theorem coordinate_hyperplane_saturation_comparison (n : ℕ)
    (I : SaturatedIdeal (n + 1))
    (hreg : ∀ a : MvPolynomial (Fin (n + 1 + 1)) ℂ,
      a * X 0 ∈ I.ideal → a ∈ I.ideal)
    (P : Polynomial ℚ)
    (hP : ∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction (n + 1) I.ideal d : ℚ) = P.eval (d : ℚ)) :
    ∃ J : SaturatedIdeal n,
      (∃ b : ℕ, ∀ d ≥ b,
        (quotientHilbertFunction n J.ideal d : ℚ) =
          (P - P.comp (Polynomial.X - 1)).eval (d : ℚ)) ∧
      ∀ t i, Nonempty (GradedModule.H
        ((linearHyperplane (idealCechModule (n + 1) I.ideal) (Pi.single 0 1)).shift t) i ≃ₗ[ℂ]
          GradedModule.H ((idealCechModule n J.ideal).shift t) i) := by
  refine ⟨saturatedCoordinateHyperplaneIdeal n I.ideal I.homogeneous,
    saturatedCoordinateHyperplaneIdeal_eventual_polynomial n I.ideal I.homogeneous hreg P hP,
    fun t i => ⟨saturatedCoordinateIdealRestrictionCohomologyEquiv n I.ideal I.homogeneous t i⟩⟩

#print axioms coordinate_hyperplane_saturation_comparison
#print axioms coordinateIdealCarrierEquiv_grade
#print axioms coordinateIdealRestrictionCohomologyEquiv
#print axioms saturatedCoordinateIdealRestrictionCohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert
