module

public import HodgeLean.Foundations.Library.Hilbert.OrderedHyperplaneCarrier
public import HodgeLean.Foundations.Library.Hilbert.HyperplanePivotRelation
public import HodgeLean.Foundations.Library.Hilbert.CoordinateIdealCohomology

@[expose] public section

/-! # Native hyperplane cohomology under ordered normalization -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the ordered polynomial substitution identifies the native
complexes on the two complements of the selected pivot.
Source: Hartshorne II.5 and III.4, homogeneous coordinate and affine cover transport. -/
def orderedHyperplaneComplementCohomologyEquiv {n : ℕ} (I : SaturatedIdeal (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (k : Fin (n + 1 + 1)) (hk : v k ≠ 0)
    (t : ℤ) (i : ℕ) :
    GradedModule.H ((dropFirstCoordinate (linearHyperplane
      (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal)
        (Pi.single 0 1))).shift t) i ≃ₗ[ℂ]
    GradedModule.H ((PivotDeletion.dropCoordinate k
      (linearHyperplane (idealCechModule (n + 1) I.ideal) v)).shift t) i :=
  gradedCarrierCohomologyEquiv
    ((dropFirstCoordinate (linearHyperplane
      (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal)
        (Pi.single 0 1))).shift t)
    ((PivotDeletion.dropCoordinate k
      (linearHyperplane (idealCechModule (n + 1) I.ideal) v)).shift t)
    (orderedHyperplaneCarrierEquiv I v k hk)
    (fun u a => orderedHyperplaneCarrierEquiv_grade I v k hk (u + t) a)
    (fun j a => orderedHyperplaneCarrierEquiv_xMul I v k hk j a) i

/-- Checked: normalize a nonzero linear equation in actual native cohomology,
including every integer twist and H⁰. The pivot is deleted through the established
acyclic-kernel comparison, not through a presumed invariance of covers.
Source: Hartshorne II.5 and III.4; Nitsure §2, regular hyperplane normalization. -/
def orderedHyperplaneCohomologyEquiv {n : ℕ} (I : SaturatedIdeal (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (k : Fin (n + 1 + 1)) (hk : v k ≠ 0)
    (t : ℤ) (i : ℕ) :
    GradedModule.H ((linearHyperplane (idealCechModule (n + 1) I.ideal) v).shift t) i ≃ₗ[ℂ]
    GradedModule.H ((linearHyperplane
      (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal)
        (Pi.single 0 1)).shift t) i :=
  (hyperplanePivotCohomologyEquiv (idealCechModule (n + 1) I.ideal) v k hk t i).trans
    ((orderedHyperplaneComplementCohomologyEquiv I v k hk t i).symm.trans
      (coordinateHyperplaneCohomologyEquiv
        (idealCechModule (n + 1) (orderedNormalizedIdeal I v k hk).ideal) t i).symm)

#print axioms orderedHyperplaneComplementCohomologyEquiv
#print axioms orderedHyperplaneCohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert
