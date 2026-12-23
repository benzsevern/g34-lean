module

public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateCochains
public import HodgeLean.Foundations.Library.Hilbert.CechComplexTransport
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneQuotientChecks

@[expose] public section

/-! # Removing a zero coordinate from native Čech cohomology -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a coordinate acting as zero can be removed from the cover without
changing any native cohomology group, including H⁰.
Source: Hartshorne II.5 and III.4, the coordinate cover of a hyperplane. -/
def dropFirstCoordinateCohomologyEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (hzero : D.xMul 0 = 0) (i : ℕ) :
    GradedModule.H D i ≃ₗ[ℂ] GradedModule.H (dropFirstCoordinate D) i :=
  nativeCohomologyEquiv D (dropFirstCoordinate D)
    (dropFirstCoordinateCochainEquiv D hzero)
    (fun j => dropFirstCoordinateCochain_comm D j) i

/-- Checked: removing a zero coordinate preserves cohomology in every integer
twist; the coordinate-deletion and twisting operations retain the same grades.
Source: Hartshorne II.5 and III.4, twisting and the coordinate hyperplane cover. -/
def dropFirstCoordinateTwistedCohomologyEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (hzero : D.xMul 0 = 0) (t : ℤ) (i : ℕ) :
    GradedModule.H (D.shift t) i ≃ₗ[ℂ] GradedModule.H ((dropFirstCoordinate D).shift t) i :=
  dropFirstCoordinateCohomologyEquiv (D.shift t) hzero i

/-- Checked: the selected coordinate operator acts as zero on its actual
native ambient-carrier quotient.
Source: Hartshorne II.5, multiplication on the quotient by a coordinate. -/
theorem linearHyperplane_single_coordinate_zero {n : ℕ} (D : GradedModule ℂ n)
    (k : Fin (n + 1)) : (linearHyperplane D (Pi.single k 1)).xMul k = 0 := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change (Submodule.Quotient.mk (D.xMul k a) :
      D.M ⧸ LinearMap.range (linearEquationOperator D (Pi.single k 1))) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [linearEquationOperator_single]
    exact ⟨a, rfl⟩

/-- Checked: the coordinate-equation instance of the smaller-cover comparison
follows from the general zero-coordinate theorem, for all twists and degrees.
No saturation or ideal-sheaf identification is assumed in this native statement.
Source: Hartshorne II.5 and III.4, restriction to the coordinate hyperplane. -/
def coordinateHyperplaneCohomologyEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (t : ℤ) (i : ℕ) :
    GradedModule.H ((linearHyperplane D (Pi.single 0 1)).shift t) i ≃ₗ[ℂ]
      GradedModule.H ((dropFirstCoordinate (linearHyperplane D (Pi.single 0 1))).shift t) i :=
  dropFirstCoordinateTwistedCohomologyEquiv _ (linearHyperplane_single_coordinate_zero D 0) t i

#print axioms dropFirstCoordinateCohomologyEquiv
#print axioms dropFirstCoordinateTwistedCohomologyEquiv
#print axioms linearHyperplane_single_coordinate_zero
#print axioms coordinateHyperplaneCohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert
