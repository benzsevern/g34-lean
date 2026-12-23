module

public import HodgeLean.Foundations.Library.Families.RelativeTorusGluedProductDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusLieChartsDefs

/-! # Exponentials over the complex points of a relative abelian scheme
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusKernelChartPullback

open RelativeDegreeOnePeriodCoordinates (fibreDimension)

/-- The exponential of the complex fibre at `σ`, formed before using projectivity to supply a
full lattice basis.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1, Lemma 1.1.1
(checked against source in the relative product specification), and `complexExponentialHom`. -/
def complexPointExponential {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) :
    (Fin (fibreDimension A σ) → ℂ) →+ Additive (ComplexPoint (b1_complexFiber A σ).total) :=
  let Y := (b1_complexFiber A σ).total
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A σ.left
  letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
    (complexSelfProductIntegral_of_isIntegral Y)
  complexExponentialHom Y (fibreDimension A σ)

/-- The integer kernel of the exponential at a complex point of the base.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1, Lemma 1.1.1
(checked against source in the relative product specification), and `complexExponentialLattice`. -/
abbrev complexPointKernel {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) : Submodule ℤ (Fin (fibreDimension A σ) → ℂ) :=
  (complexPointExponential A σ).ker.toIntSubmodule

#print axioms complexPointExponential
#print axioms complexPointKernel

end HodgeLean.Foundations.Library.Families.RelativeTorusKernelChartPullback
