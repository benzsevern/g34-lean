module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperFamilyInversionProofs

/-! # The U8 inversion square for the actual paper-family comparison -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod

/-- The canonical glued-family comparison followed by pullback to the actual paper fibre
intertwines the chosen group inversion with the inversion of the presenting Weil pair.
Source: Severn, G34 v1.5, Definition 2.1 `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and
149–151 (checked against source), and `gluedFamily_fibreIso_spec`. -/
theorem paperFibrePresentation_gluedFamily_inversion {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x) :
    ι[paperFibre K D hn x].left ≫ (P.fibreIso hn).hom.left =
      (P.fibreIso hn).hom.left ≫ Polarisation.negMor P.pair.1.val.f P.pair.1.val.L :=
  paperFibrePresentation_gluedFamily_inversion_aux K D hn x P

#print axioms paperFibrePresentation_gluedFamily_inversion

end HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison
