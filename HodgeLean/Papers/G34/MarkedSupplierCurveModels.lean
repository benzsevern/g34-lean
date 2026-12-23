module

public import HodgeLean.Papers.G34.MarkedSignedOccurrenceDegreesDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierCurveModels

@[expose] public section

/-! # Curve models of the marked suppliers on the marked covers (Schoen adaptation unit G1)

For every marked cover `s` and every retained supplier `b`, `markedSupplierCurveModels s b` is the
generic record `supplierCurveModels` at the cover `markedPrintedGeometricPrymFamily.cover s` and
the chart `OrderedSupplierRank.chart b`: algebraic models `C₀, Y₀, Z₀` of the cover and of its
quotients by `ker χ` and by `H`, with the quotient maps, the residual cyclic action and the
degree-one pullback facts of `C₀ → Y₀`.

Not claimed: branch enumeration on `cover s` and the agreement of the chart's exponent list
(computed from the base roots) with the branch data of `cover s` (unit G2, risk RA); the
Jacobian map to `jac s` and the primitive comparison (unit G5).
-/

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
namespace HodgeLean.Papers.G34
open MarkedSupplierProjectors

/-- Algebraic curve models of the quotient tower `C → C/ker χ → C/H` of the retained supplier
`b` on the marked cover `s`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, the curve `C' = C/ker χ` over `C/H'`, TeX lines
228 and 251 (checked against source); `supplierCurveModels`. -/
def markedSupplierCurveModels (s : PrintedCoverIndex) (b : support) :
    SupplierCurveModels (markedPrintedGeometricPrymFamily.cover s) (OrderedSupplierRank.chart b) :=
  supplierCurveModels (markedPrintedGeometricPrymFamily.cover s) (OrderedSupplierRank.chart b)

example (s : PrintedCoverIndex) (b : support) :
    markedSupplierCurveModels s b =
      supplierCurveModels (markedPrintedGeometricPrymFamily.cover s)
        (OrderedSupplierRank.chart b) := rfl

end HodgeLean.Papers.G34
