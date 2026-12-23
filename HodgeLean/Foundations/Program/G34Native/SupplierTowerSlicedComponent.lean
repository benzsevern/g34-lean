module

public import HodgeLean.Foundations.Program.G34Native.SupplierTowerSlicedComponentProofs

/-!
# Sliced final component at a supplier tower

On every supplier tower `R : SupplierCyclicChartTower D S h` over a supplier chart
`S : SupplierChartData G` (any finite group `G`) with `r > 0` paired blow-ups, height
`h + 1 = 2k`, exponents in `(0, m)` and Schoen's genus count, a sliced final component
`SupplierTowerSlicedComponent S R k hdegree W eWr` exists. Implication from the tower fields and
the two hypotheses `hexp`, `hgenus`; it does not produce a tower, the exponent bounds or the
genus count at any supplier, and it says nothing about towers with `r = 0`. The G32 statement
`G32SchoenRoute.g32TowerSlicedComponent_exists` is the same statement at `S.toChart`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations

namespace HodgeLean.Foundations.Program

open SupplierSchoenRoute

/-- **The sliced final component exists at every supplier tower with `r > 0`.** The coherent `P^k`
slice family through the paired blow-ups with its initial residue presentation, the final component
`Q ≅ P^k` in the final stage `W`, and its disjoint exhaustive orbit under the deck generator.
Source: Schoen, Compositio Math. 65 (1988), §2, Lemma 2.3 to Lemma 2.5 (citation not checked against
the text); G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, proof of Lemma 4.4, Schoen's construction (line
256, checked against source). -/
theorem supplierTowerSlicedComponent_exists {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k)
    (hr : 0 < R.r) (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W) :
    Nonempty (SupplierTowerSlicedComponent S R k hdegree W eWr) :=
  supplierTowerSlicedComponent_exists_body S R k hdegree hexp hgenus hr W eWr

example {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k)
    (hr : 0 < R.r) (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W) :
    Nonempty (SupplierTowerSlicedComponent S R k hdegree W eWr) :=
  supplierTowerSlicedComponent_exists S R k hdegree hexp hgenus hr W eWr

end HodgeLean.Foundations.Program
