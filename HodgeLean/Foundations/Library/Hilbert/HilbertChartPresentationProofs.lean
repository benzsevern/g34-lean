module

public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertChartSurjective
public import HodgeLean.Foundations.Library.Hilbert.HilbertChartOverlap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert.HilbertChartPresentationProofs

open HodgeLean.Foundations.Library.Hilbert

/-- The chart-map half of `chartOpen_affinePresentation`: surjectivity is
`chartRingHom_surjective` (module `HilbertChartSurjective`), overlap compatibility is
`chartOverlapCompatible_holds` (module `HilbertChartOverlap`). -/
theorem chartRingHom_surjective_overlap_aux {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (h : H ⟶ S) (Z : (pullback p h).IdealSheafData) (U : H.affineOpens) :
    (∀ i, Function.Surjective (chartRingHom p h Z U i)) ∧ chartOverlapCompatible p h Z U :=
  ⟨chartRingHom_surjective p h Z U, chartOverlapCompatible_holds p h Z U⟩

/-- Proof of `chartOpen_affinePresentation`. Affineness of the charts is
`chartOpen_isAffineOpen` (module `HilbertChartAffine`); the chart-map half is
`chartRingHom_surjective_overlap_aux`. -/
theorem chartOpen_affinePresentation_aux {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (h : H ⟶ S) (Z : (pullback p h).IdealSheafData) (U : H.affineOpens) :
    (∀ i, IsAffineOpen (chartOpen p h Z U i)) ∧
      (∀ i, Function.Surjective (chartRingHom p h Z U i)) ∧ chartOverlapCompatible p h Z U :=
  ⟨chartOpen_isAffineOpen p h Z U, chartRingHom_surjective_overlap_aux p h Z U⟩

end HodgeLean.Foundations.Library.Hilbert.HilbertChartPresentationProofs
