module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimClassifyingChartProofs

/-! # G34 C1.3 C3b: affine coordinates of the classifying map from the C-trim charts

Implication from a C-trim classifying chart at every period (`CTrimClassifyingChart`: a
finite-type `ℂ`-algebra, an open neighbourhood, holomorphic evaluations and the ordinary side of
C3a at the chosen presentation `g34ChosenOrdinaryModel`) to U4a-1a,
`g34ClassifyingAffineCoordinates_target`, which the existing reduction
`g34HolomorphicClassifyingMap_of_presentation` turns into U4a-1. On each chart the ordinary
classifying map factors through `Spec B` along the evaluations; holomorphic evaluations give a
continuous point map into `Spec B` along which regular functions on principal opens evaluate
holomorphically, and the charts glue on the period opens. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

open G34PaperHmwc G34PaperModuliA2W G34CTrimClassifyingChartProofs

/-- C3b: a C-trim classifying chart at every period gives U4a-1a. The chosen presentation
`g34ChosenOrdinaryModel n hn` is the fine moduli `M`, the classifying map sends `m` to the
point of the polarised part of `objPair D.obj D.thetaType D.w m`, and the fibre isomorphisms
are `D.objIso`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150) and §6 (TeX lines
350 and 369, the holomorphic local period map; thm:transfer), checked against source. -/
theorem g34ClassifyingAffineCoordinates_of_cTrimCharts {n : ℕ} (D : MarkedFibres n) (hn : 3 ≤ n)
    (hchart : ∀ b : wtr_Domain 4, Nonempty (CTrimClassifyingChart D b)) :
    g34ClassifyingAffineCoordinates_target n hn :=
  g34ClassifyingAffineCoordinates_of_cTrimCharts_aux D hn hchart

#print axioms g34ClassifyingAffineCoordinates_of_cTrimCharts

end HodgeLean.Foundations.Program.G34Native
