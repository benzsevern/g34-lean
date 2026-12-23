module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedComparisonProofs

/-! # Comparison of projective models for the retained cubic marks

The native frame uses the projective space over the complex spectrum. Its marked
coefficient charts use the polynomial Proj model.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Foundations.Program

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicMarkedComparison

/-- Identify the coordinate comparison of a native marked point with the
polynomial projective-space comparison used in the coefficient chart.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX lines 149–151, checked against source;
HodgeLean (2026), definitions `ProjSpace.projectiveSpaceComparison` and
`s2_polynomialProjectiveSpaceIso`. -/
theorem retainedCubic_projectiveComparisons_comp (N : ℕ) :
    (ProjSpace.projectiveSpaceIso ℂ N).hom ≫
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))).hom = 𝟙 _ :=
  G34RetainedCubicMarkedComparisonProofs.retainedCubic_projectiveComparisons_comp_aux N

#print axioms retainedCubic_projectiveComparisons_comp

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicMarkedComparison
