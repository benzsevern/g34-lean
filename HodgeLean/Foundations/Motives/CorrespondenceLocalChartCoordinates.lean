module

public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAnalyticChartOrientation

@[expose] public section

/-! # Actual holomorphic coordinates of the original complex-point charts
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives

/-- Each coordinate of the original local chart is a holomorphic function
on its original source, for the fixed algebraic analytification.
Source: SGA 1, Exposé XII, Proposition 3.1; Serre, GAGA, §2. -/
theorem localChart_holomorphic_coordinates (X : Over (Spec ↧ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (x : ComplexPoint X) (j : Fin n) :
    (f4_analytification X).IsHolFun
      (fun a : (localChart X n x).source => localChart X n x a.1 j) := by
  apply (f4_isHolFun_iff_contMDiffOn X n
    (fun a => localChart X n x a j) (localChart X n x).open_source).mpr
  exact contMDiffOn_pi_space.mp
    (contMDiffOn_chart (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) (x := x)) j

example (X : Over (Spec ↧ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (x : ComplexPoint X) (j : Fin n) :
    (f4_analytification X).IsHolFun
      (fun a : (localChart X n x).source => localChart X n x a.1 j) :=
  localChart_holomorphic_coordinates X n x j

end HodgeLean.Foundations.Motives
