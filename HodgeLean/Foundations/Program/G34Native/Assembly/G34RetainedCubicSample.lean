module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleProofs

/-! # G34 C1.3(a), A2 — fixed samples and normalized monomials

Implication from A1's common degree rank and surjective restriction to a fixed sample
minor and the normalized basis on its retained open.
-/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "center(" b ")" =>
  Subtype.mk b (GraphCubeFrameData.center_mem (graphCubeFrameAt b))

/-- Choose fixed cover lifts and a partition of the degree monomials into pivot and
complementary columns. On one open containing the centre the minor stays invertible and
sample evaluation has exactly the kernel of restriction to the actual cubic fibre.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source.
Falsifier: on the projective line the degree-one section `X₁` is missed by sampling only
`[1:0]`, and a repeated lift gives a singular rank-two minor. -/
theorem retainedCubic_exists_fixedSamples
    {b : wtr_Domain 4} {d k : ℕ} (V : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (hcenter : center(b) ∈ V)
    (hdegree : ∀ w : V, Function.Surjective (retainedCubicRestriction w.val d) ∧
      complexProjQuotientRank (retainedCubicImmersion w.val).ker d = k) :
    ∃ (s : ℕ) (sample : Fin k → Cover)
      (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
      (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain),
      center(b) ∈ W ∧ W ≤ V ∧
      (∀ w : W, (retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val).det ≠ 0) ∧
      (∀ w : W, (retainedCubicSampleEval sample w.val).ker =
        (retainedCubicRestriction w.val d).ker) :=
  G34RetainedCubicSampleProofs.retainedCubic_exists_fixedSamples_aux V hcenter hdegree

#print axioms retainedCubic_exists_fixedSamples

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
