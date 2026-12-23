module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSaturationProofs

/-! # G34 C1.3(a), A5 — saturated equations and next-degree rank

Implication from the two restriction ranks and degree generation of the
retained ideal to saturation and the lower bound in the next degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Papers
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Forms[" n "," d "]" => homogeneousSubmodule (Fin (n + 1)) ℂ d

/-- Recover the saturated equations and both rank tests from the actual restriction kernel.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
and Lemma lem:locus, TeX lines 357–359, checked against source. -/
theorem retainedCubic_saturationRank
    {b : wtr_Domain 4} {d k : ℕ} (w : (graphCubeFrameAt b).domain)
    (K : Submodule ℂ Forms[(graphCubeFrameAt b).n,d])
    (hK : K = (retainedCubicRestriction w d).ker)
    (hs : Function.Surjective (retainedCubicRestriction w d))
    (hsNext : Function.Surjective (retainedCubicRestriction w (d + 1)))
    (hk : complexProjQuotientRank (retainedCubicImmersion w).ker d = k)
    (hkNext : complexProjQuotientRank (retainedCubicImmersion w).ker (d + 1) = 3 ^ 8 * (d + 1) ^ 8)
    (hgen : Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace (graphCubeFrameAt b).n).hom).counit.app
      (kernel ((pullbackPushforwardAdjunction (retainedCubicImmersion w).ker.subschemeι).unit.app
        (projectiveDegreeTwist (graphCubeFrameAt b).n d))))) :
    let N := (graphCubeFrameAt b).n
    ∃ I : SaturatedIdeal N, ComplexProjPresents I (retainedCubicImmersion w).ker ∧
      K = equationSpace N I.ideal d ∧ Module.finrank ℂ (_ ⧸ K) = k ∧
      3 ^ 8 * (d + 1) ^ 8 ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts N d K) ∧
      irrelevantSaturation N (Ideal.span (K.map (homogeneousSubmodule (Fin (N + 1)) ℂ d).subtype :
        Set (MvPolynomial (Fin (N + 1)) ℂ))) = I.ideal :=
  G34RetainedCubicEvaluatedIdealProofs.retainedCubic_saturationRank_aux w K hK hs hsNext hk hkNext hgen

#print axioms retainedCubic_saturationRank

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
