module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDegreeProofs

/-! # G34 C1.3(a), A1 — retained cubic degree

Implication from the pointwise retained-line comparison to the fixed polynomial,
and from that polynomial to the uniform degree contract.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "ComplexBase" =>
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)))

/-- Choose one positive degree before specializing the retained period. Restriction at both
successive degrees is onto the actual twisted sections, with the ranks of the cubic polynomial.
At the first degree, the counit generates the twisted restriction kernel. Untwisting generates
the defining ideal on each standard chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source.
Falsifier: at twist two `retainedCubic_polynomial_two_ne_first` rejects the first-twist rank. -/
theorem retainedCubic_exists_uniformDegree
    {b : wtr_Domain 4} (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (_hcenter : (⟨b, (graphCubeFrameAt b).center_mem⟩ : (graphCubeFrameAt b).domain) ∈ W)
    (hpoly : ∀ w : W, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) ComplexBase
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial (retainedCubicIdeal w.val)) :
    ∃ d k : ℕ, 0 < d ∧ k = 3 ^ 8 * d ^ 8 ∧ ∀ w : W,
      let J := (retainedCubicImmersion w.val).ker
      let M := projectiveDegreeTwist (graphCubeFrameAt b).n d
      let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
      Function.Surjective (retainedCubicRestriction w.val d) ∧
      Function.Surjective (retainedCubicRestriction w.val (d + 1)) ∧
      complexProjQuotientRank J d = k ∧
      complexProjQuotientRank J (d + 1) = 3 ^ 8 * (d + 1) ^ 8 ∧
      Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace (graphCubeFrameAt b).n).hom).counit.app (kernel q)) :=
  G34RetainedCubicDegreeProofs.retainedCubic_exists_uniformDegree_aux W _hcenter hpoly

#print axioms retainedCubic_exists_uniformDegree

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
