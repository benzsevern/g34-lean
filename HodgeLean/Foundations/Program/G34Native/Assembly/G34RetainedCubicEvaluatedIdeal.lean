module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSaturation
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicEvaluatedIdealProofs

/-! # G34 C1.3(a), A5 — saturation and the evaluated ideal

Implication from the retained degree contract and normalized degree quotient to
the equation ranks, saturated coordinate presentation and embedded ideal at all
coefficient tests. A7 uses the resulting ideal and Hilbert polynomial on the
same evaluations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Papers
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus (coefficientSpec coefficientSpecMap)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Forms[" n "," d "]" => homogeneousSubmodule (Fin (n + 1)) ℂ d

/-- The ideal at each coefficient test equals the actual embedded ideal and has its polynomial.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
and Lemma lem:locus, TeX lines 357–359, checked against source. -/
theorem retainedCubic_evaluatedIdeal
    {b : wtr_Domain 4} {d k s : ℕ} (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ)
    (i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (graphCubeFrameAt b).n d k)
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (B : Fin s → Fin k → R₀)
    (hquot : ∀ w : W₀,
      f5sheaf_QuotIso (grassmannianLocusSectionQuotient (coefficientSpecMap (q₀ w) ≫ i))
        (f5sheaf_matHom (retainedDegreeQuotientMatrix order (fun j l ↦ q₀ w (B j l)))) ∧
      (retainedDegreeProjection order (fun j l ↦ q₀ w (B j l))).ker =
        (retainedCubicRestriction w.val d).ker)
    (hs : ∀ w : W₀, Function.Surjective (retainedCubicRestriction w.val d))
    (hgen : ∀ w : W₀, Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace (graphCubeFrameAt b).n).hom).counit.app
      (kernel ((pullbackPushforwardAdjunction (retainedCubicImmersion w.val).ker.subschemeι).unit.app
        (projectiveDegreeTwist (graphCubeFrameAt b).n d)))))
    (hpoly : ∀ w : W₀, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) (coefficientSpec ℂ)
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial (retainedCubicIdeal w.val)) :
    (∀ w : W₀, grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i) = retainedCubicIdeal w.val) ∧
    ∀ w : W₀, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) (coefficientSpec ℂ)
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial
      (grassmannianLocusDegreeIdeal (coefficientSpecMap (q₀ w) ≫ i)) :=
  G34RetainedCubicEvaluatedIdealProofs.retainedCubic_evaluatedIdeal_aux W₀ q₀ i order B hquot hs hgen hpoly

example (d : ℕ) : (retainedCubicPolynomial.eval (d : ℚ)) = (3 : ℚ) ^ 8 * (d : ℚ) ^ 8 := by
  simp [retainedCubicPolynomial]

#print axioms retainedCubic_evaluatedIdeal

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
