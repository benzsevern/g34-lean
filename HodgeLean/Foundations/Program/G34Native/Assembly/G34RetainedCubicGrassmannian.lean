module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicGrassmannianProofs

/-! # G34 C1.3(a), A4 — the degree Grassmannian map

Implication from A2 sample detection and A3's evaluated coefficients to the
degree quotient on the affine coefficient base and its comparison with the
actual restriction kernel at each test. A5 uses this kernel to recover the
evaluated ideal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus (coefficientSpec coefficientSpecMap)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

/-- The normalized quotient over the A3 algebra and at each of its A2 tests.
Both comparisons use the free source of `projectiveDegreeEvaluation`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. -/
theorem retainedCubic_exists_degreeGrassmannian
    {b : wtr_Domain 4} {d k s : ℕ} (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (sample : Fin k → ((Fin 4 ⊕ Fin 4) → ℂ))
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ)
    (B : Fin s → Fin k → R₀)
    (hdet : ∀ w : W₀, (retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val).det ≠ 0)
    (hker : ∀ w : W₀, (retainedCubicSampleEval sample w.val).ker =
      (retainedCubicRestriction w.val d).ker)
    (hB : ∀ (w : W₀) a j,
      (∑ l, retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val a l * q₀ w (B j l)) =
        retainedCubicSampleEval sample w.val (retainedCubicMonomialForm (order (Sum.inr j))) a) :
    ∃ i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (graphCubeFrameAt b).n d k,
      f5sheaf_QuotIso (grassmannianLocusSectionQuotient i)
        (f5sheaf_matHom (retainedDegreeQuotientMatrix order B)) ∧
      ∀ w : W₀,
        f5sheaf_QuotIso (grassmannianLocusSectionQuotient (coefficientSpecMap (q₀ w) ≫ i))
          (f5sheaf_matHom (retainedDegreeQuotientMatrix order (fun j l ↦ q₀ w (B j l)))) ∧
        (retainedDegreeProjection order (fun j l ↦ q₀ w (B j l))).ker =
          (retainedCubicRestriction w.val d).ker :=
  G34RetainedCubicGrassmannianProofs.retainedCubic_exists_degreeGrassmannian_aux
    W₀ sample order q₀ B hdet hker hB

#print axioms retainedCubic_exists_degreeGrassmannian

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
