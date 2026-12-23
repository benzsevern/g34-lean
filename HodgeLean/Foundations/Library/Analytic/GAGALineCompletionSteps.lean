module

public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionProofs

/-! # Degree-zero GAGA by projective completion

The steps supply relative Proj geometry, the analytic map defined by an actual line
section, and the descent of its normalized coordinates by map GAGA. The final
comparison applies to any algebraic line in the existing smooth integral projective
analytification interface.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace
open scoped Manifold ContDiff
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

variable {S : Scheme}

/-- Affine refinements cover the base, with the two specified generators giving the free
  rank-two model of each affine piece of the relative Proj.
Source: Stacks Project (2026), Definition 27.21.1 (Tag 01OB) and §27.13 (Tag 01ND). Checked against source. -/
theorem rankTwo_relativeProj
    (L : Line S) :
    ∃ hqc : (splitModule L).IsQuasicoherent,
      (∀ x : S, ∃ i : AffineFrame L, x ∈ (i.base : S.Opens)) ∧
      (∀ i : AffineFrame L,
        Function.Bijective (fun ab : Γ(S, i.base) × Γ(S, i.base) ↦
          ab.1 • unitGenerator L i.base + ab.2 • dualGenerator i)) ∧
      (∀ U : S.affineOpens,
        IsPullback (affineProjectiveBundle.π Γ(S, U) Γ(splitModule L, U) ≫
          (affineOpens_isAffineOpen U).isoSpec.inv)
          (projInclusion L U) (U : S.Opens).ι (splitModule L).projectiveBundleπ) :=
  rankTwo_relativeProj_aux L

/-- The finite open restricts to the unit basic open on each affine piece.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7) and Definition 27.21.1 (Tag 01OB). Checked against source. -/
theorem finiteChart_restriction
    (L : Line S) [(splitModule L).IsQuasicoherent] :
    ∀ U : S.affineOpens, finiteOpen L ⊓ ((splitModule L).projectiveBundleπ ⁻¹ᵁ
      (U : S.Opens)) = finiteChartOpen L U :=
  finiteChart_restriction_aux L

/-- Localization at the unit generator gives the polynomial ring on the specified ratio.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7) and Definition 27.21.1 (Tag 01OB). Checked against source. -/
theorem finiteChart_polynomial_bijective
    (L : Line S) [(splitModule L).IsQuasicoherent] :
    ∀ i : AffineFrame L, Function.Bijective (chartPolynomialMap i) :=
  finiteChart_polynomial_bijective_aux L

/-- The ratio on the overlap of two affine frames changes by the line transition.
Source: Stacks Project (2026), Lemma 27.8.4 (Tag 01M7) and Definition 27.21.1 (Tag 01OB). Checked against source. -/
theorem finiteChart_overlap
    (L : Line S) [(splitModule L).IsQuasicoherent] :
    ∀ i j : AffineFrame L,
      let V : S.Opens := (i.base : S.Opens) ⊓ j.base
      let W := finiteChartOpen L i.base ⊓ finiteChartOpen L j.base
      ∃ hW : W ≤ (splitModule L).projectiveBundleπ ⁻¹ᵁ V,
        ((splitModule L).projectiveBundle.presheaf.map (homOfLE inf_le_right).op)
          (fibreCoordinate j) =
        ((splitModule L).projectiveBundleπ.appLE V W hW)
          (L.frameCover.cocycle.value i.center j.center V
            (inf_le_left.trans i.subordinate) (inf_le_right.trans j.subordinate)) *
        ((splitModule L).projectiveBundle.presheaf.map (homOfLE inf_le_left).op)
          (fibreCoordinate i) :=
  finiteChart_overlap_aux L

/-- The completion has a projective presentation over the complex field used by map GAGA.
Source: Stacks Project (2026), Proposition 28.27.13 and Lemma 29.44.16 (Tag 087S). Checked against source. -/
theorem completion_isProjective
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    IsProjective (completion X L).hom :=
  completion_isProjective_aux X L

/-- The projective-line charts over the integral base give an integral completion.
Source: Stacks Project (2026), §27.13 (Tag 01ND) and §33.8 (Tag 0364). Checked against source. -/
theorem completion_isIntegral
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    IsIntegral (completion X L).left :=
  completion_isIntegral_aux X L

/-- The projective-line charts over the smooth base give a smooth completion over the field.
Source: Stacks Project (2026), §27.13 (Tag 01ND) and Lemma 29.35.3 (Tag 01V8). Checked against source. -/
theorem completion_isSmooth
    (X : Over (Spec ↧ℂ)) [Smooth X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent] :
    Smooth (completion X L).hom :=
  completion_isSmooth_aux X L

/-- The given analytic section determines a holomorphic map over the base with finite-chart
  coordinates equal to its actual pulled-back frame coefficients.
Source: Serre, GAGA (1956), §2, no. 9 and §3, no. 20, Proposition 16. Checked against source. -/
theorem holomorphic_section_into_completion
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent]
    [IsIntegral (completion X L).left] [Smooth (completion X L).hom]
    [IsProjective (completion X L).hom]
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤)) :
    ∃ F : ComplexPoint X → ComplexPoint (completion X L),
      ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim (completion X L).left) → ℂ)) ω F ∧
      (∀ x, Point.map (projection X L) (F x) = x) ∧
      (∀ (i : AffineFrame L) (x : analyticOpen X i.base),
        (F x.val).underlying ∈ finiteChartOpen L i.base ∧
        Point.evaluate (finiteChartOpen L i.base) (fibreCoordinate i) (F x.val) =
          analyticCoefficient i s x) :=
  holomorphic_section_into_completion_aux X L s

/-- The map supplied by `HodgeLean.Adapters.gagam_algebraize` preserves the projection
  equation and factors through the finite open.
Source: Serre, GAGA (1956), §3, Propositions 13 and 15. Stacks Project (2026), Lemma 33.14.1 (Tag 0478). Checked against source. -/
theorem algebraize_finite_chart_section
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) [(splitModule L).IsQuasicoherent]
    [IsIntegral (completion X L).left] [Smooth (completion X L).hom]
    [IsProjective (completion X L).hom]
    (F : ComplexPoint X → ComplexPoint (completion X L))
    (hF : ContMDiff (modelWithCornersSelf ℂ (Fin (dim X.left) → ℂ))
        (modelWithCornersSelf ℂ (Fin (dim (completion X L).left) → ℂ)) ω F)
    (hbase : ∀ x, Point.map (projection X L) (F x) = x)
    (hfinite : ∀ x, (F x).underlying ∈ finiteOpen L) :
    ∃ f : X ⟶ completion X L, Point.map f = F ∧ f ≫ projection X L = 𝟙 X ∧
      ∃ g : X.left ⟶ (finiteOpen L).toScheme, g ≫ (finiteOpen L).ι = f.left :=
  algebraize_finite_chart_section_aux X L F hF hbase hfinite

/-- An algebraic section of the completion factoring through the finite chart gives
  a line section with the specified pullbacks of the regular affine coordinates.
Source: Stacks Project (2026), §27.6 (Tag 01M1) and Lemma 27.8.4 (Tag 01M7). Checked against source. -/
theorem section_of_finite_chart_factorization
    (X : Over (Spec ↧ℂ)) (L : Line X.left) [(splitModule L).IsQuasicoherent]
    (f : X ⟶ completion X L) (hbase : f ≫ projection X L = 𝟙 X)
    (g : X.left ⟶ (finiteOpen L).toScheme) (hg : g ≫ (finiteOpen L).ι = f.left) :
    ∃ t : Γ(L.module, ⊤), ∀ i : AffineFrame L,
      ∃ hi : (i.base : X.left.Opens) ≤ f.left ⁻¹ᵁ (finiteChartOpen L i.base),
        algebraicCoefficient i t =
          f.left.appLE (finiteChartOpen L i.base) i.base hi (fibreCoordinate i) :=
  section_of_finite_chart_factorization_aux X L f hbase g hg

/-- In each pulled-back frame, the actual normalized global-section comparison evaluates
  the algebraic coefficient on the corresponding open.
Source: Serre, GAGA (1956), §2, no. 9, extension of scalars. Checked against source. -/
theorem analyticCoefficient_analytifyGlobalSection
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) (i : AffineFrame L) (t : Γ(L.module, ⊤))
    (x : analyticOpen X i.base) :
    analyticCoefficient i (analytifyGlobalSection X L.module t) x =
      Point.evaluate i.base (algebraicCoefficient i t) x.val :=
  analyticCoefficient_analytifyGlobalSection_aux X L i t x

/-- Degree-zero comparison is surjective on the actual analytification of every line
  in the smooth integral projective interface.
Source: Serre, GAGA (1956), §3, no. 12, Theorem 1. Checked against source. -/
theorem gagaLineGlobalSectionSurjectivity : GAGALineGlobalSectionSurjectivity :=
  gagaLineGlobalSectionSurjectivity_aux

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.rankTwo_relativeProj
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChart_restriction
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChart_polynomial_bijective
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChart_overlap
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.completion_isProjective
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.completion_isIntegral
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.completion_isSmooth
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.holomorphic_section_into_completion
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.algebraize_finite_chart_section
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.section_of_finite_chart_factorization
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.analyticCoefficient_analytifyGlobalSection
#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.gagaLineGlobalSectionSurjectivity
