module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusProofs

/-! # The flat ideal of an embedded framed chart

Implication from the degree Grassmannian map and a fixed Hilbert polynomial
on coefficient-detecting tests to the flat ideal on a principal open.
The relative group operations, sections and framing enter at the next step.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

/-- The evaluated degree ideal is flat on a principal open through the
specified point, and it specializes to the evaluated kernel at each retained test.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3 and §5 Theorem 5.2, property (F).
Source: G34 v1.5, `subsec:moduli`, lines 149–151, and `lem:locus`, lines 357–359
of `weil-qsqrt3-v1.5.tex` (checked against source).
Falsifier: `dualNumber_residue_fails_to_detect` tests the residue evaluation of
ℂ[ε]/(ε²), which kills ε while the identity cannot factor through the closed
subscheme cut out by ε. The two-point check
`centre_only_family_fails_evaluationsOver` also rejects repeating the centre. -/
theorem exists_hilbertChartIdeal_flat
    {R W : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {n d k : ℕ} (hd : 0 < d) (P : Polynomial ℚ)
    (i : coefficientSpec R ⟶ projectiveDegreeGrassmannian n d k)
    (q : W → R →ₐ[ℂ] ℂ) (w₀ : W)
    (hdetect : ∀ r : R, (∀ w : W, q w r = 0) → r = 0)
    (hpoly : ∀ w : W, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace n) (coefficientSpec ℂ) (projectiveDegreeTwist n) P
      (grassmannianLocusDegreeIdeal (coefficientSpecMap (q w) ≫ i))) :
    ∃ (s : R) (_ : q w₀ s ≠ 0)
      (J : (Product (degreeProjectiveSpace n)
        (coefficientSpec (Localization.Away s))).IdealSheafData)
      (q' : {w : W // q w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ),
      J = grassmannianLocusDegreeIdeal
        (coefficientSpecMap (IsScalarTower.toAlgHom ℂ R (Localization.Away s)) ≫ i) ∧
      Flat (J.subschemeι ≫
        pullback.snd (degreeProjectiveSpace n).hom (coefficientSpec (Localization.Away s)).hom) ∧
      EvaluationsOver (IsScalarTower.toAlgHom ℂ R (Localization.Away s)) (fun w ↦ q w.val) q' ∧
      ∀ w, J.comap (productMap (degreeProjectiveSpace n) (coefficientSpecMap (q' w))) =
        grassmannianLocusDegreeIdeal (coefficientSpecMap (q w.val) ≫ i) :=
  EmbeddedFramedLocusProofs.exists_hilbertChartIdeal_flat_aux hd P i q w₀ hdetect hpoly

#print axioms exists_hilbertChartIdeal_flat

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
