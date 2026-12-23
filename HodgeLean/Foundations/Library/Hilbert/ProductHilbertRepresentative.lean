module

public import HodgeLean.Foundations.Library.Hilbert.ProductHilbertRepresentativeProofs

/-! # Base change of the projective-space Hilbert scheme (H-hilb U8)

An absolute representative supplies a relative representative for the product of
projective space with a complex base, with twists pulled back from projective space.
U9 and U10 use this product representative in the U11 closed-embedding reduction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (productMap)
open HodgeLean.Foundations.Program.G34Native (RelativeHilbertRepresentative)

namespace HodgeLean.Foundations.Library.Hilbert

open RelativeHilbertPresentationInputs

/-- The absolute projective-space Hilbert representative supplies the representative of its product
with a complex base. Source: Nitsure, Construction of Hilbert and Quot Schemes (2005),
arXiv:math/0504590v1, §5, Theorem 5.1 (citation not checked against the text); application in G34 v1.5,
Lemma 6.1, proof (checked against source). -/
theorem productHilbertRepresentative (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) (N : ℕ) (P : Polynomial ℚ) :
    Nonempty (RelativeHilbertRepresentative
      (pullback.fst S.hom (degreeProjectiveSpace N).hom)
      (fun d ↦ (Scheme.Modules.pullback (pullback.snd S.hom (degreeProjectiveSpace N).hom)).obj
        (projectiveDegreeTwist N d)) P) :=
  ProductHilbertRepresentativeProofs.productHilbertRepresentative_aux absolute S N P

/-- The canonical comparison commutes with the two maps induced by a test morphism.
Source: Mathlib, `CategoryTheory.Limits.pullback.hom_ext` and pullback-map projections. -/
theorem productHilbertComparison_naturality {S : Over (Spec ↧ℂ)} (N : ℕ) {T U : Over S.left}
    (g : T ⟶ U) :
    (ProductHilbertPullback.comparison S N T.hom).hom ≫
      productMap (degreeProjectiveSpace N) (ProductHilbertPullback.overGroundMap g) =
      (pullback.map (ProductHilbertPullback.projection S N) T.hom
        (ProductHilbertPullback.projection S N) U.hom (𝟙 _) g.left (𝟙 _) (by simp) (by simp only [Category.comp_id, Over.w])) ≫ (ProductHilbertPullback.comparison S N U.hom).hom :=
  ProductHilbertRepresentativeProofs.productHilbertComparison_naturality_aux N g

#print axioms productHilbertComparison_naturality
#print axioms productHilbertRepresentative

end HodgeLean.Foundations.Library.Hilbert
