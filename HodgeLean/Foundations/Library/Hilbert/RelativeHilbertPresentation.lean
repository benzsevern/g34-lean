module

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentationProofs

/-! # Inputs for relative Hilbert representability over the projective presentation

The U11 input starts with a closed embedding and the U7 absolute Hilbert supplier.
The containment locus and
closed-embedding comparison are the planned U11 proof route.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (productMap)
open HodgeLean.Foundations.Program.G34Native (RelativeHilbertRepresentative)

namespace HodgeLean.Foundations.Library.Hilbert

open RelativeHilbertPresentationInputs

/-- Projective-space Hilbert representability, with the original fixed-polynomial statement.
Source: Nitsure (2005), arXiv:math/0504590v1, §5, Theorem 5.1. -/
theorem absoluteProjectiveHilbert_input (N : ℕ) (P : Polynomial ℚ) :
    ∃ (H : Over (Spec ↧ℂ)) (_ : IsProjective H.hom)
      (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op H)),
      ∀ (T : Over (Spec ↧ℂ))
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val :=
  RelativeHilbertPresentationProofs.absoluteProjectiveHilbert_input_aux N P

/-- U11. Existence of the relative Hilbert scheme of a closed subscheme of projective space
over a locally Noetherian complex base, with twists induced by the fixed embedding.
Source: Nitsure (2005), arXiv:math/0504590v1, §5, Theorem 5.1 and the closed-subscheme reduction. -/
theorem exists_relativeHilbertRepresentative_of_closedEmbedding
    (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left] {X : Scheme.{0}} (f : X ⟶ S.left)
    (N : ℕ) (pol : X ⟶ (degreeProjectiveSpace N).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (hemb : IsClosedImmersion (pullback.lift f pol hover)) (P : Polynomial ℚ) :
    Nonempty (RelativeHilbertRepresentative f
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist N d)) P) :=
  RelativeHilbertPresentationProofs.exists_relativeHilbertRepresentative_of_closedEmbedding_aux
    absolute S f N pol hover hemb P

/-- The U11 representative chosen from its existence. Its fields specify projectivity,
the universal family and the representing property.
Source: Nitsure (2005), arXiv:math/0504590v1, §5, Theorem 5.1. -/
noncomputable def relativeHilbertRepresentative_of_closedEmbedding
    (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left] {X : Scheme.{0}} (f : X ⟶ S.left)
    (N : ℕ) (pol : X ⟶ (degreeProjectiveSpace N).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (hemb : IsClosedImmersion (pullback.lift f pol hover)) (P : Polynomial ℚ) :
    RelativeHilbertRepresentative f
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist N d)) P :=
  Classical.choice (exists_relativeHilbertRepresentative_of_closedEmbedding absolute S f N pol hover hemb P)

#print axioms absoluteProjectiveHilbert_input
#print axioms relativeHilbertRepresentative_of_closedEmbedding

/-- Existence of the fixed-polynomial relative Hilbert representative for the supplied embedding.
Source: G34 v1.5, Lemma 6.1, proof, first paragraph. Nitsure, Construction of Hilbert and Quot
Schemes (2005), arXiv:math/0504590v1, §5, Theorems 5.1 and 5.3 and Lemma 5.4(ii), checked against source. -/
theorem exists_relativeHilbertRepresentative_of_absolute (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left] {X : Scheme.{0}} (f : X ⟶ S.left)
    (N : ℕ) (pol : X ⟶ (degreeProjectiveSpace N).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (hemb : IsClosedImmersion (pullback.lift f pol hover)) (P : Polynomial ℚ) :
    Nonempty (RelativeHilbertRepresentative f
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist N d)) P) :=
  RelativeHilbertPresentationProofs.exists_relativeHilbertRepresentative_of_absolute_aux
    absolute S f N pol hover hemb P

/-- Choose the fixed-polynomial relative Hilbert representative of the given closed embedding.
Source: G34 v1.5, Lemma 6.1, proof, first paragraph. Nitsure, Construction of Hilbert and Quot
Schemes (2005), arXiv:math/0504590v1, §5, Theorems 5.1 and 5.3 and Lemma 5.4(ii), checked against source. -/
-- choice-def: The projective scheme, universal family and representing property are fields of the chosen representative.
noncomputable def relativeHilbertRepresentative_of_absolute (absolute : AbsoluteProjectiveHilbert)
    (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left] {X : Scheme.{0}} (f : X ⟶ S.left)
    (N : ℕ) (pol : X ⟶ (degreeProjectiveSpace N).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (hemb : IsClosedImmersion (pullback.lift f pol hover)) (P : Polynomial ℚ) :
    RelativeHilbertRepresentative f
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist N d)) P :=
  Classical.choice (exists_relativeHilbertRepresentative_of_absolute absolute S f N pol hover hemb P)

#print axioms exists_relativeHilbertRepresentative_of_absolute
#print axioms relativeHilbertRepresentative_of_absolute

end HodgeLean.Foundations.Library.Hilbert
