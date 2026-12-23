module

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertRepresentationDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (productMap)
open HodgeLean.Foundations.Program.G34Native (RelativeHilbertRepresentative)

namespace HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentationInputs

local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- The projective-space Hilbert representative with its universal family on all test schemes.
Source: Nitsure (2005), arXiv:math/0504590v1, §5, Theorem 5.1. -/
def AbsoluteProjectiveHilbert : Prop :=
  ∀ (N : ℕ) (P : Polynomial ℚ),
    ∃ (H : Over CSpec) (_ : IsProjective H.hom)
      (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op H)),
      ∀ (T : Over CSpec)
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val

/-- The relative Hilbert representative of a closed subscheme of a product with projective
space, constructed from the absolute representative by base change and containment.
Source: Nitsure (2005), arXiv:math/0504590v1, §5, Theorem 5.1 and the closed-subscheme reduction. -/
abbrev RelativeHilbertOfClosedEmbedding :=
  AbsoluteProjectiveHilbert →
  ∀ (S : Over CSpec) [IsLocallyNoetherian S.left] {X : Scheme.{0}} (f : X ⟶ S.left)
    (N : ℕ) (pol : X ⟶ (degreeProjectiveSpace N).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (_ : IsClosedImmersion (pullback.lift f pol hover)) (P : Polynomial ℚ),
    RelativeHilbertRepresentative f (fun d ↦ (Scheme.Modules.pullback pol).obj
      (projectiveDegreeTwist N d)) P

#print axioms AbsoluteProjectiveHilbert
#print axioms RelativeHilbertOfClosedEmbedding

end HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentationInputs
