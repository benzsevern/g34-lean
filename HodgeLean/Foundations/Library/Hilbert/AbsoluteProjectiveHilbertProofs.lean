module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.AbsoluteProjectiveHilbertStepsProofs

/-! # Proof target for the absolute Hilbert scheme of projective space

The inherited route applies `AbsoluteProjectiveHilbertStepsProofs.absoluteProjectiveHilbert_of_extension`
to `AbsoluteProjectiveHilbertStepsProofs.fixedHilbert_universal_of_affineNoetherian`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace AbsoluteProjectiveHilbertProofs

/-- Body of `absoluteProjectiveHilbert`. -/
theorem absoluteProjectiveHilbert_aux (N : ℕ) (P : Polynomial ℚ) :
    ∃ (H : Over (Spec ↧ℂ)) (_ : IsProjective H.hom)
      (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op H)),
      ∀ (T : Over (Spec ↧ℂ))
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val := by
  exact AbsoluteProjectiveHilbertStepsProofs.absoluteProjectiveHilbert_of_extension N P
    (fun H _ Z hZ =>
      AbsoluteProjectiveHilbertStepsProofs.fixedHilbert_universal_of_affineNoetherian N P H Z hZ)

#print axioms absoluteProjectiveHilbert_aux

end AbsoluteProjectiveHilbertProofs

end HodgeLean.Foundations.Library.Hilbert
