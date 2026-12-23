module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningProofs

/-! # Projective flattening in a fixed Hilbert polynomial

Implication from a closed family in complex projective space over a Noetherian
base to a universal locally closed stratum.
The stratum describes flat pullbacks through arbitrary test schemes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The fixed-polynomial stratum is closed in an open subscheme and represents
the flat fixed-polynomial families obtained from the given ideal. The same
factorizations are tested by a finite interval of high-twist ranks.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3. -/
theorem projectiveFlatteningStratum_factor (n : ℕ) {S : Over (Spec ↧ℂ)} [CompactSpace S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ) :
    ∃ D E : ℕ, D ≤ E ∧
      ∃ (V : S.left.Opens) (I : V.toScheme.IdealSheafData),
        ∀ (T : Over (Spec ↧ℂ)) (g : T ⟶ S),
          let factors := ∃! h : T.left ⟶ I.subscheme, h ≫ I.subschemeι ≫ V.ι = g.left
          (factors ↔ IsFixedHilbertFamily (degreeProjectiveSpace n) T
            (projectiveDegreeTwist n) P (J.comap (productMap (degreeProjectiveSpace n) g))) ∧
          (factors ↔ ∀ d ∈ Finset.Icc D E,
            IsEmpty T.left ∨ ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧
              f5_IsLocallyFreeOfRank r
                ((Scheme.Modules.pullback g.left).obj (projectiveFlatteningSections n J d))) :=
  ProjectiveFlatteningProofs.projectiveFlatteningStratum_factor_aux n J P

#print axioms projectiveFlatteningStratum_factor

end HodgeLean.Foundations.Library.Hilbert
