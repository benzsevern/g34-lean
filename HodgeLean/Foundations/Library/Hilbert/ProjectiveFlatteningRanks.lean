module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksProofs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-! # High-degree section comparison and ranks in projective flattening -/

/-- The original section comparison is an isomorphism at every geometric point
in a uniform high-degree range.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3, step (C). -/
theorem projectiveFlattening_fibreSectionsEventually (n : ℕ)
    {S : Over (Spec ↧ℂ)} [CompactSpace S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D, projectiveFlatteningGeometricComparison n J d :=
  ProjectiveFlatteningRanksProofs.projectiveFlattening_fibreSectionsEventually_aux n J

#print axioms projectiveFlattening_fibreSectionsEventually

/-- The intrinsic sections of a flat test family have the specified rank and
commute with geometric specialization in uniformly high degree.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §3 Lemma 3.2 and Theorem 3.7, and §4 Theorem 4.3. -/
theorem projectiveFlattening_flatTestSectionsEventually (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ))
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D, projectiveFlatteningGeometricComparison n J d ∧
        (IsEmpty T.left ∨ ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧
          f5_IsLocallyFreeOfRank r (projectiveFlatteningSections n J d)) :=
  ProjectiveFlatteningRanksProofs.projectiveFlattening_flatTestSectionsEventually_aux n P

#print axioms projectiveFlattening_flatTestSectionsEventually

/-- One high-degree bound for the canonical ambient comparison at every residue point.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §3 Lemma 3.1 and §4 Theorem 4.3(C), checked against source. -/
theorem projectiveFlattening_ambientResidueSectionsEventually (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
  ∃ D : ℕ, ∀ d ≥ D, ∀ x : S.left,
    let X := degreeProjectiveSpace n
    let t : Over.mk (S.left.fromSpecResidueField x ≫ S.hom) ⟶ S :=
      Over.homMk (S.left.fromSpecResidueField x) rfl
    let a := productMap X t
    let p := pullback.snd X.hom S.hom
    let q := pullback.snd X.hom (S.left.fromSpecResidueField x ≫ S.hom)
    let F := (Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj
        (projectiveDegreeTwist n d))
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p q a t.left
      (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X t).w.symm F) :=
  ProjectiveFlatteningRanksProofs.projectiveFlattening_ambientResidueSectionsEventually_aux n J

#print axioms projectiveFlattening_ambientResidueSectionsEventually

end HodgeLean.Foundations.Library.Hilbert
