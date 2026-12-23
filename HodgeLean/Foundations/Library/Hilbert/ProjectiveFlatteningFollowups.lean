module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFollowupsProofs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-! # These signatures record the two high-degree comparison and stratification inputs from Unit 6.
-/

/-- The fixed immersion has invertible ambient comparison in high degrees.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §3 Lemma 3.1, checked against source. -/
theorem projectiveFlattening_ambientBaseChangeEventually_of_stratum
    (n : ℕ) {S T : Over (Spec ↧ℂ)}
    [IsAffine S.left] [IsLocallyNoetherian S.left]
    [IsAffine T.left] [IsLocallyNoetherian T.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (g : T ⟶ S) [IsImmersion g.left] :
    ∃ D : ℕ, ∀ d ≥ D,
      let X := degreeProjectiveSpace n
      let p := Limits.pullback.snd X.hom S.hom
      let q := Limits.pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ Limits.pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      IsIso (Scheme.Modules.pushforwardBaseChangeMap p q (productMap X g) g.left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm F) :=
  ProjectiveFlatteningFollowupsProofs.projectiveFlattening_ambientBaseChangeEventually_of_stratum_aux n J g

#print axioms projectiveFlattening_ambientBaseChangeEventually_of_stratum

/-- Cover the base by finitely many reduced affine flat strata.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3(C), checked against source. -/
theorem projectiveFlattening_exists_finite_reduced_affine_flat_strata
    (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ (m : ℕ) (T : Fin m → Over (Spec ↧ℂ)) (g : ∀ i, T i ⟶ S),
      (∀ i, IsAffine (T i).left ∧ IsLocallyNoetherian (T i).left ∧
        IsReduced (T i).left ∧ IsImmersion (g i).left ∧
        Flat ((J.comap (productMap (degreeProjectiveSpace n) (g i))).subschemeι ≫
          Limits.pullback.snd (degreeProjectiveSpace n).hom (T i).hom)) ∧
      ∀ x : S.left, ∃ (i : Fin m) (y : (T i).left), (g i).left y = x :=
  ProjectiveFlatteningFollowupsProofs.projectiveFlattening_exists_finite_reduced_affine_flat_strata_aux n J

#print axioms projectiveFlattening_exists_finite_reduced_affine_flat_strata

end HodgeLean.Foundations.Library.Hilbert
