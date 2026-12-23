module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.DivisorPullbackSquares

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

open Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.LineBundles (ideal_parameter_square)

/-- The canonical section comparison for the closed family and its pulled-back twist.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §3 Lemma 3.1. -/
def projectiveFlatteningSectionComparison (n : ℕ) {S T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (g : T ⟶ S) (d : ℕ) :
    (Scheme.Modules.pullback g.left).obj (projectiveFlatteningSections n J d) ⟶
      projectiveFlatteningSections n (J.comap (productMap (degreeProjectiveSpace n) g)) d := by
  let X := degreeProjectiveSpace n
  let a := productMap X g
  let K := J.comap a
  let c := (J.comapIso a).hom ≫ pullback.snd a J.subschemeι
  let p := J.subschemeι ≫ pullback.snd X.hom S.hom
  let q := K.subschemeι ≫ pullback.snd X.hom T.hom
  let j := J.subschemeι ≫ pullback.fst X.hom S.hom
  let k := K.subschemeι ≫ pullback.fst X.hom T.hom
  have hc : c ≫ J.subschemeι = K.subschemeι ≫ a := by
    dsimp only [c, K]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, J.comapIso_hom_fst]
  have ha : a ≫ pullback.fst X.hom S.hom = pullback.fst X.hom T.hom := by
    simp [a, productMap]
  have hj : c ≫ j = k := by
    rw [show c ≫ j = (c ≫ J.subschemeι) ≫ pullback.fst X.hom S.hom from
      (Category.assoc _ _ _).symm, hc, Category.assoc, ha]
  let M := projectiveDegreeTwist n d
  let e := (Scheme.Modules.pullbackComp c j ≪≫ Scheme.Modules.pullbackCongr hj).app M
  exact pushforwardBaseChangeMap p q c g.left (ideal_parameter_square X g J).w.symm
    ((Scheme.Modules.pullback j).obj M) ≫ (Scheme.Modules.pushforward q).map e.hom

/-- Geometric-point tests of the canonical comparison in one degree.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3, step (C). -/
def projectiveFlatteningGeometricComparison (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec ↧ℂ)
    (t : Over.mk s ⟶ S), IsIso (projectiveFlatteningSectionComparison n J t d)

#print axioms projectiveFlatteningSectionComparison
#print axioms projectiveFlatteningGeometricComparison

end HodgeLean.Foundations.Library.Hilbert
