module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamilyDefs
public import HodgeLean.Foundations.Algebraic.ConstantRankDefs
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafQuot

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Algebraic.ConstantRank (FiniteLocallyFree fibreLinearMap)

namespace AlgebraicGeometry.Scheme.Modules

/-- The degree-zero comparison across a commuting square, obtained by
pulling back the counit and transposing along the upper projection.
Source: Stacks Project, Cohomology, Remark 20.28.3 (Tag 08HY), ordinary adjunction analogue. -/
def pushforwardBaseChangeMap.{u} {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules) :
    (pullback b).obj ((pushforward p).obj M) ⟶
      (pushforward p').obj ((pullback a).obj M) :=
  let e := pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm
  ((pullbackPushforwardAdjunction p').homEquiv _ _)
    (e.hom.app ((pushforward p).obj M) ≫
      (pullback a).map ((pullbackPushforwardAdjunction p).counit.app M))

example {X Y : Scheme.{0}} (p : X ⟶ Y) (M : X.Modules) :
    (pullback (𝟙 Y)).obj ((pushforward p).obj M) ⟶
      (pushforward p).obj ((pullback (𝟙 X)).obj M) :=
  pushforwardBaseChangeMap p p (𝟙 X) (𝟙 Y) (by rw [Category.comp_id, Category.id_comp]) M

end AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

open CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product)

/-- The restriction arrow on the ambient product, before taking relative
sections, for a supplied twist and an embedded subscheme.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, Hilbert-to-Quot construction. -/
def hilbertTwistRestriction {X T : Over (Spec ↧ℂ)}
    (I : (Product X T).IdealSheafData) (L : X.left.Modules) :=
  (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
    ((Scheme.Modules.pullback (pullback.fst X.hom T.hom)).obj L)

example {X T : Over (Spec ↧ℂ)} (I : (Product X T).IdealSheafData) (L : X.left.Modules) :
    let M := (Scheme.Modules.pullback (pullback.fst X.hom T.hom)).obj L
    M ⟶ (Scheme.Modules.pushforward I.subschemeι).obj
      ((Scheme.Modules.pullback I.subschemeι).obj M) :=
  hilbertTwistRestriction I L

end HodgeLean.Foundations.Library.Hilbert
