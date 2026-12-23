module

public import HodgeLean.Foundations.Program.FoundationVocabDefs
public import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjDefs
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_TwoChartCechSectionsOf
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

@[expose] public section

/-! # Translation stabilizers and Cartier characters over a scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization

open HodgeLean.Foundations.Program
open PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

/-- Bundle the group structure of a relative abelian scheme.
Source: Mathlib v4.36.0, `CategoryTheory.Grp` and `CategoryTheory.GrpObj`. -/
def asGroup {S : Scheme.{u}} (A : RelativeAbelianScheme S) : Grp (Over S) :=
  @Grp.mk (Over S) _ _ A.total A.group

/-- The universal point and the base change of `x` add to the translation map to `A`.
Source: Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2021 revision),
Construction 1.3.2.7 (checked against source). -/
def translateAlong {S : Scheme.{u}} {A T : Over S} [GrpObj A] (x : T ⟶ A) :
    pullback A.hom T.hom ⟶ A.left :=
  let V := Over.mk (pullback.snd A.hom T.hom ≫ T.hom)
  let a : V ⟶ A := Over.homMk (pullback.fst A.hom T.hom) pullback.condition
  let q : V ⟶ T := Over.homMk (pullback.snd A.hom T.hom) rfl
  (a * (q ≫ x)).left

/-- Membership in the translation kernel on a test scheme over the base.
Source: Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2021 revision),
Construction 1.3.2.7 (checked against source). -/
def Stabilizes {S : Scheme.{u}} {A T : Over S} [GrpObj A] (L : A.left.Modules)
    (x : T ⟶ A) : Prop :=
  Scheme.Modules.LocallyIsoOver (pullback.snd A.hom T.hom)
    ((Scheme.Modules.pullback (translateAlong x)).obj L)
    ((Scheme.Modules.pullback (pullback.fst A.hom T.hom)).obj L)

/-- Test-scheme representation of the translation kernel by a morphism `i`: a test point
factors through `i` exactly when it stabilizes `L`. This describes only the image of `i` on
test points. Injectivity of `i` (that it is a monomorphism, so that `K` is a subobject) is not
part of this definition; callers that treat `i` as an inclusion supply it as a separate hypothesis.
Source: Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2021 revision),
Corollary 1.3.1.12 and Construction 1.3.2.7 (checked against source). -/
def RepresentsStabilizer {S : Scheme.{u}} {A K : Over S} [GrpObj A]
    (L : A.left.Modules) (i : K ⟶ A) : Prop :=
  ∀ ⦃T : Over S⦄ (x : T ⟶ A), (∃ y : T ⟶ K, y ≫ i = x) ↔ Stabilizes L x

/-- Ampleness on every geometric fibre, using the existing field test by sections.
Source: Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2021 revision),
Proposition 1.3.2.15 (checked against source). -/
def GeometricallyAmple {S : Scheme.{u}} (A : Over S) (L : A.left.Modules) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ S),
    IsAmpleBySections ((Scheme.Modules.pullback (pullback.fst A.hom s)).obj L)
      (pullback.snd A.hom s)

/-- For an ample line on a geometric fibre, its degree in the polarization convention is `h⁰`.
Source: Mumford, *Abelian Varieties* (1970), §16 and §23, proof of Theorem 4 (checked against source). -/
def geometricDegree {S : Scheme.{u}} (A : Over S) (L : A.left.Modules)
    (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ S) : ℕ :=
  let M := (Scheme.Modules.pullback (pullback.fst A.hom s)).obj L
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (pullback.snd A.hom s) M ⊤
  Module.finrank k Γ(M, ⊤)

/-- A character of `G_T` with values in global units, natural in test schemes over `T`.
Source: Chai, Conrad and Oort, *Complex Multiplication and Lifting Problems* (2014),
Remark 1.4.1.2 (checked against source). -/
structure Character {S : Scheme.{u}} (G : Grp (Over S)) (T : Over S) where
  evaluate : ∀ ⦃U : Over S⦄, (U ⟶ T) → (U ⟶ G.X) →* Γ(U.left, ⊤)ˣ
  natural : ∀ ⦃U V : Over S⦄ (v : V ⟶ U) (u : U ⟶ T) (g : U ⟶ G.X),
    evaluate (v ≫ u) (v ≫ g) = Units.map v.left.appTop.hom (evaluate u g)

/-- A group scheme represents the character functor if its pointwise evaluation is natural,
multiplicative and bijective.
Source: Chai, Conrad and Oort, *Complex Multiplication and Lifting Problems* (2014),
Remark 1.4.1.2 (checked against source). -/
structure CartierDuality {S : Scheme.{u}} (G D : Grp (Over S)) where
  character : ∀ ⦃T : Over S⦄, (T ⟶ D.X) → Character G T
  natural : ∀ ⦃T U V : Over S⦄ (y : T ⟶ D.X) (v : U ⟶ T) (u : V ⟶ U) (g : V ⟶ G.X),
    (character (v ≫ y)).evaluate u g = (character y).evaluate (u ≫ v) g
  map_one : ∀ ⦃T U : Over S⦄ (u : U ⟶ T) (g : U ⟶ G.X),
    (character (1 : T ⟶ D.X)).evaluate u g = 1
  map_mul : ∀ ⦃T U : Over S⦄ (y z : T ⟶ D.X) (u : U ⟶ T) (g : U ⟶ G.X),
    (character (y * z)).evaluate u g =
      (character y).evaluate u g * (character z).evaluate u g
  bijective : ∀ T : Over S, Function.Bijective (@character T)

#print axioms asGroup
#print axioms translateAlong
#print axioms Stabilizes
#print axioms RepresentsStabilizer
#print axioms GeometricallyAmple
#print axioms geometricDegree
#print axioms Character
#print axioms CartierDuality

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
