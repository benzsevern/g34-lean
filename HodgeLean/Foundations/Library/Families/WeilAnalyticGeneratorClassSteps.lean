module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassStepsProofs

/-! # Class-level steps of an analytic generator

Two fields of `WeilAnalyticGenerator.AnalyticGenerator` read off from the action of a group
endomorphism `a` on rational cohomology, for every complex FLT polarised abelian scheme `X`:

* `rosatiLines_iso_of_classRosatiSkew` (field `rosati`, through `rosatiLineComparison_of_iso`): if
  the degree-one pull-back of `a` is skew for the 2-vector of the class of the polarisation
  (`ClassRosatiSkew`), the signed Rosati lines `(1 × a_±)^* M` and `(a_∓ × 1)^* M` of the Mumford
  bundle `M` are isomorphic. Both lines are trivial on `0 × X` and `X × 0`, their classes agree by
  the skewness, and a line on `X × X` trivial on both axes is determined by its class
  (Birkenhake–Lange, §2.5 and §5.1). It is split into its two steps:
  `rosatiClasses_eq_of_classRosatiSkew` (the classes `rosatiSecondClass` and `rosatiFirstClass` of
  the two signed lines agree) and `rosatiLines_iso_of_class_eq` (seesaw: Rosati lines of group
  endomorphisms with equal classes are isomorphic).
* `polarisationClass_eq_homPullback_of_iso`: naturality of `polarisationClass` along an
  isomorphism that carries the polarisation to a given line (a step of the class hypothesis of the
  HMWC transported generator, `G34PaperHmwcFramedClassSteps.polarisationClass_of_framedCubicAt`).
* `squareRelation_of_homPullback_sq` (field `square`): if the degree-one pull-back of `a` squares to
  `-3`, then `a ∘ a = [-3]` (the rational representation is faithful on endomorphisms), which is
  `SquareRelation`.

Claimed: these implications for every complex FLT polarised abelian scheme. Not claimed: the
converse of either, any base other than `Spec ℂ`, or endomorphisms that are not group
endomorphisms (for those the Rosati lines need not be trivial on the axes). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentation (IsGroupEnd)

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

/-- Class step of `rosatiLines_iso_of_classRosatiSkew`: for a group endomorphism `a` of a complex
polarised abelian scheme whose degree-one pull-back is skew for the class of the polarisation, the
classes on `X ×_ℂ X` of the signed Rosati lines `(1 × a_±)^* M` and `(a_∓ × 1)^* M` agree (both are
the mixed Künneth forms `E(x, a_± y)` and `E(a_∓ x, y)`, equal because `a' = -a`). Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (the class of a line bundle is
its Riemann form), §2.4 (the Mumford bundle and `φ_L`) and §5.1 (Rosati involution); citation not
checked against the text. G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141; checked against
source). -/
theorem rosatiClasses_eq_of_classRosatiSkew {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : IsGroupEnd X a.left) (hskew : ClassRosatiSkew X a)
    (positive : Bool) :
    rosatiSecondClass X (signedGenerator X a positive) =
      rosatiFirstClass X (signedGenerator X a (!positive)) :=
  WeilAnalyticGeneratorClassStepsProofs.rosatiClasses_eq_of_classRosatiSkew_aux X a ha hskew
    positive

/-- The two signed cases of `rosatiClasses_eq_of_classRosatiSkew` read off at once. -/
example {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (a : Over.mk X.f ⟶ Over.mk X.f)
    (ha : IsGroupEnd X a.left) (hskew : ClassRosatiSkew X a) :
    rosatiSecondClass X (signedGenerator X a true) =
      rosatiFirstClass X (signedGenerator X a false) :=
  rosatiClasses_eq_of_classRosatiSkew X a ha hskew true

/-- Seesaw step of `rosatiLines_iso_of_classRosatiSkew`: for group endomorphisms `b` and `c` of a
complex polarised abelian scheme, the lines `(1 × b)^* M` and `(c × 1)^* M` on `X ×_ℂ X` are trivial
on `0 × X` and `X × 0`, so they are isomorphic as soon as their classes agree. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.5 (`Pic⁰` of a product, seesaw)
and §2.1 (`NS(X)` is torsion-free, so a line with zero rational class lies in `Pic⁰`); citation not
checked against the text. Serre, *GAGA*, Ann. Inst. Fourier 6 (1956), §3, no. 12, Theorem 2
(analytic and algebraic isomorphism classes of lines agree); citation not checked against the text.
-/
theorem rosatiLines_iso_of_class_eq {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (b c : Over.mk X.f ⟶ Over.mk X.f) (hb : IsGroupEnd X b.left) (hc : IsGroupEnd X c.left)
    (h : rosatiSecondClass X b = rosatiFirstClass X c) :
    Nonempty (rosatiSecondLine X b ≅ rosatiFirstLine X c) :=
  WeilAnalyticGeneratorClassStepsProofs.rosatiLines_iso_of_class_eq_aux X b c hb hc h

/-- With the class step, the seesaw step gives the signed Rosati lines for the positive sign. -/
example {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (a : Over.mk X.f ⟶ Over.mk X.f)
    (ha : IsGroupEnd X a.left) (hn : IsGroupEnd X (signedGenerator X a false).left)
    (hskew : ClassRosatiSkew X a) :
    Nonempty (rosatiSecondLine X (signedGenerator X a true) ≅
      rosatiFirstLine X (signedGenerator X a false)) :=
  rosatiLines_iso_of_class_eq X _ _ ha hn (rosatiClasses_eq_of_classRosatiSkew X a ha hskew true)

/-- For a group endomorphism `a` of a complex polarised abelian scheme whose degree-one pull-back is
skew for the class of the polarisation, the signed Rosati lines of `a` on `X ×_ℂ X` are isomorphic.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.5 (a line bundle on a
product trivial on both axes is determined by its class, through the seesaw and
`Pic⁰(X × X) = Pic⁰ X × Pic⁰ X`) and §5.1 (Rosati involution); citation not checked against the
text. G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141; checked against source). -/
theorem rosatiLines_iso_of_classRosatiSkew {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : IsGroupEnd X a.left) (hskew : ClassRosatiSkew X a)
    (positive : Bool) :
    Nonempty (rosatiSecondLine X (signedGenerator X a positive) ≅
      rosatiFirstLine X (signedGenerator X a (!positive))) :=
  WeilAnalyticGeneratorClassStepsProofs.rosatiLines_iso_of_classRosatiSkew_aux X a ha hskew positive

/-- Naturality of the polarisation class: when an isomorphism `e : X ≅ Y` onto a smooth projective
integral complex scheme carries the polarisation of `X` to a line `N` on `Y`, the class of the
polarisation of `X` is the pull-back by `e` of the rational Chern class of `N`. Source: Voisin,
*Hodge Theory and Complex Algebraic Geometry I* (2002), §11.2 (the first Chern class is natural
under pull-back; citation not checked against the text); Hatcher, *Algebraic Topology* (2002), §3.1
(induced maps on cohomology). -/
theorem polarisationClass_eq_homPullback_of_iso {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) {Y : Over (Spec (CommRingCat.of ℂ))} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (e : Over.mk X.f ≅ Y)
    (N : Curves.Picard.LineBundles.Line Y.left)
    (hN : Nonempty ((Scheme.Modules.pullback e.inv.left).obj X.pol ≅ N.module)) :
    haveI := FLTComplexAdapters.isIntegral_left X
    haveI := FLTComplexAdapters.isProjective_hom X
    polarisationClass X = homPullback e.hom 2
      (LefschetzOneOne.rationalChernClass Y
        (LefschetzOneOne.StageTwo.analytifiedPicardClass Y N)) :=
  WeilAnalyticGeneratorClassStepsProofs.polarisationClass_eq_homPullback_of_iso_aux X e N hN

/-- The naturality step: the class of the polarisation is a pull-back by `e`. -/
example {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) {Y : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (e : Over.mk X.f ≅ Y)
    (N : Curves.Picard.LineBundles.Line Y.left)
    (hN : Nonempty ((Scheme.Modules.pullback e.inv.left).obj X.pol ≅ N.module)) :
    haveI := FLTComplexAdapters.isIntegral_left X
    haveI := FLTComplexAdapters.isProjective_hom X
    ∃ c : HQ Y 2, polarisationClass X = homPullback e.hom 2 c := by
  haveI := FLTComplexAdapters.isIntegral_left X
  haveI := FLTComplexAdapters.isProjective_hom X
  exact ⟨_, polarisationClass_eq_homPullback_of_iso X e N hN⟩

/-- A group endomorphism of a complex polarised abelian scheme whose degree-one pull-back squares to
`-3` satisfies `a² + [3] = 0` on complex points. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §1.2 (the rational representation `End(X) → End(H₁(X, ℚ))` is injective;
citation not checked against the text). G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141;
checked against source). -/
theorem squareRelation_of_homPullback_sq {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : IsGroupEnd X a.left)
    (hsq : haveI := FLTComplexAdapters.isIntegral_left X
      haveI := FLTComplexAdapters.isProjective_hom X
      homPullback a 1 ∘ₗ homPullback a 1 = (-3 : ℚ) • LinearMap.id) :
    SquareRelation X (Point.map a) :=
  WeilAnalyticGeneratorClassStepsProofs.squareRelation_of_homPullback_sq_aux X a ha hsq

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.rosatiClasses_eq_of_classRosatiSkew
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.rosatiLines_iso_of_class_eq
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.rosatiLines_iso_of_classRosatiSkew
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.polarisationClass_eq_homPullback_of_iso
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.squareRelation_of_homPullback_sq
