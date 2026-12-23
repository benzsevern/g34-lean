module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputsProofs
public import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
public import HodgeLean.Foundations.LefschetzOneOne.Sequence
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs
public import HodgeLean.Foundations.GeometricIntegralitySchemes
public import HodgeLean.Foundations.SegreProjective

/-! # The classes of the two Rosati lines on `X ×_ℂ X`

Vocabulary for the split of `WeilAnalyticGeneratorClassSteps.rosatiLines_iso_of_classRosatiSkew`:
the rational first Chern class on `X ×_ℂ X` of a line on `pullback X.f X.f` (`productLineClass`,
through `analytifiedPicardClass` and `rationalChernClass`), and the classes of the lines
`rosatiSecondLine X b = (1 × b)^* M` and `rosatiFirstLine X c = (c × 1)^* M` of the Mumford bundle
`M` (`rosatiSecondClass`, `rosatiFirstClass`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.RealDefs HodgeLean.Foundations

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

/-- The rational first Chern class on `X ×_ℂ X` of a line on `pullback X.f X.f`; the product is
integral, smooth and projective over `ℂ`. Source: Voisin, *Hodge Theory and Complex Algebraic
Geometry I* (2002), Theorem 11.32 (citation not checked against the text), through
`rationalChernClass` and `analytifiedPicardClass`; Stacks Project, Tag 05P3
(`isIntegral_pullback_of_isAlgClosed`) and `spec_g3c_isProjective_pullback` for the product. -/
def productLineClass {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (N : Curves.Picard.LineBundles.Line (pullback X.f X.f)) :
    HQ (Over.mk (pullback.fst X.f X.f ≫ X.f)) 2 :=
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
  haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  LefschetzOneOne.rationalChernClass _ (LefschetzOneOne.StageTwo.analytifiedPicardClass _ N)

/-- The class on `X ×_ℂ X` of the line `rosatiSecondLine X b = (1 × b)^* M`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
`WeilAnalyticGenerator.rosatiSecondLine`, `productLineClass`. -/
def rosatiSecondClass {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (b : Over.mk X.f ⟶ Over.mk X.f) : HQ (Over.mk (pullback.fst X.f X.f ≫ X.f)) 2 :=
  productLineClass X (WeilAnalyticGeneratorFieldInputsProofs.mumfordPullbackLine X
    (pullback.lift (pullback.fst X.f X.f) (pullback.snd X.f X.f ≫ b.left)
      (by
        have hb : b.left ≫ X.f = X.f := Over.w b
        rw [Category.assoc, hb]
        exact pullback.condition)))

/-- The class on `X ×_ℂ X` of the line `rosatiFirstLine X c = (c × 1)^* M`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
`WeilAnalyticGenerator.rosatiFirstLine`, `productLineClass`. -/
def rosatiFirstClass {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (c : Over.mk X.f ⟶ Over.mk X.f) : HQ (Over.mk (pullback.fst X.f X.f ≫ X.f)) 2 :=
  productLineClass X (WeilAnalyticGeneratorFieldInputsProofs.mumfordPullbackLine X
    (pullback.lift (pullback.fst X.f X.f ≫ c.left) (pullback.snd X.f X.f)
      (by
        have hc : c.left ≫ X.f = X.f := Over.w c
        rw [Category.assoc, hc]
        exact pullback.condition)))

/-- The line behind `rosatiSecondClass X b` has the module `rosatiSecondLine X b`. -/
example {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (b : Over.mk X.f ⟶ Over.mk X.f) :
    (WeilAnalyticGeneratorFieldInputsProofs.mumfordPullbackLine X
      (pullback.lift (pullback.fst X.f X.f) (pullback.snd X.f X.f ≫ b.left)
        (by
          have hb : b.left ≫ X.f = X.f := Over.w b
          rw [Category.assoc, hb]
          exact pullback.condition))).module = WeilAnalyticGenerator.rosatiSecondLine X b :=
  rfl

/-- For the identity, the two Rosati lines are pulled back along the same morphism `(p₁, p₂)`, so
their classes agree.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
Mathlib `pullback.hom_ext`. -/
theorem rosatiSecondClass_id_eq_rosatiFirstClass_id {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) :
    rosatiSecondClass X (𝟙 _) = rosatiFirstClass X (𝟙 _) := by
  unfold rosatiSecondClass rosatiFirstClass
  congr 2

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps

#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.productLineClass
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.rosatiSecondClass
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.rosatiFirstClass
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.rosatiSecondClass_id_eq_rosatiFirstClass_id
