module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtensionFiberProductMaps
public import Mathlib.Algebra.Homology.ShortComplex.Pushout

/-! The actual pushout extension for Baer addition. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A E₁ E₂ B : C}
variable (i₁ : A ⟶ E₁) (p₁ : E₁ ⟶ B) (z₁ : i₁ ≫ p₁ = 0)
variable (i₂ : A ⟶ E₂) (p₂ : E₂ ⟶ B) (z₂ : i₂ ≫ p₂ = 0)

/-- Push out pairs with the same quotient along addition of the two kernel coordinates.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
def extensionBaerSum : ShortComplex C :=
  (extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂).push (biprod.fst + biprod.snd)

/-- Baer addition retains short exactness of the actual extension maps.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem extensionBaerSum_shortExact
    (h₁ : (ShortComplex.mk i₁ p₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk i₂ p₂ z₂).ShortExact) :
    (extensionBaerSum i₁ p₁ z₁ i₂ p₂ z₂).ShortExact :=
  (extensionFiberProduct_shortExact i₁ p₁ z₁ i₂ p₂ z₂ h₁ h₂).push _

/-- The actual Baer extension represents addition in the fixed Ext group.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem extensionBaerSum_extClass [HasExt.{w} C]
    (h₁ : (ShortComplex.mk i₁ p₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk i₂ p₂ z₂).ShortExact) :
    ShortComplex.ShortExact.extClass.{w}
      (extensionBaerSum_shortExact i₁ p₁ z₁ i₂ p₂ z₂ h₁ h₂) =
      ShortComplex.ShortExact.extClass.{w} h₁ + ShortComplex.ShortExact.extClass.{w} h₂ := by
  let S := extensionBaerSum i₁ p₁ z₁ i₂ p₂ z₂
  let T := extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂
  exact extClass_add_of_fiberProduct i₁ p₁ z₁ i₂ p₂ z₂ S.f S.g S.zero
    h₁ h₂ (extensionBaerSum_shortExact i₁ p₁ z₁ i₂ p₂ z₂ h₁ h₂)
    (pushout.inl T.f (biprod.fst + biprod.snd))
    (by exact pushout.condition)
    (by
      change pushout.inl T.f (biprod.fst + biprod.snd) ≫
        pushout.desc T.g 0 _ = T.g
      exact pushout.inl_desc _ _ _)

#print axioms extensionBaerSum_shortExact
#print axioms extensionBaerSum_extClass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
