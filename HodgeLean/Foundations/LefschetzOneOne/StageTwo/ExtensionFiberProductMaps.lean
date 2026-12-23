module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtensionFiberProduct

/-! The two projections of the common extension and its addition formula. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A₁ A₂ E₁ E₂ B : C}
variable (i₁ : A₁ ⟶ E₁) (p₁ : E₁ ⟶ B) (z₁ : i₁ ≫ p₁ = 0)
variable (i₂ : A₂ ⟶ E₂) (p₂ : E₂ ⟶ B) (z₂ : i₂ ≫ p₂ = 0)

/-- The first projection preserves the quotient and projects the direct-sum kernel.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
def extensionFiberProductFst :
    extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂ ⟶ ShortComplex.mk i₁ p₁ z₁ where
  τ₁ := biprod.fst
  τ₂ := pullback.fst p₁ p₂
  τ₃ := 𝟙 B
  comm₁₂ := by simp only [extensionFiberProduct, pullback.lift_fst]
  comm₂₃ := by simp only [extensionFiberProduct, Category.comp_id]

/-- The second projection preserves the quotient and projects the direct-sum kernel.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
def extensionFiberProductSnd :
    extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂ ⟶ ShortComplex.mk i₂ p₂ z₂ where
  τ₁ := biprod.snd
  τ₂ := pullback.snd p₁ p₂
  τ₃ := 𝟙 B
  comm₁₂ := by simp only [extensionFiberProduct, pullback.lift_snd]
  comm₂₃ := by
    simpa only [extensionFiberProduct, Category.comp_id] using
      (pullback.condition : pullback.fst p₁ p₂ ≫ p₁ = pullback.snd p₁ p₂ ≫ p₂).symm

/-- A map from equal-quotient pairs that adds the two kernel sections realizes Baer addition.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem extClass_add_of_fiberProduct [HasExt.{w} C]
    {A E₃ : C} (i₁ : A ⟶ E₁) (p₁ : E₁ ⟶ B) (z₁ : i₁ ≫ p₁ = 0)
    (i₂ : A ⟶ E₂) (p₂ : E₂ ⟶ B) (z₂ : i₂ ≫ p₂ = 0)
    (i₃ : A ⟶ E₃) (p₃ : E₃ ⟶ B) (z₃ : i₃ ≫ p₃ = 0)
    (h₁ : (ShortComplex.mk i₁ p₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk i₂ p₂ z₂).ShortExact)
    (h₃ : (ShortComplex.mk i₃ p₃ z₃).ShortExact)
    (m : pullback p₁ p₂ ⟶ E₃)
    (hi : (extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂).f ≫ m =
      (biprod.fst + biprod.snd) ≫ i₃)
    (hp : m ≫ p₃ = pullback.fst p₁ p₂ ≫ p₁) :
    ShortComplex.ShortExact.extClass.{w} h₃ =
      ShortComplex.ShortExact.extClass.{w} h₁ + ShortComplex.ShortExact.extClass.{w} h₂ := by
  let f₃ : extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂ ⟶ ShortComplex.mk i₃ p₃ z₃ :=
    { τ₁ := biprod.fst + biprod.snd
      τ₂ := m
      τ₃ := 𝟙 B
      comm₁₂ := hi.symm
      comm₂₃ := by simpa only [extensionFiberProduct, Category.comp_id] using hp }
  exact extClass_add_of_common_diagram
    (extensionFiberProduct_shortExact i₁ p₁ z₁ i₂ p₂ z₂ h₁ h₂) h₁ h₂ h₃
    (extensionFiberProductFst i₁ p₁ z₁ i₂ p₂ z₂)
    (extensionFiberProductSnd i₁ p₁ z₁ i₂ p₂ z₂) f₃ rfl rfl rfl rfl

#print axioms extClass_add_of_fiberProduct
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
