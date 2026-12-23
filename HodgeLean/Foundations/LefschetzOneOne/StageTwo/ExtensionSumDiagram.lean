module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-! Addition of extension classes from a common extension diagram. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe w v u

/-- A common extension with additive kernel maps realizes the sum of the target extension classes.
Source: Weibel, An Introduction to Homological Algebra, §3.4; Mathlib extClass_naturality. -/
theorem extClass_add_of_common_diagram
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {K E B A E₁ E₂ E₃ : C}
    {i : K ⟶ E} {p : E ⟶ B} {z : i ≫ p = 0}
    {i₁ : A ⟶ E₁} {p₁ : E₁ ⟶ B} {z₁ : i₁ ≫ p₁ = 0}
    {i₂ : A ⟶ E₂} {p₂ : E₂ ⟶ B} {z₂ : i₂ ≫ p₂ = 0}
    {i₃ : A ⟶ E₃} {p₃ : E₃ ⟶ B} {z₃ : i₃ ≫ p₃ = 0}
    (h : (ShortComplex.mk i p z).ShortExact)
    (h₁ : (ShortComplex.mk i₁ p₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk i₂ p₂ z₂).ShortExact)
    (h₃ : (ShortComplex.mk i₃ p₃ z₃).ShortExact)
    (f₁ : ShortComplex.mk i p z ⟶ ShortComplex.mk i₁ p₁ z₁)
    (f₂ : ShortComplex.mk i p z ⟶ ShortComplex.mk i₂ p₂ z₂)
    (f₃ : ShortComplex.mk i p z ⟶ ShortComplex.mk i₃ p₃ z₃)
    (hb₁ : f₁.τ₃ = 𝟙 B) (hb₂ : f₂.τ₃ = 𝟙 B) (hb₃ : f₃.τ₃ = 𝟙 B)
    (ha : f₃.τ₁ = f₁.τ₁ + f₂.τ₁) :
    ShortComplex.ShortExact.extClass.{w} h₃ =
      ShortComplex.ShortExact.extClass.{w} h₁ + ShortComplex.ShortExact.extClass.{w} h₂ := by
  have e₁ := ShortComplex.ShortExact.extClass_naturality.{w} h h₁ f₁
  have e₂ := ShortComplex.ShortExact.extClass_naturality.{w} h h₂ f₂
  have e₃ := ShortComplex.ShortExact.extClass_naturality.{w} h h₃ f₃
  rw [hb₁, Ext.mk₀_id_comp] at e₁
  rw [hb₂, Ext.mk₀_id_comp] at e₂
  rw [hb₃, Ext.mk₀_id_comp, ha, Ext.mk₀_add, Ext.comp_add, e₁, e₂] at e₃
  exact e₃.symm

#print axioms extClass_add_of_common_diagram
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
