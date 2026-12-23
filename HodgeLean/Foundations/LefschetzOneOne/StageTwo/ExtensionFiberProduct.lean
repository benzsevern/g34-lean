module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExtensionSumDiagram
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.CategoryTheory.Abelian.Basic

/-! The common extension underlying addition of two line extension classes. -/
@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A₁ A₂ E₁ E₂ B : C}
variable (i₁ : A₁ ⟶ E₁) (p₁ : E₁ ⟶ B) (z₁ : i₁ ≫ p₁ = 0)
variable (i₂ : A₂ ⟶ E₂) (p₂ : E₂ ⟶ B) (z₂ : i₂ ≫ p₂ = 0)

/-- Pairs of extension elements with the same quotient form a common extension with the direct-sum kernel.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
def extensionFiberProduct : ShortComplex C where
  X₁ := A₁ ⊞ A₂
  X₂ := pullback p₁ p₂
  X₃ := B
  f := pullback.lift (biprod.fst ≫ i₁) (biprod.snd ≫ i₂)
    (by simp only [Category.assoc, z₁, z₂, comp_zero])
  g := pullback.fst p₁ p₂ ≫ p₁
  zero := by simp only [pullback.lift_fst_assoc, Category.assoc, z₁, comp_zero]

/-- The fiber-product extension is short exact whenever both input extensions are short exact.
Source: Weibel, An Introduction to Homological Algebra, §3.4, Baer addition. -/
theorem extensionFiberProduct_shortExact
    (h₁ : (ShortComplex.mk i₁ p₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk i₂ p₂ z₂).ShortExact) :
    (extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂).ShortExact := by
  haveI : Mono i₁ := h₁.mono_f
  haveI : Mono i₂ := h₂.mono_f
  haveI : Epi p₁ := h₁.epi_g
  haveI : Epi p₂ := h₂.epi_g
  have hk : IsLimit (KernelFork.ofι
      (extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂).f
      (extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂).zero) := by
    refine Fork.IsLimit.mk' _ (fun s => ?_)
    have hp : s.ι ≫ (pullback.fst p₁ p₂ ≫ p₁) = 0 := KernelFork.condition s
    obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' h₁.fIsKernel
      (s.ι ≫ pullback.fst p₁ p₂) (by
        change (s.ι ≫ pullback.fst p₁ p₂) ≫ p₁ = 0
        exact (Category.assoc _ _ _).trans hp)
    obtain ⟨b, hb⟩ := KernelFork.IsLimit.lift' h₂.fIsKernel
      (s.ι ≫ pullback.snd p₁ p₂) (by
        change (s.ι ≫ pullback.snd p₁ p₂) ≫ p₂ = 0
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun t => s.ι ≫ t) (pullback.condition (f := p₁) (g := p₂)).symm).trans hp))
    change a ≫ i₁ = s.ι ≫ pullback.fst p₁ p₂ at ha
    change b ≫ i₂ = s.ι ≫ pullback.snd p₁ p₂ at hb
    let F : A₁ ⊞ A₂ ⟶ pullback p₁ p₂ := pullback.lift (biprod.fst ≫ i₁) (biprod.snd ≫ i₂)
      (by simp only [Category.assoc, z₁, z₂, comp_zero])
    have hF₁ : F ≫ pullback.fst p₁ p₂ = biprod.fst ≫ i₁ := pullback.lift_fst _ _ _
    have hF₂ : F ≫ pullback.snd p₁ p₂ = biprod.snd ≫ i₂ := pullback.lift_snd _ _ _
    have hfst (m : s.pt ⟶ A₁ ⊞ A₂) :
        (m ≫ F) ≫ pullback.fst p₁ p₂ = (m ≫ biprod.fst) ≫ i₁ :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun t => m ≫ t) hF₁).trans (Category.assoc _ _ _).symm)
    have hsnd (m : s.pt ⟶ A₁ ⊞ A₂) :
        (m ≫ F) ≫ pullback.snd p₁ p₂ = (m ≫ biprod.snd) ≫ i₂ :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun t => m ≫ t) hF₂).trans (Category.assoc _ _ _).symm)
    have hl : biprod.lift a b ≫ F = s.ι :=
      pullback.hom_ext
        ((hfst _).trans ((congrArg (· ≫ i₁) (biprod.lift_fst a b)).trans ha))
        ((hsnd _).trans ((congrArg (· ≫ i₂) (biprod.lift_snd a b)).trans hb))
    refine ⟨biprod.lift a b, hl, ?_⟩
    intro m hm
    change m ≫ F = s.ι at hm
    have hml := hm.trans hl.symm
    exact biprod.hom_ext _ _
      ((cancel_mono i₁).mp ((hfst m).symm.trans
        ((congrArg (· ≫ pullback.fst p₁ p₂) hml).trans (hfst _))))
      ((cancel_mono i₂).mp ((hsnd m).symm.trans
        ((congrArg (· ≫ pullback.snd p₁ p₂) hml).trans (hsnd _))))
  have he := (extensionFiberProduct i₁ p₁ z₁ i₂ p₂ z₂).exact_and_mono_f_iff_f_is_kernel.mpr ⟨hk⟩
  refine ShortComplex.ShortExact.mk' he.1 he.2 ?_
  change Epi (pullback.fst p₁ p₂ ≫ p₁)
  infer_instance

#print axioms extensionFiberProduct_shortExact
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
