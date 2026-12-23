module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic6
public import Mathlib.RingTheory.Radical.Basic

import HodgeLean.Foundations.AnalyticDivisorAlgebraic6Proofs
import HodgeLean.Foundations.LefschetzOneOne.GagaProductAnalyticUnits

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open Filter Topology
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open HodgeLean.Foundations.AnalyticDivisorAlgebraic5

theorem a3b5_squareFreeAt_of_squarefree_germ {n : ℕ}
    {f : (Fin n → ℂ) × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hs : Squarefree (⟨Germ.ofFun f, f, hf, rfl⟩ : ProductAnalyticGerm n)) :
    IsSquareFreeAt f 0 := by
  intro g h hg hh hg0 hfac
  let G : ProductAnalyticGerm n := ⟨Germ.ofFun g, g, hg, rfl⟩
  let H : ProductAnalyticGerm n := ⟨Germ.ofFun h, h, hh, rfl⟩
  have he : (⟨Germ.ofFun f, f, hf, rfl⟩ : ProductAnalyticGerm n) = G * G * H := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (hfac.mono fun z hz ↦ by simpa [pow_two, mul_assoc] using hz)
  have hGu : IsUnit G := hs G ⟨H, he⟩
  exact ((HodgeLean.Foundations.LefschetzOneOne.productAnalyticGerm_isUnit_iff G).mp hGu) hg0

#print axioms a3b5_squareFreeAt_of_squarefree_germ

theorem a3b5_reduced_analytic_equation {n : ℕ}
    (f : (Fin n → ℂ) × ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hnz : ¬ ∀ᶠ z in 𝓝 0, f z = 0) :
    ∃ g : (Fin n → ℂ) × ℂ → ℂ, AnalyticAt ℂ g 0 ∧ IsSquareFreeAt g 0 ∧
      ∀ᶠ z in 𝓝 0, f z = 0 ↔ g z = 0 := by
  classical
  letI : UniqueFactorizationMonoid (ProductAnalyticGerm n) :=
    (splitGermEquiv n).toMulEquiv.uniqueFactorizationMonoid (spec_analyticGerm_ufd (n + 1))
  letI : StrongNormalizationMonoid (ProductAnalyticGerm n) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let F : ProductAnalyticGerm n := ⟨Germ.ofFun f, f, hf, rfl⟩
  have hF : F ≠ 0 := fun h ↦ hnz (Germ.coe_eq.mp (congrArg Subtype.val h))
  let R := UniqueFactorizationMonoid.radical F
  obtain ⟨g, hg, hgr⟩ := R.2
  have hgr' : (⟨Germ.ofFun g, g, hg, rfl⟩ : ProductAnalyticGerm n) = R := Subtype.ext hgr
  refine ⟨g, hg, a3b5_squareFreeAt_of_squarefree_germ hg ?_, ?_⟩
  · rw [hgr']
    exact UniqueFactorizationMonoid.squarefree_radical
  · obtain ⟨A, hA⟩ := (UniqueFactorizationMonoid.radical_dvd_self : R ∣ F)
    obtain ⟨k, B, hB⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hF
    obtain ⟨a, ha, har⟩ := A.2
    obtain ⟨b, hb, hbr⟩ := B.2
    have heA : f =ᶠ[𝓝 0] fun z ↦ g z * a z := by
      apply Germ.coe_eq.mp
      have h := congrArg Subtype.val hA
      change Germ.ofFun f = R.val * A.val at h
      rw [← hgr, ← har] at h
      exact h
    have heB : (fun z ↦ g z ^ k) =ᶠ[𝓝 0] fun z ↦ f z * b z := by
      apply Germ.coe_eq.mp
      have h := congrArg Subtype.val hB
      change R.val ^ k = Germ.ofFun f * B.val at h
      rw [← hgr, ← hbr] at h
      exact h
    filter_upwards [heA, heB] with z hzA hzB
    constructor
    · intro hz
      have hzpow : g z ^ k = 0 := by simpa [hz] using hzB
      exact eq_zero_of_pow_eq_zero hzpow
    · intro hz
      simpa [hz] using hzA

#print axioms a3b5_reduced_analytic_equation

end HodgeLean.Adapters
