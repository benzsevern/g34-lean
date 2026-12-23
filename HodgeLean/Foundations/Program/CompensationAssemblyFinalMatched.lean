module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalCross
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalProduct
public import HodgeLean.Foundations.Program.CompensationAssemblySpan2Defs
public import Mathlib.LinearAlgebra.TensorProduct.Prod

@[expose] public section

/-! Matched determinant coordinates for the product Weil action. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem cqa_product_append_independent (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : Fin 6 → ℂ ⊗[ℚ] HQ A 1) (b : Fin 2 → ℂ ⊗[ℚ] HQ Y 1)
    (ha : LinearIndependent ℂ a) (hb : LinearIndependent ℂ b) :
    LinearIndependent ℂ
      (Fin.append (fun i => (homPullback (fst A Y) 1).baseChange ℂ (a i))
        (fun i => (homPullback (snd A Y) 1).baseChange ℂ (b i))) := by
  let f := LinearMap.inl ℂ (ℂ ⊗[ℚ] HQ A 1) (ℂ ⊗[ℚ] HQ Y 1)
  let g := LinearMap.inr ℂ (ℂ ⊗[ℚ] HQ A 1) (ℂ ⊗[ℚ] HQ Y 1)
  have hf : Function.Injective f := by intro x y h; exact congrArg Prod.fst h
  have hg : Function.Injective g := by intro x y h; exact congrArg Prod.snd h
  have hdis : Disjoint (Submodule.span ℂ (Set.range (fun i => f (a i))))
      (Submodule.span ℂ (Set.range (fun i => g (b i)))) := by
    apply (LinearMap.disjoint_inl_inr (R := ℂ) (M := ℂ ⊗[ℚ] HQ A 1)
      (M₂ := ℂ ⊗[ℚ] HQ Y 1)).mono
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
  have hsum := (ha.map' f (LinearMap.ker_eq_bot.mpr hf)).sum_type
    (hb.map' g (LinearMap.ker_eq_bot.mpr hg)) hdis
  let e := cqa_productEquivC A Y
  have he := hsum.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have h8 := he.comp ((finSumFinEquiv (m := 6) (n := 2)).symm : Fin 8 → Fin 6 ⊕ Fin 2)
    ((finSumFinEquiv (m := 6) (n := 2)).symm : Fin 8 ≃ Fin 6 ⊕ Fin 2).injective
  convert h8 using 1
  funext i
  fin_cases i
  all_goals first
    | exact (cqa_productEquivC_fst A Y _).symm
    | exact (cqa_productEquivC_snd A Y _).symm

theorem cqa_weight_omega_nonreal (n : ℕ) (hn : 0 < n) :
    (n : ℂ) * HodgeBlocks.WeilAction.omegaC (3 : ℚ) ≠
      conj ((n : ℂ) * HodgeBlocks.WeilAction.omegaC (3 : ℚ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hw : HodgeBlocks.WeilAction.omegaC (3 : ℚ) ≠ 0 :=
    HodgeBlocks.WeilAction.omegaC_ne_zero (by norm_num)
  intro he
  have hh : (n : ℂ) * HodgeBlocks.WeilAction.omegaC (3 : ℚ) =
      -((n : ℂ) * HodgeBlocks.WeilAction.omegaC (3 : ℚ)) := by
    simpa only [map_mul, map_natCast, HodgeBlocks.WeilAction.conj_omegaC, mul_neg] using he
  have hz : (2 : ℂ) * ((n : ℂ) * HodgeBlocks.WeilAction.omegaC (3 : ℚ)) = 0 := by
    linear_combination hh
  exact (mul_ne_zero (by norm_num) (mul_ne_zero hn0 hw)) hz

end HodgeLean.Foundations.Program
