module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalLines
public import HodgeLean.Foundations.Program.CompensationAssemblySpan2Defs
public import Mathlib.LinearAlgebra.TensorProduct.Prod

@[expose] public section

/-! The complex degree-one product equivalence and compatible actions. -/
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

/-- The complex degree-one Künneth equivalence with the two factors kept separate.
Source: Hatcher, Algebraic Topology, Theorem 3.15; cq_degree_one_product_equiv. -/
def cqa_productEquivC (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    ((ℂ ⊗[ℚ] HQ A 1) × (ℂ ⊗[ℚ] HQ Y 1)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ (A ⊗ Y) 1) :=
  (TensorProduct.prodRight ℚ ℂ ℂ (HQ A 1) (HQ Y 1)).symm.trans
    (LinearEquiv.baseChange ℚ ℂ _ _ (cq_span_productEquiv A Y))

variable (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

theorem cqa_productEquivC_fst (a : ℂ ⊗[ℚ] HQ A 1) :
    cqa_productEquivC A Y (a, 0) = (homPullback (fst A Y) 1).baseChange ℂ a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb =>
    have he : (a + b, (0 : ℂ ⊗[ℚ] HQ Y 1)) = (a, 0) + (b, 0) := by simp only [Prod.mk_add_mk, add_zero]
    rw [he, map_add, ha, hb, map_add]
  | tmul c a =>
    have he : (c ⊗ₜ[ℚ] a, (0 : ℂ ⊗[ℚ] HQ Y 1)) = (c ⊗ₜ[ℚ] a, c ⊗ₜ[ℚ] 0) := by
      rw [TensorProduct.tmul_zero]
    rw [he]
    simp only [cqa_productEquivC, LinearEquiv.trans_apply, TensorProduct.prodRight_symm_tmul,
      LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
    rw [cq_span_productEquiv_fst]

theorem cqa_productEquivC_snd (b : ℂ ⊗[ℚ] HQ Y 1) :
    cqa_productEquivC A Y (0, b) = (homPullback (snd A Y) 1).baseChange ℂ b := by
  induction b using TensorProduct.inductionOn with
  | add a b ha hb =>
    have he : ((0 : ℂ ⊗[ℚ] HQ A 1), a + b) = (0, a) + (0, b) := by simp only [Prod.mk_add_mk, add_zero]
    rw [he, map_add, ha, hb, map_add]
  | tmul c b =>
    have he : ((0 : ℂ ⊗[ℚ] HQ A 1), c ⊗ₜ[ℚ] b) = (c ⊗ₜ[ℚ] 0, c ⊗ₜ[ℚ] b) := by
      rw [TensorProduct.tmul_zero]
    rw [he]
    simp only [cqa_productEquivC, LinearEquiv.trans_apply, TensorProduct.prodRight_symm_tmul,
      LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
    rw [cq_span_productEquiv_snd]

theorem cqa_productEquivC_apply (a : ℂ ⊗[ℚ] HQ A 1) (b : ℂ ⊗[ℚ] HQ Y 1) :
    cqa_productEquivC A Y (a, b) =
      (homPullback (fst A Y) 1).baseChange ℂ a + (homPullback (snd A Y) 1).baseChange ℂ b := by
  have he : (a, b) = (a, 0) + (0, b) := by simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [he, map_add, cqa_productEquivC_fst, cqa_productEquivC_snd]

theorem cqa_baseChange_commutes {V Z : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Z] [Module ℚ Z] (J : Module.End ℚ Z) (K : Module.End ℚ V)
    (f : V →ₗ[ℚ] Z) (h : ∀ v, J (f v) = f (K v)) (x : ℂ ⊗[ℚ] V) :
    J.baseChange ℂ (f.baseChange ℂ x) = f.baseChange ℂ (K.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v => simp only [LinearMap.baseChange_tmul, h]

theorem cqa_productEquivC_action
    (J : Module.End ℚ (HQ (A ⊗ Y) 1)) (JA : Module.End ℚ (HQ A 1)) (JY : Module.End ℚ (HQ Y 1))
    (hJA : ∀ a, J (homPullback (fst A Y) 1 a) = homPullback (fst A Y) 1 (JA a))
    (hJY : ∀ b, J (homPullback (snd A Y) 1 b) = homPullback (snd A Y) 1 (JY b))
    (a : ℂ ⊗[ℚ] HQ A 1) (b : ℂ ⊗[ℚ] HQ Y 1) :
    J.baseChange ℂ (cqa_productEquivC A Y (a, b)) =
      cqa_productEquivC A Y (JA.baseChange ℂ a, JY.baseChange ℂ b) := by
  rw [cqa_productEquivC_apply, map_add, cqa_productEquivC_apply,
    cqa_baseChange_commutes J JA _ hJA, cqa_baseChange_commutes J JY _ hJY]

end HodgeLean.Foundations.Program
