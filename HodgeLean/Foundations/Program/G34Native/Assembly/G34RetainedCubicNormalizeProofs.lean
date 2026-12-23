module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleToolsProofs
import HodgeLean.Foundations.Program.VariationHodgePeriod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Proofs for the retained cubic's normalized degree equations. -/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicNormalizeProofs

local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ

private theorem normalized_kernel_basis {n d k s : ℕ}
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial n d)
    (L : homogeneousSubmodule (Fin (n + 1)) ℂ d →ₗ[ℂ] (Fin k → ℂ))
    (B : Fin s → Fin k → ℂ)
    (hdet : IsUnit (Matrix.of fun a l ↦ L (retainedCubicMonomialForm (order (Sum.inl l))) a).det)
    (hsolve : ∀ a j, (∑ l, L (retainedCubicMonomialForm (order (Sum.inl l))) a * B j l) =
      L (retainedCubicMonomialForm (order (Sum.inr j))) a) :
    let q := fun j : Fin s ↦ retainedCubicMonomialForm (order (Sum.inr j)) -
      ∑ l, B j l • retainedCubicMonomialForm (order (Sum.inl l))
    LinearIndependent ℂ q ∧ Submodule.span ℂ (Set.range q) = L.ker := by
  classical
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a l ↦
    L (retainedCubicMonomialForm (order (Sum.inl l))) a
  let basis := (G34RetainedCubicSampleTools.monomialBasis n d).reindex order.symm
  have hb (i : Fin k ⊕ Fin s) : basis i = retainedCubicMonomialForm (order i) := by
    change ((G34RetainedCubicSampleTools.monomialBasis n d).reindex order.symm) i = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact G34RetainedCubicSampleTools.monomialBasis_apply _
  let coeff (i : Fin k ⊕ Fin s) :
      homogeneousSubmodule (Fin (n + 1)) ℂ d →ₗ[ℂ] ℂ :=
    (Finsupp.lapply i).comp basis.repr.toLinearMap
  have hcoeff (i j : Fin k ⊕ Fin s) :
      coeff i (retainedCubicMonomialForm (order j)) = if j = i then 1 else 0 := by
    rw [← hb j]
    change basis.repr (basis j) i = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
  let q := fun j : Fin s ↦ retainedCubicMonomialForm (order (Sum.inr j)) -
    ∑ l, B j l • retainedCubicMonomialForm (order (Sum.inl l))
  have hfree (j i : Fin s) : coeff (Sum.inr i) (q j) = if j = i then 1 else 0 := by
    simp only [q, map_sub, map_sum, map_smul, hcoeff, Sum.inr.injEq,
      Sum.inl_ne_inr, ite_false, smul_zero, Finset.sum_const_zero, sub_zero]
  have hsum (c : Fin s → ℂ) (i : Fin s) :
      coeff (Sum.inr i) (∑ j, c j • q j) = c i := by
    simp only [map_sum, map_smul, hfree, smul_eq_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hq (j : Fin s) : q j ∈ L.ker := by
    rw [LinearMap.mem_ker]
    funext a
    simpa only [q, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply, sub_eq_zero] using (hsolve a j).symm
  change LinearIndependent ℂ q ∧ Submodule.span ℂ (Set.range q) = L.ker
  refine ⟨Fintype.linearIndependent_iff.mpr ?_, le_antisymm
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hq)) ?_⟩
  · intro c hc i
    have hi := congrArg (coeff (Sum.inr i)) hc
    rwa [hsum, map_zero] at hi
  · intro f hf
    let c := fun i : Fin s ↦ coeff (Sum.inr i) f
    let v := ∑ j, c j • q j
    have hv : v ∈ Submodule.span ℂ (Set.range q) :=
      Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    let g := f - v
    have hg : g ∈ L.ker := Submodule.sub_mem _ hf
      (Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _ (hq j)))
    have hgfree (i : Fin s) : coeff (Sum.inr i) g = 0 := by
      simp only [g, v, map_sub, hsum, c, sub_self]
    let x := fun l : Fin k ↦ coeff (Sum.inl l) g
    have hrepr : (∑ l, x l • retainedCubicMonomialForm (order (Sum.inl l))) = g := by
      conv_rhs => rw [← basis.sum_repr g, Fintype.sum_sum_type]
      change (∑ l, x l • retainedCubicMonomialForm (order (Sum.inl l))) =
        (∑ l, x l • basis (Sum.inl l)) + ∑ i, coeff (Sum.inr i) g • basis (Sum.inr i)
      simp only [hgfree, zero_smul, Finset.sum_const_zero, add_zero, hb]
    have hMx : M.mulVec x = 0 := by
      funext a
      have he := congrFun (congrArg L hrepr) a
      rw [LinearMap.mem_ker.mp hg] at he
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      simpa only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using he
    have hx : x = 0 := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det M).mpr hdet) (hMx.trans (Matrix.mulVec_zero M).symm)
    have hzero : g = 0 := hrepr.symm.trans (by
      simp only [hx, Pi.zero_apply, zero_smul, Finset.sum_const_zero])
    exact (sub_eq_zero.mp hzero).symm ▸ hv

set_option maxHeartbeats 400000 in
theorem retainedCubic_exists_normalizedMonomials_aux
    {b : wtr_Domain 4} {d k s : ℕ} (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (sample : Fin k → Cover)
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (hdet : ∀ w : W, (retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val).det ≠ 0)
    (hker : ∀ w : W, (retainedCubicSampleEval sample w.val).ker =
      (retainedCubicRestriction w.val d).ker) :
    ∃ B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ,
      (∀ j l, ContMDiffOn 𝓘(ℂ, PeriodModel) 𝓘(ℂ, ℂ) ω (B j l) W) ∧
      ∀ w : W,
        (∀ a j, (∑ l, retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val a l * B j l w.val) =
          retainedCubicSampleEval sample w.val (retainedCubicMonomialForm (order (Sum.inr j))) a) ∧
        let q := fun j : Fin s ↦ retainedCubicMonomialForm (order (Sum.inr j)) -
          ∑ l, B j l w.val • retainedCubicMonomialForm (order (Sum.inl l))
        LinearIndependent ℂ q ∧ Submodule.span ℂ (Set.range q) = (retainedCubicRestriction w.val d).ker := by
  let M := retainedCubicSampleMinor sample (order ∘ Sum.inl)
  let V (w : (graphCubeFrameAt b).domain) : Matrix (Fin k) (Fin s) ℂ :=
    Matrix.of fun a j ↦ retainedCubicSampleEval sample w
      (retainedCubicMonomialForm (order (Sum.inr j))) a
  let B := fun j l w ↦ ((M w)⁻¹ * V w) l j
  have hM (a l : Fin k) : ContMDiffOn 𝓘(ℂ, PeriodModel) 𝓘(ℂ, ℂ) ω
      (fun w ↦ M w a l) W :=
    (G34RetainedCubicSampleTools.sampleMonomial_contMDiff sample a (order (Sum.inl l))).contMDiffOn
  have hV (a : Fin k) (j : Fin s) : ContMDiffOn 𝓘(ℂ, PeriodModel) 𝓘(ℂ, ℂ) ω
      (fun w ↦ V w a j) W :=
    (G34RetainedCubicSampleTools.sampleMonomial_contMDiff sample a (order (Sum.inr j))).contMDiffOn
  have hinv := HodgeLean.Foundations.Program.d1per_contMDiffOn_inv hM
    (fun w hw ↦ hdet ⟨w, hw⟩)
  refine ⟨B, fun j l ↦ ?_, fun w ↦ ?_⟩
  · simp only [B, Matrix.mul_apply]
    exact contMDiffOn_finsetSum (fun a _ ↦ (hinv l a).mul (hV a j))
  · have hu := isUnit_iff_ne_zero.mpr (hdet w)
    have hs (a : Fin k) (j : Fin s) :
        (∑ l, M w.val a l * B j l w.val) = V w.val a j := by
      change (M w.val * ((M w.val)⁻¹ * V w.val)) a j = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    refine ⟨hs, ?_⟩
    rw [← hker w]
    exact normalized_kernel_basis order (retainedCubicSampleEval sample w.val)
      (fun j l ↦ B j l w.val) hu hs

#print axioms retainedCubic_exists_normalizedMonomials_aux

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicNormalizeProofs
