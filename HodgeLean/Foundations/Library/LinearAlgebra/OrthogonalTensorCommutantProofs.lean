module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.TensorProduct.Map
import HodgeLean.Foundations.Program.G32Native.PELSkewFormCentralizer
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Basic

public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.LinearAlgebra

/-- Rescale an orthogonal basis by complex square roots, indexed by `Fin n`. -/
private theorem exists_basis_toMatrix₂_eq_one {n : ℕ}
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) :
    ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ), LinearMap.toMatrix₂ b b B = 1 := by
  obtain ⟨v', hv'⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (hK := invertibleOfNonzero two_ne_zero) (LinearMap.BilinForm.isSymm_iff.mp hSymm)
  let σ : Fin (Module.finrank ℂ (Fin n → ℂ)) ≃ Fin n := finCongr (Module.finrank_fin_fun ℂ)
  let v : Module.Basis (Fin n) ℂ (Fin n → ℂ) := v'.reindex σ
  have hv : ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    simp only [v, Module.Basis.reindex_apply]
    exact hv' (fun h => hij (σ.symm.injective h))
  have hself : ∀ i, B (v i) (v i) ≠ 0 := by
    intro i
    simp only [v, Module.Basis.reindex_apply]
    exact hv'.not_isOrtho_basis_self_of_separatingLeft hNondeg.1 (σ.symm i)
  choose s hs using fun i =>
    IsAlgClosed.exists_pow_nat_eq (B (v i) (v i))⁻¹ (n := 2) two_pos
  have hs0 : ∀ i, IsUnit (s i) := by
    intro i
    refine isUnit_iff_ne_zero.mpr fun h => inv_ne_zero (hself i) ?_
    rw [← hs i, h, zero_pow two_ne_zero]
  refine ⟨v.isUnitSMul hs0, ?_⟩
  ext i j
  rw [LinearMap.toMatrix₂_apply, Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply,
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, ← mul_assoc, ← pow_two, hs i, inv_mul_cancel₀ (hself i)]
  · rw [hv i j hij, Matrix.one_apply_ne hij, mul_zero, mul_zero]

theorem orthogonal_commutant_scalar_aux {n : ℕ} (hn : 3 ≤ n)
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (X : Module.End ℂ (Fin n → ℂ))
    (hX : ∀ T : Module.End ℂ (Fin n → ℂ),
      (∀ u v, B (T u) v + B u (T v) = 0) → X * T = T * X) :
    ∃ c : ℂ, X = c • LinearMap.id := by
  obtain ⟨b, hb⟩ := exists_basis_toMatrix₂_eq_one B hSymm hNondeg
  have third : ∀ i j : Fin n, ∃ l, l ≠ i ∧ l ≠ j := by
    intro i j
    have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_le_two.trans_lt hn
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact ⟨l, hl⟩
  exact Program.GeneralTypeIII.pel_skew_form_centralizer_scalar b B hb third X hX
    ⟨0, by omega⟩

/-- The `i`th right-factor coordinate of a tensor with left factor `Fin 2 → ℂ`. -/
private noncomputable def leftCoord {n : ℕ} (i : Fin 2) :
    ((Fin 2 → ℂ) ⊗[ℂ] (Fin n → ℂ)) →ₗ[ℂ] (Fin n → ℂ) :=
  (TensorProduct.lid ℂ (Fin n → ℂ)).toLinearMap ∘ₗ
    (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).rTensor (Fin n → ℂ)

private theorem leftCoord_tmul {n : ℕ} (i : Fin 2) (x : Fin 2 → ℂ) (v : Fin n → ℂ) :
    leftCoord i (x ⊗ₜ[ℂ] v) = x i • v := rfl

private theorem leftCoord_lTensor {n : ℕ} (i : Fin 2) (T : Module.End ℂ (Fin n → ℂ))
    (z : (Fin 2 → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    leftCoord i (T.lTensor (Fin 2 → ℂ) z) = T (leftCoord i z) := by
  have h : leftCoord i ∘ₗ T.lTensor (Fin 2 → ℂ) = T ∘ₗ leftCoord i := by
    refine TensorProduct.ext' fun x v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      leftCoord_tmul, leftCoord_tmul, map_smul]
  exact LinearMap.congr_fun h z

private theorem sum_single_tmul_leftCoord {n : ℕ} (z : (Fin 2 → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    ∑ i, (Pi.single i 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] leftCoord i z = z := by
  have h : ∑ i, TensorProduct.mk ℂ (Fin 2 → ℂ) (Fin n → ℂ) (Pi.single i 1) ∘ₗ leftCoord i =
      LinearMap.id := by
    refine TensorProduct.ext' fun x v => ?_
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    calc ∑ i, (Pi.single i 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (x i • v)
        = ∑ i, (Pi.single i (x i) : Fin 2 → ℂ) ⊗ₜ[ℂ] v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← TensorProduct.smul_tmul, ← Pi.single_smul, smul_eq_mul, mul_one]
      _ = x ⊗ₜ[ℂ] v := by
          rw [← TensorProduct.sum_tmul, LinearMap.sum_single_apply]
  have hz := LinearMap.congr_fun h z
  rwa [LinearMap.sum_apply] at hz

private theorem ext_leftCoord {n : ℕ} {z w : (Fin 2 → ℂ) ⊗[ℂ] (Fin n → ℂ)}
    (h : ∀ i, leftCoord i z = leftCoord i w) : z = w := by
  rw [← sum_single_tmul_leftCoord z, ← sum_single_tmul_leftCoord w]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- Each block of an endomorphism commuting with the right-factor skew maps is scalar. -/
private theorem exists_block_scalars {n : ℕ} (hn : 3 ≤ n)
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (Y : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin n → ℂ)))
    (hY : ∀ T : Module.End ℂ (Fin n → ℂ),
      (∀ u v, B (T u) v + B u (T v) = 0) →
      Y * T.lTensor (Fin 2 → ℂ) = T.lTensor (Fin 2 → ℂ) * Y) :
    ∃ c : Matrix (Fin 2) (Fin 2) ℂ, ∀ i j (v : Fin n → ℂ),
      leftCoord i (Y ((Pi.single j 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] v)) = c i j • v := by
  have hblock (i j : Fin 2) : ∃ c : ℂ,
      leftCoord i ∘ₗ Y ∘ₗ TensorProduct.mk ℂ (Fin 2 → ℂ) (Fin n → ℂ) (Pi.single j 1) =
        c • LinearMap.id := by
    refine orthogonal_commutant_scalar_aux hn B hSymm hNondeg _ fun T hT => ?_
    refine LinearMap.ext fun v => ?_
    have h : Y ((Pi.single j 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] T v) =
        T.lTensor (Fin 2 → ℂ) (Y ((Pi.single j 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] v)) :=
      LinearMap.congr_fun (hY T hT) ((Pi.single j 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] v)
    exact (congrArg (leftCoord i) h).trans (leftCoord_lTensor i T _)
  choose c hc using hblock
  exact ⟨c, fun i j v => LinearMap.congr_fun (hc i j) v⟩

/-- The right tensor extension determines the left-factor map when the right factor
has a coordinate. -/
private theorem rTensor_pi_injective {n : ℕ} (o : Fin n) {M N : Module.End ℂ (Fin 2 → ℂ)}
    (h : M.rTensor (Fin n → ℂ) = N.rTensor (Fin n → ℂ)) : M = N := by
  refine LinearMap.ext fun x => funext fun i => ?_
  have hx := congrArg (leftCoord i)
    (LinearMap.congr_fun h (x ⊗ₜ[ℂ] (Pi.single o 1 : Fin n → ℂ)))
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, leftCoord_tmul, leftCoord_tmul] at hx
  have ho := congrFun hx o
  rwa [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at ho

theorem orthogonal_lTensor_commutant_aux {n : ℕ} (hn : 3 ≤ n)
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (hSymm : B.IsSymm)
    (hNondeg : B.Nondegenerate) (Y : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin n → ℂ)))
    (hY : ∀ T : Module.End ℂ (Fin n → ℂ),
      (∀ u v, B (T u) v + B u (T v) = 0) →
      Y * T.lTensor (Fin 2 → ℂ) = T.lTensor (Fin 2 → ℂ) * Y) :
    ∃! M : Module.End ℂ (Fin 2 → ℂ), Y = M.rTensor (Fin n → ℂ) := by
  obtain ⟨c, hc⟩ := exists_block_scalars hn B hSymm hNondeg Y hY
  have hM : Y = (Matrix.toLin' c).rTensor (Fin n → ℂ) := by
    refine TensorProduct.ext' fun x v => ext_leftCoord fun i => ?_
    have hx : x ⊗ₜ[ℂ] v = ∑ j, x j • ((Pi.single j 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] v) := by
      conv_lhs => rw [← sum_single_tmul_leftCoord (x ⊗ₜ[ℂ] v)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [leftCoord_tmul, TensorProduct.tmul_smul]
    rw [LinearMap.rTensor_tmul, leftCoord_tmul, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Finset.sum_smul, hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, hc i j v, smul_smul, mul_comm]
  exact ⟨Matrix.toLin' c, hM, fun N hN =>
    rTensor_pi_injective ⟨0, by omega⟩ (hN.symm.trans hM)⟩

end HodgeLean.Foundations.Library.LinearAlgebra
