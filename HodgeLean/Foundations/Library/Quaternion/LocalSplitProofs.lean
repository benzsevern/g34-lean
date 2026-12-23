module

public import HodgeLean.Foundations.MeyerRationalS3
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.TensorProduct.Basic
import HodgeLean.Ported.FLT.Definitions.Def_QuaternionAlgebra_ReducedNorm
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped Quaternion TensorProduct
open HodgeLean.Foundations.MeyerRational (binaryNormSymbol binaryNormSymbol_eq_one_iff_ternary)

namespace HodgeLean.Foundations.Library.Quaternion.LocalSplitProofs

/-- Coefficientwise inclusion of a rational quaternion presentation. -/
private def coefficientInclusion (K : Type*) [Field K] [CharZero K] (a b : ℚ) :
    ℍ[ℚ, a, 0, b] →ₐ[ℚ] ℍ[K, (a : K), 0, (b : K)] where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' q r := by ext <;> simp
  map_mul' q r := by ext <;> simp
  commutes' q := by
    rw [IsScalarTower.algebraMap_apply ℚ K ℍ[K, (a : K), 0, (b : K)]]
    ext <;> simp [QuaternionAlgebra.algebraMap_eq]

private theorem coefficientInclusion_basis (K : Type*) [Field K] [CharZero K] (a b : ℚ)
    (i : Fin 4) :
    coefficientInclusion K a b (QuaternionAlgebra.basisOneIJK a 0 b i) =
      QuaternionAlgebra.basisOneIJK (a : K) 0 (b : K) i := by
  simp only [QuaternionAlgebra.basisOneIJK, Module.Basis.coe_ofEquivFun]
  fin_cases i <;> ext <;>
    simp [coefficientInclusion, QuaternionAlgebra.coe_linearEquivTuple_symm,
      QuaternionAlgebra.equivTuple]

/-- Scalar extension of a rational quaternion presentation is the presentation with the
same coefficients over the larger field. -/
private theorem nonempty_scalarExtension_equiv (K : Type*) [Field K] [CharZero K] (a b : ℚ) :
    Nonempty ((K ⊗[ℚ] ℍ[ℚ, a, 0, b]) ≃ₐ[K] ℍ[K, (a : K), 0, (b : K)]) := by
  let f := (AlgHom.liftEquiv ℚ K _ _) (coefficientInclusion K a b)
  let B := (QuaternionAlgebra.basisOneIJK a 0 b).baseChange K
  let C := QuaternionAlgebra.basisOneIJK (a : K) 0 (b : K)
  have h (i : Fin 4) : f (B i) = C i := by
    simp only [f, B, C, Module.Basis.baseChange_apply, AlgHom.liftEquiv_tmul, one_smul,
      coefficientInclusion_basis]
  have hf : f.toLinearMap = (B.equiv C (Equiv.refl _)).toLinearMap := by
    refine B.ext fun i => ?_
    rw [AlgHom.toLinearMap_apply, h, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Equiv.refl_apply]
  refine ⟨AlgEquiv.ofBijective f ?_⟩
  change Function.Bijective f.toLinearMap
  rw [hf]
  exact (B.equiv C (Equiv.refl _)).bijective

/-- A quaternion over a field is a unit exactly when its reduced norm is nonzero. -/
private theorem isUnit_iff_nrd_ne_zero {K : Type*} [Field K] {a b : K} (q : ℍ[K, a, 0, b])
    (hq : q ≠ 0) : IsUnit q ↔ QuaternionAlgebra.nrd q ≠ 0 := by
  constructor
  · intro hu hn
    have hs : star q * q = 0 := by
      rw [QuaternionAlgebra.star_mul_eq_coe_nrd, hn, QuaternionAlgebra.coe_zero]
    exact hq (star_eq_zero.mp (hu.mul_left_eq_zero.mp hs))
  · intro hn
    refine ⟨⟨q, (QuaternionAlgebra.nrd q)⁻¹ • star q, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, QuaternionAlgebra.mul_star_eq_coe_nrd, QuaternionAlgebra.smul_coe,
        inv_mul_cancel₀ hn, QuaternionAlgebra.coe_one]
    · rw [smul_mul_assoc, QuaternionAlgebra.star_mul_eq_coe_nrd, QuaternionAlgebra.smul_coe,
        inv_mul_cancel₀ hn, QuaternionAlgebra.coe_one]

/-- A nonzero quaternion of reduced norm zero gives a nonzero ternary null vector. The
last coordinate is the binary norm of the second pair, unless that norm vanishes. -/
private theorem exists_ternary_of_nrd_eq_zero {K : Type*} [Field K] {a b : K}
    (q : ℍ[K, a, 0, b]) (hq : q ≠ 0) (hn : QuaternionAlgebra.nrd q = 0) :
    ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 - a * y ^ 2 = b * z ^ 2 := by
  obtain ⟨r, s, t, u⟩ := q
  rw [QuaternionAlgebra.nrd_mk] at hn
  by_cases hz : t ^ 2 - a * u ^ 2 = 0
  · by_cases hrs : r = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := hrs
      refine ⟨t, u, 0, ?_, by linear_combination hz⟩
      by_contra hc
      push Not at hc
      obtain ⟨rfl, rfl, -⟩ := hc
      exact hq rfl
    · refine ⟨r, s, 0, ?_, by linear_combination hn + b * hz⟩
      by_contra hc
      push Not at hc
      exact hrs ⟨hc.1, hc.2.1⟩
  · exact ⟨r * t - a * s * u, s * t - r * u, t ^ 2 - a * u ^ 2, Or.inr (Or.inr hz),
      by linear_combination (t ^ 2 - a * u ^ 2) * hn⟩

/-- A nonzero ternary null vector gives a nonzero quaternion of reduced norm zero. -/
private theorem exists_nrd_eq_zero_of_ternary {K : Type*} [Field K] {a b : K}
    {x y z : K} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (he : x ^ 2 - a * y ^ 2 = b * z ^ 2) :
    ∃ q : ℍ[K, a, 0, b], q ≠ 0 ∧ QuaternionAlgebra.nrd q = 0 := by
  refine ⟨⟨x, y, z, 0⟩, fun hq => ?_, ?_⟩
  · have hx : x = 0 := congrArg QuaternionAlgebra.re hq
    have hy : y = 0 := congrArg QuaternionAlgebra.imI hq
    have hz : z = 0 := congrArg QuaternionAlgebra.imJ hq
    exact h.elim (· hx) (·.elim (· hy) (· hz))
  · rw [QuaternionAlgebra.nrd_mk]
    linear_combination he

theorem quaternion_local_split_iff_symbol_aux (p : ℕ) [Fact p.Prime] (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ q : ℚ_[p] ⊗[ℚ] ℍ[ℚ, a, 0, b], q ≠ 0 ∧ ¬ IsUnit q) ↔
      binaryNormSymbol ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) = 1 := by
  -- The equivalence also holds at `b = 0`; the hypothesis records the symbol's domain.
  have _ := hb
  obtain ⟨e⟩ := nonempty_scalarExtension_equiv ℚ_[p] a b
  rw [binaryNormSymbol_eq_one_iff_ternary _ _ (Rat.cast_ne_zero.mpr ha)]
  constructor
  · rintro ⟨q, hq, hu⟩
    have hq' : e q ≠ 0 := (map_ne_zero_iff e e.injective).mpr hq
    refine exists_ternary_of_nrd_eq_zero (e q) hq' (not_not.mp fun hn => hu ?_)
    exact (isUnit_map_iff e q).mp ((isUnit_iff_nrd_ne_zero (e q) hq').mpr hn)
  · rintro ⟨x, y, z, h, he⟩
    obtain ⟨q, hq, hn⟩ := exists_nrd_eq_zero_of_ternary h he
    refine ⟨e.symm q, (map_ne_zero_iff e.symm e.symm.injective).mpr hq, fun hu => ?_⟩
    exact (isUnit_iff_nrd_ne_zero q hq).mp ((isUnit_map_iff e.symm q).mp hu) hn

#print axioms quaternion_local_split_iff_symbol_aux

end HodgeLean.Foundations.Library.Quaternion.LocalSplitProofs
