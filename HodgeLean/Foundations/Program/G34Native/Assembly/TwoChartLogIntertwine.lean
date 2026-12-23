module

public import HodgeLean.Foundations.Program.MonodromyLinear
public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2

/-! # FM-0.3, step I1 at the rank lemma's monodromy binders: intertwining lemmas (linear algebra)

On the range of the left embedding `L`, the complexified monodromy logarithm of a rational monodromy
`T` with `T_ℂ ∘ L = L ∘ (1 - M)` and `M² = 0` is `-L M L⁻¹`, and the truncated exponential of a
combination `Σ_j z_j N_j` of such logarithms acts as `L ∘ (1 - Σ_j z_j M_j) ∘ L⁻¹` when the
`M_j M_k` vanish. With `z_j = log(u_j) / (2πi)` this is the printed untwist, so the untwist of
`boundary_untwisted` (sign `+`) and the printed untwist cancel on `L`'s range.

The rational input `∃ m > 0, T^m - 1` nilpotent (quasi-unipotence of `T` on the whole rational
fibre) is a hypothesis here: `e1_monodromyLog` reads it through `Nat.find`. -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34TwoChart

variable {V A : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup A] [Module ℂ A]

set_option maxHeartbeats 400000 in
/-- Powers of a rational endomorphism along an intertwining `S_ℂ ∘ L = L ∘ B`.
Source: induction on the exponent; `LinearMap.baseChange_comp`. -/
theorem baseChange_pow_apply_of_intertwine (L : A →ₗ[ℂ] ℂ ⊗[ℚ] V) (S : Module.End ℚ V)
    (B : Module.End ℂ A) (h : ∀ x, S.baseChange ℂ (L x) = L (B x)) :
    ∀ (k : ℕ) (x : A), (S ^ k).baseChange ℂ (L x) = L ((B ^ k) x) := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [pow_zero, Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.id_apply]
  | succ k ih =>
    intro x
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, LinearMap.baseChange_comp,
      LinearMap.comp_apply, ih, h, Module.End.mul_apply]

set_option maxHeartbeats 400000 in
/-- Base change of a finite sum, applied to a vector.
Source: `LinearMap.baseChange_add`, `LinearMap.baseChange_zero`. -/
theorem baseChange_sum_apply {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Module.End ℚ V) (y : ℂ ⊗[ℚ] V) :
    (∑ i ∈ s, f i).baseChange ℂ y = ∑ i ∈ s, (f i).baseChange ℂ y := by
  induction s using Finset.induction_on with
  | empty => simp [LinearMap.baseChange_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.baseChange_add, LinearMap.add_apply,
      ih]

set_option maxHeartbeats 400000 in
/-- `(1 - M)^k = 1 - k M` when `M² = 0`.
Source: binomial expansion. -/
theorem one_sub_pow_of_sq_zero (M : Module.End ℂ A) (hM : M * M = 0) :
    ∀ k : ℕ, (1 - M) ^ k = 1 - (k : ℂ) • M := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have : (1 - (k : ℂ) • M) * (1 - M) = 1 - ((k : ℂ) + 1) • M := by
      rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, smul_mul_assoc, hM, smul_zero,
        add_smul, one_smul]
      abel
    rw [this]
    push_cast
    rfl

set_option maxHeartbeats 400000 in
/-- **I1, one logarithm.** If the rational monodromy `T` satisfies `T_ℂ ∘ L = L ∘ (1 - M)` with
`M² = 0`, and `T^m - 1` is nilpotent for some `m > 0`, then `(log T)_ℂ ∘ L = -L ∘ M`, where
`log T = e1_monodromyLog T`.
Source: `e1_monodromyLog_eq`; on `L`'s range `T^m = 1 - m M` and the logarithm stops at degree 1
(Bourbaki, *Groupes et algèbres de Lie*, ch. II, §6, no. 1). -/
theorem monodromyLog_baseChange_apply_of_intertwine [FiniteDimensional ℚ V]
    (L : A →ₗ[ℂ] ℂ ⊗[ℚ] V) (T : Module.End ℚ V) (M : Module.End ℂ A) (hM : M * M = 0)
    (hT : ∀ x, T.baseChange ℂ (L x) = L ((1 - M) x)) {m : ℕ} (hm : 0 < m)
    (hq : IsNilpotent (T ^ m - 1)) (hV : 0 < Module.finrank ℚ V) (x : A) :
    (e1_monodromyLog T).baseChange ℂ (L x) = -L (M x) := by
  have hTm := baseChange_pow_apply_of_intertwine L T (1 - M) hT m
  have hS : ∀ y, (T ^ m - 1).baseChange ℂ (L y) = L ((-(m : ℂ) • M) y) := by
    intro y
    have hone : (1 : Module.End ℚ V).baseChange ℂ (L y) = L y := by
      rw [Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.id_apply]
    rw [LinearMap.baseChange_sub, LinearMap.sub_apply, hTm, hone, one_sub_pow_of_sq_zero M hM m,
      ← map_sub]
    congr 1
    simp
  have hSk := baseChange_pow_apply_of_intertwine L (T ^ m - 1) (-(m : ℂ) • M) hS
  have hB : ∀ j : ℕ, (-(m : ℂ) • M) ^ (j + 2) = 0 := by
    intro j
    rw [pow_add, pow_two, smul_mul_smul_comm, hM, smul_zero, mul_zero]
  rw [e1_monodromyLog_eq hm hq, LinearMap.baseChange_smul, LinearMap.smul_apply, e1_logUnipotent,
    baseChange_sum_apply]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hV
  rw [hd, zero_add, Finset.sum_range_succ']
  have hzero : ∑ j ∈ Finset.range d, (((-1 : ℚ) ^ (j + 1) / ((j + 1 : ℕ) + 1)) •
      (T ^ m - 1) ^ (j + 1 + 1)).baseChange ℂ (L x) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [LinearMap.baseChange_smul, LinearMap.smul_apply, hSk, hB j, LinearMap.zero_apply, map_zero,
      smul_zero]
  rw [hzero, zero_add, LinearMap.baseChange_smul, LinearMap.smul_apply, hSk, pow_one]
  simp only [pow_zero, Nat.cast_zero, zero_add, div_one, one_smul]
  rw [← algebraMap_smul ℂ ((m : ℚ)⁻¹), LinearMap.smul_apply, map_smul, smul_smul]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [show algebraMap ℚ ℂ ((m : ℚ)⁻¹) * -(m : ℂ) = -1 by
    rw [map_inv₀, map_natCast]; field_simp, neg_one_smul]

set_option maxHeartbeats 400000 in
/-- **I1, the truncated exponential.** If `N_ℂ ∘ L = L ∘ B` with `B² = 0` and the ambient
complex dimension is at least `2`, then `expNil N_ℂ ∘ L = L ∘ (1 + B)`.
Source: `e1_expNil` (the terms of degree `≥ 2` vanish on `L`'s range). -/
theorem expNil_apply_of_intertwine [FiniteDimensional ℚ V]
    (L : A →ₗ[ℂ] ℂ ⊗[ℚ] V) (N : Module.End ℂ (ℂ ⊗[ℚ] V)) (B : Module.End ℂ A)
    (hB : B * B = 0) (hN : ∀ x, N (L x) = L (B x))
    (hdim : 2 ≤ Module.finrank ℂ (ℂ ⊗[ℚ] V)) (x : A) :
    e1_expNil N (L x) = L ((1 + B) x) := by
  have hNk : ∀ (k : ℕ) (y : A), (N ^ k) (L y) = L ((B ^ k) y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, hN, pow_succ', Module.End.mul_apply]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hdim
  rw [e1_expNil, LinearMap.sum_apply, hd, add_comm 2 d, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have hzero : ∑ j ∈ Finset.range d, ((((j + 1 + 1).factorial : ℂ))⁻¹ • N ^ (j + 1 + 1)) (L x) =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [LinearMap.smul_apply, hNk, show j + 1 + 1 = j + 2 by rfl, pow_add, pow_two, hB, mul_zero,
      LinearMap.zero_apply, map_zero, smul_zero]
  rw [hzero, zero_add, LinearMap.smul_apply, LinearMap.smul_apply, hNk, hNk]
  simp [map_add]
  abel

set_option maxHeartbeats 400000 in
/-- Base change of a product of rational endomorphisms.
Source: `LinearMap.baseChange_comp`. -/
theorem baseChange_mul_eq (f g : Module.End ℚ V) :
    (f * g).baseChange ℂ = f.baseChange ℂ * g.baseChange ℂ := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.baseChange_comp]

set_option maxHeartbeats 400000 in
/-- Base change of a power of a rational endomorphism.
Source: `baseChange_mul_eq`, induction on the exponent. -/
theorem baseChange_pow_eq (f : Module.End ℚ V) :
    ∀ k : ℕ, (f ^ k).baseChange ℂ = f.baseChange ℂ ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, LinearMap.baseChange_id]; rfl
  | succ k ih => rw [pow_succ, pow_succ, baseChange_mul_eq, ih]

set_option maxHeartbeats 400000 in
/-- **I1, injectivity.** A complex combination of commuting nilpotent rational endomorphisms,
base-changed to `ℂ`, has a truncated exponential that is a unit.
Source: `LimitMixedHodgeTop2.expNil_isUnit`; `Commute.isNilpotent_sum`. -/
theorem isUnit_expNil_sum_baseChange [FiniteDimensional ℚ V] {ι : Type*} [Fintype ι]
    (N : ι → Module.End ℚ V) (hnil : ∀ j, IsNilpotent (N j))
    (hcomm : ∀ i j, Commute (N i) (N j)) (z : ι → ℂ) :
    IsUnit (e1_expNil (∑ j, z j • (N j).baseChange ℂ)) := by
  refine LimitMixedHodgeTop2.expNil_isUnit ?_
  refine Commute.isNilpotent_sum (fun j _ ↦ ?_) (fun i j _ _ ↦ ?_)
  · obtain ⟨k, hk⟩ := hnil j
    refine IsNilpotent.smul ⟨k, ?_⟩ (z j)
    rw [← baseChange_pow_eq, hk, LinearMap.baseChange_zero]
  · refine ((Commute.smul_left ?_ (z i)).smul_right (z j))
    show _ * _ = _ * _
    rw [← baseChange_mul_eq, ← baseChange_mul_eq, (hcomm i j).eq]

set_option maxHeartbeats 400000 in
/-- A complex combination of intertwined logarithms: if `(N_j)_ℂ ∘ L = -L ∘ M_j` for every `j`,
then `(Σ_j ℓ_j (N_j)_ℂ) ∘ L = L ∘ (-(Σ_j ℓ_j M_j))`.
Source: linearity of `L`. -/
theorem sum_smul_apply_of_intertwine (L : A →ₗ[ℂ] ℂ ⊗[ℚ] V) {ι : Type*} [Fintype ι]
    (N : ι → Module.End ℚ V) (M : ι → Module.End ℂ A) (ℓ : ι → ℂ)
    (h : ∀ j y, (N j).baseChange ℂ (L y) = -L (M j y)) (y : A) :
    (∑ j, ℓ j • (N j).baseChange ℂ) (L y) = L ((-(∑ j, ℓ j • M j)) y) := by
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, h, LinearMap.neg_apply, LinearMap.sum_apply, map_neg, map_sum,
    map_smul, smul_neg, Finset.sum_neg_distrib]

#print axioms monodromyLog_baseChange_apply_of_intertwine
#print axioms expNil_apply_of_intertwine
#print axioms isUnit_expNil_sum_baseChange

end HodgeLean.Foundations.Program.G34Native.G34TwoChart
