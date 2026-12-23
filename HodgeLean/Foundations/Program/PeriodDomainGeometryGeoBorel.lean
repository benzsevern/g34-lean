module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHodge
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorBorel

@[expose] public section

/-!
# Borel's eigenvalue theorem from the distance estimates

Let `Φ` be the fixed-fibre period map of a polarized variation over `Δ*` and `T` its monodromy.
Deck translation by `k` moves `Φ(z₀)` to `T^{-k} Φ(z₀)`, at hyperbolic distance
`d(z₀, z₀ + k) ≤ 2 log(1 + k / Im z₀)`. A horizontal Schwarz--Pick bound `d(Φ z₁, Φ z₂) ≤ A d(z₁, z₂)`
and a Hodge-norm comparison `K_{G₂} ≤ exp(C d(G₁, G₂)) K_{G₁}` then bound `K(T^{±k} x)` by a
polynomial in `k` times `K(x)`, so an eigenvalue `μ` has `|μ|^{±2k}` of polynomial growth and
`|μ| = 1`.
-/

noncomputable section

open Module Set Filter Topology
open scoped TensorProduct ComplexConjugate UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Growth

/-- A sequence bounded by a power of `1 + k / y` has ratio at most one. -/
theorem PeriodDomainGeometryGeo_le_one_of_pow_le {r y q : ℝ} (hy : 0 < y)
    (h : ∀ k : ℕ, r ^ k ≤ ((1 + k / y) ^ 2) ^ q) : r ≤ 1 := by
  by_contra hr
  push Not at hr
  set p := ⌈2 * q⌉₊
  set M := (1 + 1 / y) ^ p
  have hM : 0 < M := by positivity
  have hbound : ∀ k : ℕ, 1 ≤ k → r ^ k ≤ M * (k : ℝ) ^ p := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hb : 1 ≤ 1 + (k : ℝ) / y := by
      have : 0 ≤ (k : ℝ) / y := by positivity
      linarith
    calc r ^ k ≤ ((1 + k / y) ^ 2) ^ q := h k
      _ = (1 + k / y) ^ (2 * q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ (1 + k / y) ^ (p : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil _)
      _ = (1 + k / y) ^ p := Real.rpow_natCast _ _
      _ ≤ ((1 + 1 / y) * k) ^ p := by
          apply pow_le_pow_left₀ (by linarith)
          rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
          linarith
      _ = M * (k : ℝ) ^ p := by rw [mul_pow]
  have t := tendsto_pow_const_div_const_pow_of_one_lt p hr
  obtain ⟨k, hk, hk1⟩ := ((t.eventually (gt_mem_nhds (inv_pos.mpr hM))).and
    (eventually_ge_atTop 1)).exists
  have hrk : 0 < r ^ k := pow_pos (by linarith) k
  have h1 := hbound k hk1
  rw [div_lt_iff₀ hrk] at hk
  have : M * (k : ℝ) ^ p < M * (M⁻¹ * r ^ k) := mul_lt_mul_of_pos_left hk hM
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at this
  linarith

end Growth

section Hodge

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

theorem PeriodDomainGeometryGeo_hodgeNormSq_smul (n : ℤ) (Q : LinearMap.BilinForm ℚ V)
    (G : d1b_Flag V) (c : ℂ) (x : ℂ ⊗[ℚ] V) :
    d1b_hodgeNormSq n Q G (c • x) = ‖c‖ ^ 2 * d1b_hodgeNormSq n Q G x := by
  simp only [d1b_hodgeNormSq, d1b_hodgeForm, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, mul_comm _ c, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast
  rw [Complex.re_ofReal_mul]

theorem PeriodDomainGeometryGeo_hodgeNormSq_nonneg {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) (x : ℂ ⊗[ℚ] V) :
    0 ≤ d1b_hodgeNormSq n Q G x := by
  by_cases hx : x = 0
  · simp [hx, d1b_hodgeNormSq, d1b_hodgeForm]
  · exact (PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f hG hx).le

end Hodge

section Borel

variable (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

/-- **Borel's eigenvalue theorem**, from a horizontal Schwarz--Pick bound for the fixed-fibre
period map and an exponential Hodge-norm comparison along the distance. -/
theorem PeriodDomainGeometryGeo_borel
    (hmem : ∀ z : ℍ, d1b_vhsPeriodMap W z₀ z ∈
      d1_PeriodDomain W.weight (W.Q (e1_cover z₀)) (d1_hodgeNumbers W (e1_cover z₀)))
    (hvadd1 : ∀ z : ℍ, d1b_vhsPeriodMap W z₀ ((1 : ℝ) +ᵥ z) =
      d1b_act (LinearEquiv.baseChange ℚ ℂ _ _ (e1_monodromy W z₀).symm)
        (d1b_vhsPeriodMap W z₀ z))
    (hdist : ∃ A : ℝ, 0 < A ∧ ∀ z₁ z₂ : ℍ,
      d1b_dist W.weight (W.Q (e1_cover z₀)) (d1_hodgeNumbers W (e1_cover z₀))
        (d1b_vhsPeriodMap W z₀ z₁) (d1b_vhsPeriodMap W z₀ z₂) ≤ ENNReal.ofReal (A * dist z₁ z₂))
    (hnorm : ∃ C : ℝ, 0 < C ∧ ∀ G₁ G₂ : d1b_Flag (W.L.fiber (e1_cover z₀)),
      G₁ ∈ d1_PeriodDomain W.weight (W.Q (e1_cover z₀)) (d1_hodgeNumbers W (e1_cover z₀)) →
      G₂ ∈ d1_PeriodDomain W.weight (W.Q (e1_cover z₀)) (d1_hodgeNumbers W (e1_cover z₀)) →
      ∀ r : ℝ, 0 ≤ r →
      d1b_dist W.weight (W.Q (e1_cover z₀)) (d1_hodgeNumbers W (e1_cover z₀)) G₁ G₂ ≤
        ENNReal.ofReal r → ∀ x,
        d1b_hodgeNormSq W.weight (W.Q (e1_cover z₀)) G₂ x ≤
          Real.exp (C * r) * d1b_hodgeNormSq W.weight (W.Q (e1_cover z₀)) G₁ x) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((e1_T W z₀).baseChange ℂ) μ → ‖μ‖ = 1 := by
  obtain ⟨A, hA, hd⟩ := hdist
  obtain ⟨C, hC, hK⟩ := hnorm
  set n := W.weight
  set Q := W.Q (e1_cover z₀)
  set f := d1_hodgeNumbers W (e1_cover z₀)
  set Φ := d1b_vhsPeriodMap W z₀
  set K : ℍ → (ℂ ⊗[ℚ] W.L.fiber (e1_cover z₀)) → ℝ := fun z x ↦ d1b_hodgeNormSq n Q (Φ z) x
  set g := LinearEquiv.baseChange ℚ ℂ _ _ (e1_monodromy W z₀).symm
  have hg : e1bor_IsRealIsometry Q g :=
    e1bor_IsRealIsometry.baseChange _ (e1bor_monodromy_symm_isometry W z₀)
  -- equivariance
  have hK1 : ∀ z : ℍ, ∀ x, K ((1 : ℝ) +ᵥ z) x = K z ((e1_T W z₀).baseChange ℂ x) := by
    intro z x
    have h := PeriodDomainGeometryGeo_hodgeNormSq_act n Q f hg (hmem z)
      ((e1_T W z₀).baseChange ℂ x)
    rw [e1bor_baseChange_symm_T] at h
    simp only [K]
    rw [hvadd1 z]
    exact h
  have hvadd : ∀ k : ℕ, ∀ x, K ((k : ℝ) +ᵥ z₀) x = K z₀ ((e1_T W z₀ ^ k).baseChange ℂ x) := by
    intro k
    induction k with
    | zero => intro x; simp only [Nat.cast_zero, zero_vadd, pow_zero, LinearMap.baseChange_one]; rfl
    | succ k ih =>
      intro x
      rw [show ((k + 1 : ℕ) : ℝ) +ᵥ z₀ = (1 : ℝ) +ᵥ ((k : ℝ) +ᵥ z₀) by
        rw [vadd_vadd]; push_cast; ring_nf, hK1, ih, pow_succ, LinearMap.baseChange_mul]
      rfl
  -- the growth bound
  set y := z₀.im
  have hy : 0 < y := z₀.im_pos
  have hexp : ∀ k : ℕ, Real.exp (C * (A * dist z₀ ((k : ℝ) +ᵥ z₀))) ≤
      ((1 + k / y) ^ 2) ^ (C * A) := by
    intro k
    have h := e1bor_exp_dist_vadd_le z₀ k
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at h
    rw [show C * (A * dist z₀ ((k : ℝ) +ᵥ z₀)) = dist z₀ ((k : ℝ) +ᵥ z₀) * (C * A) by ring,
      Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le h (by positivity)
  have hgrow : ∀ k : ℕ, ∀ x,
      K z₀ ((e1_T W z₀ ^ k).baseChange ℂ x) ≤ ((1 + k / y) ^ 2) ^ (C * A) * K z₀ x ∧
      K z₀ x ≤ ((1 + k / y) ^ 2) ^ (C * A) * K z₀ ((e1_T W z₀ ^ k).baseChange ℂ x) := by
    intro k x
    have hr : 0 ≤ A * dist z₀ ((k : ℝ) +ᵥ z₀) := by positivity
    have h1 := hK (Φ z₀) (Φ ((k : ℝ) +ᵥ z₀)) (hmem z₀) (hmem _) _ hr (hd z₀ _) x
    have h2 := hK (Φ ((k : ℝ) +ᵥ z₀)) (Φ z₀) (hmem _) (hmem z₀) _ hr
      (by rw [dist_comm]; exact hd _ z₀) x
    have hK0 : 0 ≤ K z₀ x := (PeriodDomainGeometryGeo_hodgeNormSq_nonneg (hmem z₀) x)
    have hK1 : 0 ≤ K ((k : ℝ) +ᵥ z₀) x :=
      (PeriodDomainGeometryGeo_hodgeNormSq_nonneg (hmem _) x)
    change K ((k : ℝ) +ᵥ z₀) x ≤ _ * K z₀ x at h1
    change K z₀ x ≤ _ * K ((k : ℝ) +ᵥ z₀) x at h2
    rw [hvadd] at h1 h2
    have hK2 : 0 ≤ K z₀ ((e1_T W z₀ ^ k).baseChange ℂ x) := by rw [← hvadd]; exact hK1
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (hexp k) hK0),
      h2.trans (mul_le_mul_of_nonneg_right (hexp k) hK2)⟩
  -- the eigenvalue
  intro μ hμ
  obtain ⟨w, hwv⟩ := hμ.exists_hasEigenvector
  have hw0 : w ≠ 0 := hwv.2
  have hpow : ∀ k : ℕ, (e1_T W z₀ ^ k).baseChange ℂ w = μ ^ k • w := fun k ↦ by
    rw [LinearMap.baseChange_pow]; exact hwv.pow_apply k
  have hKw : 0 < K z₀ w := PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f (hmem z₀) hw0
  have hsm : ∀ k : ℕ, K z₀ (μ ^ k • w) = (‖μ‖ ^ 2) ^ k * K z₀ w := fun k ↦ by
    simp only [K]
    rw [PeriodDomainGeometryGeo_hodgeNormSq_smul, norm_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hup : ∀ k : ℕ, (‖μ‖ ^ 2) ^ k ≤ ((1 + k / y) ^ 2) ^ (C * A) := fun k ↦ by
    have h := (hgrow k w).1
    rw [hpow, hsm] at h
    exact le_of_mul_le_mul_right h hKw
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have h := (hgrow 1 w).2
    rw [hpow, hsm] at h
    simp at h
    linarith
  have hm : 0 < ‖μ‖ ^ 2 := by positivity
  have hlow : ∀ k : ℕ, (‖μ‖ ^ 2)⁻¹ ^ k ≤ ((1 + k / y) ^ 2) ^ (C * A) := fun k ↦ by
    have h := (hgrow k w).2
    rw [hpow, hsm] at h
    have hmk : 0 < (‖μ‖ ^ 2) ^ k := pow_pos hm k
    rw [inv_pow, ← one_div, div_le_iff₀ hmk]
    have h3 : 1 * K z₀ w ≤ (((1 + k / y) ^ 2) ^ (C * A) * (‖μ‖ ^ 2) ^ k) * K z₀ w := by
      rw [one_mul, mul_assoc]; exact h
    exact le_of_mul_le_mul_right h3 hKw
  have h1 := PeriodDomainGeometryGeo_le_one_of_pow_le hy hup
  have h2 := PeriodDomainGeometryGeo_le_one_of_pow_le hy hlow
  rw [inv_le_one₀ hm] at h2
  have : ‖μ‖ ^ 2 = 1 := le_antisymm h1 h2
  have hn : 0 ≤ ‖μ‖ := norm_nonneg _
  nlinarith

end Borel

end HodgeLean.Foundations.Program
