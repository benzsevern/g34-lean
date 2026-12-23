module

public import HodgeLean.Foundations.Program.MonodromyLinearLA2Weight

/-! # Monodromy linear algebra: proof obligations -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

section LinearAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem e1_logUnipotent_isNilpotent_aux {A : Module.End K V} (hA : IsNilpotent (A - 1)) :
    IsNilpotent (e1_logUnipotent A) := by
  let x : Module.End K V := A - 1
  let p : Module.End K V :=
    ∑ j ∈ Finset.range (Module.finrank K V), ((-1 : K) ^ j / (j + 1)) • x ^ j
  have hp : Commute p x := by
    exact (Commute.sum_right _ _ x (fun j _ ↦
      (Commute.refl x).pow_right j |>.smul_right _)).symm
  have heq : e1_logUnipotent A = p * x := by
    simp only [e1_logUnipotent, p, x, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [smul_mul_assoc, pow_succ]
  rw [heq]
  exact hp.isNilpotent_mul_left hA

theorem e1_expNil_logUnipotent_aux [CharZero K] {A : Module.End K V} (hA : IsNilpotent (A - 1)) :
    e1_expNil (e1_logUnipotent A) = A := by
  have h : (1 : Module.End K V) + (A - 1) = A := by abel
  rw [← h]
  exact e1_la2_expNil_logUnipotent_add_one hA

theorem e1_monodromyLog_isNilpotent_aux (T : Module.End K V) :
    IsNilpotent (e1_monodromyLog T) := by
  classical
  unfold e1_monodromyLog
  split_ifs with h
  · obtain ⟨n, hn⟩ := e1_logUnipotent_isNilpotent_aux (Nat.find_spec h).2
    refine ⟨n, ?_⟩
    rw [smul_pow, hn, smul_zero]
  · exact IsNilpotent.zero

theorem e1_monodromyLog_eq_aux [CharZero K] {T : Module.End K V} {m : ℕ} (hm : 0 < m)
    (hT : IsNilpotent (T ^ m - 1)) :
    e1_monodromyLog T = ((m : K)⁻¹) • e1_logUnipotent (T ^ m) := by
  classical
  let hex : ∃ r : ℕ, 0 < r ∧ IsNilpotent (T ^ r - 1) := ⟨m, hm, hT⟩
  let r := Nat.find hex
  have hr : 0 < r := (Nat.find_spec hex).1
  have hTr : IsNilpotent (T ^ r - 1) := (Nat.find_spec hex).2
  have hcross : m • e1_logUnipotent (T ^ r) = r • e1_logUnipotent (T ^ m) := by
    rw [← e1_la2_logUnipotent_pow hTr m, ← e1_la2_logUnipotent_pow hT r]
    congr 1
    rw [← pow_mul, ← pow_mul, mul_comm m r]
  unfold e1_monodromyLog
  rw [dif_pos hex]
  change ((r : K)⁻¹) • e1_logUnipotent (T ^ r) = _
  calc
    ((r : K)⁻¹) • e1_logUnipotent (T ^ r) =
        (((r : K) * (m : K))⁻¹) • (m • e1_logUnipotent (T ^ r)) := by
          rw [← Nat.cast_smul_eq_nsmul K, smul_smul]
          congr 1
          field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr),
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)]
    _ = (((r : K) * (m : K))⁻¹) • (r • e1_logUnipotent (T ^ m)) := by rw [hcross]
    _ = ((m : K)⁻¹) • e1_logUnipotent (T ^ m) := by
          rw [← Nat.cast_smul_eq_nsmul K, smul_smul]
          congr 1
          field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr),
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)]

theorem e1_monodromyLog_jordan_aux [CharZero K] {T : Module.End K V} {m : ℕ} (hm : 0 < m)
    (hT : IsNilpotent (T ^ m - 1)) :
    Commute T (e1_monodromyLog T) ∧ e1_expNil ((m : K) • e1_monodromyLog T) = T ^ m ∧
      (T * e1_expNil (-e1_monodromyLog T)) ^ m = 1 := by
  letI : Module ℚ (Module.End K V) :=
    Module.compHom _ ((algebraMap K (Module.End K V)).comp (algebraMap ℚ K))
  let N := e1_monodromyLog T
  have hN : IsNilpotent N := e1_monodromyLog_isNilpotent_aux T
  have hcomm : Commute T N := by
    change Commute T (e1_monodromyLog T)
    rw [e1_monodromyLog_eq_aux hm hT]
    unfold e1_logUnipotent
    apply Commute.smul_right
    apply Commute.sum_right
    intro j hj
    apply Commute.smul_right
    apply Commute.pow_right
    exact ((Commute.refl T).pow_right m).sub_right (Commute.one_right T)
  have hscale : (m : K) • N = e1_logUnipotent (T ^ m) := by
    change (m : K) • e1_monodromyLog T = _
    rw [e1_monodromyLog_eq_aux hm hT, smul_smul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)), one_smul]
  have hscaleNil : IsNilpotent ((m : K) • N) := hN.smul _
  have hexp : e1_expNil ((m : K) • N) = T ^ m := by
    rw [hscale]
    exact e1_expNil_logUnipotent_aux hT
  refine ⟨hcomm, hexp, ?_⟩
  have hcommExp : Commute T (e1_expNil (-N)) := by
    rw [e1_la1_expNil_eq_exp hN.neg]
    unfold IsNilpotent.exp
    exact Commute.sum_right _ _ _ fun j _ ↦
      ((hcomm.neg_right).pow_right j).smul_right _
  rw [hcommExp.mul_pow]
  have hpow : e1_expNil (-N) ^ m = e1_expNil (-(m : K) • N) := by
    have hneg : (-(m : K)) • N = -((m : K) • N) := neg_smul _ _
    rw [hneg, e1_la1_expNil_eq_exp hN.neg, e1_la1_expNil_eq_exp hscaleNil.neg]
    rw [← e1_la2_exp_nsmul m hN.neg]
    congr 2
    rw [← Nat.cast_smul_eq_nsmul K, smul_neg]
  rw [hpow, ← hexp]
  have hneg : (-(m : K)) • N = -((m : K) • N) := neg_smul _ _
  rw [hneg, e1_la1_expNil_eq_exp hscaleNil, e1_la1_expNil_eq_exp hscaleNil.neg]
  exact IsNilpotent.exp_mul_exp_neg_self hscaleNil

theorem e1_monodromyLog_skew_aux [CharZero K] (Q : LinearMap.BilinForm K V) {T : Module.End K V}
    (hT : ∀ x y, Q (T x) (T y) = Q x y) :
    ∀ x y, Q (e1_monodromyLog T x) y + Q x (e1_monodromyLog T y) = 0 := by
  classical
  letI : Module ℚ (Module.End K V) :=
    Module.compHom _ ((algebraMap K (Module.End K V)).comp (algebraMap ℚ K))
  unfold e1_monodromyLog
  split_ifs with hex
  · let r := Nat.find hex
    have hr : IsNilpotent (T ^ r - 1) := (Nat.find_spec hex).2
    have hL : IsNilpotent (e1_logUnipotent (T ^ r)) :=
      e1_logUnipotent_isNilpotent_aux hr
    have hpow (n : ℕ) (x y : V) : Q ((T ^ n) x) ((T ^ n) y) = Q x y := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ']
          change Q (T ((T ^ n) x)) (T ((T ^ n) y)) = _
          rw [hT, ih]
    have hexp : IsNilpotent.exp (e1_logUnipotent (T ^ r)) = T ^ r := by
      rw [← e1_la1_expNil_eq_exp hL]
      exact e1_expNil_logUnipotent_aux hr
    have hskew := e1_la2_nilpotent_skew_of_exp_isometry Q hL (by
      intro x y
      rw [hexp]
      exact hpow r x y)
    intro x y
    simp only [LinearMap.smul_apply, map_smul]
    rw [← smul_add, hskew x y, smul_zero]
  · simp

theorem e1_pow_sub_one_pow_eq_zero_aux [CharZero K] {T : Module.End K V} {m k : ℕ} (hm : 0 < m)
    (hT : IsNilpotent (T ^ m - 1)) (hN : e1_monodromyLog T ^ (k + 1) = 0) :
    (T ^ m - 1) ^ (k + 1) = 0 := by
  letI : Module ℚ (Module.End K V) :=
    Module.compHom _ ((algebraMap K (Module.End K V)).comp (algebraMap ℚ K))
  let N := e1_monodromyLog T
  have hscale : (m : K) • N = e1_logUnipotent (T ^ m) := by
    change (m : K) • e1_monodromyLog T = _
    rw [e1_monodromyLog_eq_aux hm hT, smul_smul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)), one_smul]
  have hx : ((m : K) • N) ^ (k + 1) = 0 := by
    rw [smul_pow, hN, smul_zero]
  have hlog : IsNilpotent (e1_logUnipotent (T ^ m)) :=
    e1_logUnipotent_isNilpotent_aux hT
  have hexp : IsNilpotent.exp ((m : K) • N) = T ^ m := by
    rw [hscale, ← e1_la1_expNil_eq_exp hlog]
    exact e1_expNil_logUnipotent_aux hT
  rw [← hexp]
  exact e1_la2_exp_sub_one_pow_eq_zero hx

theorem e1_weightFiltration_isWeight_aux {N : Module.End K V} (hN : IsNilpotent N) (w : ℤ) :
    e1_IsWeightFiltrationOf N w (e1_weightFiltration N w) := by
  exact
    { mono := e1_la2_weight_mono N w
      bot := e1_la2_weight_bot hN w
      top := e1_la2_weight_top hN w
      map_le := e1_la2_weight_map N w
      surj := e1_la2_weight_surj N w
      inj := e1_la2_weight_inj hN w }

theorem e1_weightFiltration_unique_aux {N : Module.End K V} {w : ℤ} {W : ℤ → Submodule K V}
    (h : e1_IsWeightFiltrationOf N w W) :
    W = e1_weightFiltration N w := by
  obtain ⟨a, ha⟩ := h.bot
  obtain ⟨c, hc⟩ := h.top
  let n : ℕ := (c - a).natAbs + 1
  have hca : c - 2 * (n : ℤ) ≤ a := by
    dsimp [n]
    have := @Int.le_natAbs (c - a)
    omega
  have hpow : N ^ n = 0 := by
    ext x
    have hx : x ∈ W c := by rw [hc]; exact Submodule.mem_top
    have hmem := e1_la2_weight_pow_mem h n hx
    have hzero : (N ^ n) x ∈ W a := h.mono hca hmem
    rw [ha] at hzero
    exact hzero
  exact e1_la2_weight_unique h
    (e1_weightFiltration_isWeight_aux ⟨n, hpow⟩ w)

theorem e1_weightFiltration_weightOne_aux {N : Module.End K V} (hN : N ^ 2 = 0) (k : ℤ) :
    e1_weightFiltration N 1 k =
      if k ≤ -1 then ⊥ else if k = 0 then LinearMap.range N
      else if k = 1 then LinearMap.ker N else ⊤ := by
  split_ifs with hkneg hk0 hk1
  · apply le_antisymm
    · rw [e1_weightFiltration]
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      have hj2 : 2 ≤ j := by omega
      rw [show N ^ j = 0 from pow_eq_zero_of_le hj2 hN]
      simp
    · exact bot_le
  · subst k
    apply le_antisymm
    · rw [e1_weightFiltration]
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      rintro x ⟨hxker, hxrange⟩
      rcases j with _ | j
      · omega
      · rcases hxrange with ⟨y, rfl⟩
        refine ⟨(N ^ j) y, ?_⟩
        simp [pow_succ']
    · refine le_iSup₂_of_le 1 (by norm_num) ?_
      rintro x ⟨y, rfl⟩
      constructor
      · norm_num
        simpa [pow_two] using LinearMap.congr_fun hN y
      · exact ⟨y, rfl⟩
  · subst k
    apply le_antisymm
    · rw [e1_weightFiltration]
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      rcases j with _ | j
      · simpa using inf_le_left
      · have hjpow : N ^ (j + 2) = 0 := by
          apply pow_eq_zero_of_le (by omega) hN
        rintro x ⟨hxker, hxrange⟩
        rcases hxrange with ⟨y, rfl⟩
        change N ((N ^ (j + 1)) y) = 0
        change (N * N ^ (j + 1)) y = 0
        rw [← pow_succ']
        rw [hjpow, LinearMap.zero_apply]
    · refine le_iSup₂_of_le 0 (by norm_num) ?_
      simp [Module.End.one_eq_id]
  · apply top_unique
    have hk2 : 2 ≤ k := by omega
    refine le_iSup₂_of_le 0 (by omega) ?_
    have hkNat : 2 ≤ k.toNat := by omega
    have hidx : (k - 1 + (↑(0 : ℕ) : ℤ) + 1).toNat = k.toNat := by omega
    rw [hidx]
    rw [show N ^ k.toNat = 0 from pow_eq_zero_of_le hkNat hN]
    simp [Module.End.one_eq_id]

end LinearAlgebra

section Rational

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem e1_quasiUnipotent_of_lattice_aux {T : Module.End ℚ V} {Λ : Submodule ℤ V}
    (hΛ : e1_IsIntegralLattice T Λ)
    (hT : ∀ μ : ℂ, Module.End.HasEigenvalue (T.baseChange ℂ) μ → ‖μ‖ = 1) :
    ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1) := by
  exact e1_la2_quasiUnipotent_of_lattice hΛ hT

end Rational

section Tate

theorem e1_tate_monodromyLog_aux :
    e1_monodromyLog e1_tateT = e1_tateN := by
  classical
  have hx : (e1_tateT - 1) ^ 2 = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;>
      simp [e1_tateT, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail, Pi.single_apply]
  have ht : IsNilpotent (e1_tateT ^ 1 - 1) := ⟨2, by simpa using hx⟩
  unfold e1_monodromyLog
  split_ifs with h
  · have hfind : Nat.find h = 1 := by
      apply (Nat.find_eq_iff h).mpr
      constructor
      · exact ⟨one_pos, ht⟩
      · intro n hn
        omega
    rw [hfind]
    simp only [Nat.cast_one, inv_one, one_smul, pow_one, e1_logUnipotent]
    rw [show Module.finrank ℚ (Fin 2 → ℚ) = 2 by simp]
    simp [Finset.sum_range_succ, hx]
    rw [e1_tateT, e1_tateN]
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · exact (h ⟨1, one_pos, ht⟩).elim

theorem e1_hyperbolic_not_quasiUnipotent_aux :
    ¬ ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_hyperbolicT ^ m - 1) := by
  rintro ⟨m, hm, hnil⟩
  have htrnil := LinearMap.isNilpotent_trace_of_isNilpotent hnil
  rw [isNilpotent_iff_eq_zero] at htrnil
  let b := Pi.basisFun ℚ (Fin 2)
  have hmat : LinearMap.toMatrix b b e1_hyperbolicT = !![2, 1; 1, 1] := by
    simpa [b] using (show LinearMap.toMatrix' e1_hyperbolicT = !![2, 1; 1, 1] by
      simp [e1_hyperbolicT])
  have htrace :
      (((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) ^ m).trace) = 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℚ b] at htrnil
    simp only [map_sub, LinearMap.toMatrix_one, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat] at htrnil
    rw [← LinearMap.toMatrix_pow, hmat] at htrnil
    linarith
  have hbnd := e1_la2_hyperbolic_matrix_bound m
  rw [Matrix.trace_fin_two] at htrace
  have h11 := hbnd.2 1 1
  have hstrict : (2 : ℚ) <
      ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) ^ m) 0 0 +
      ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) ^ m) 1 1 := by
    by_cases hm1 : m = 1
    · subst m
      norm_num
    · have hm2 : 2 ≤ m := by omega
      have hp4 : (4 : ℚ) ≤ 2 ^ m := by
        exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm2
      linarith [hbnd.1]
  linarith

end Tate

end HodgeLean.Foundations.Program
