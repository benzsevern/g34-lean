module

public import HodgeLean.Foundations.Program.MonodromyLinearLA1
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Trace

open scoped Topology PowerSeries.WithPiTopology

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

theorem e1_la2_hyperbolic_matrix_bound (m : ℕ) :
    (2 : ℚ) ^ m ≤ ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) ^ m) 0 0 ∧
    ∀ i j, 0 ≤ ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) ^ m) i j := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ']
      constructor
      · rw [pow_succ]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        have h00 := ih.1
        have h01 := ih.2 0 1
        norm_num at h00 h01 ⊢
        linarith
      · intro i j
        fin_cases i <;> fin_cases j <;>
          simp only [pow_succ', Matrix.mul_apply, Fin.sum_univ_two] <;>
          have h00 := ih.2 0 0 <;>
          have h01 := ih.2 0 1 <;>
          have h10 := ih.2 1 0 <;>
          have h11 := ih.2 1 1 <;>
          norm_num at h00 h01 h10 h11 ⊢ <;> linarith

theorem e1_la2_aeval_eq_trunc {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [T2Space S] [CompleteSpace S] [IsLinearTopology S S] [ContinuousSMul R S]
    {a : S} {n : ℕ} (ha : PowerSeries.HasEval a) (han : a ^ n = 0)
    (f : PowerSeries R) :
    PowerSeries.aeval ha f = Polynomial.aeval a (PowerSeries.trunc n f) := by
  rw [PowerSeries.aeval_eq_sum, Polynomial.aeval_def,
    PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [Algebra.smul_def]
  apply tsum_eq_sum
  intro b hb
  simp only [Finset.mem_range, not_lt] at hb
  rw [pow_eq_zero_of_le hb han, mul_zero]

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local instance e1_la2_moduleRatEnd : Module ℚ (Module.End K V) :=
  Module.compHom _ ((algebraMap K (Module.End K V)).comp (algebraMap ℚ K))

theorem e1_la2_expNil_logUnipotent_add_one {x : Module.End K V} (hx : IsNilpotent x) :
    e1_expNil (e1_logUnipotent (1 + x)) = 1 + x := by
  let n := Module.finrank K V
  have hxn : x ^ n = 0 := e1_la1_nilpotent_pow_finrank_eq_zero hx
  let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ n}
  let S := Polynomial K ⧸ I
  let z : S := Ideal.Quotient.mk I Polynomial.X
  have hz : z ^ n = 0 := by
    dsimp [z]
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  letI : UniformSpace K := ⊥
  letI : UniformSpace S := ⊥
  letI : ContinuousSMul K S := DiscreteTopology.instContinuousSMul K S
  have hzev : PowerSeries.HasEval z := by
    rw [PowerSeries.hasEval_def]
    exact IsNilpotent.isTopologicallyNilpotent (⟨n, hz⟩ : IsNilpotent z)
  have hid := congrArg (PowerSeries.aeval hzev) (PowerSeries.subst_exp_log K)
  simp only [map_add, map_one] at hid
  rw [PowerSeries.coe_aeval, PowerSeries.eval₂_X] at hid
  have hcomp := PowerSeries.comp_aeval (R := K) (S := PowerSeries K) (T := S)
    (a := PowerSeries.log K) PowerSeries.HasSubst.log.hasEval
    (ε := PowerSeries.aeval hzev) (PowerSeries.continuous_aeval hzev)
  let l : S := PowerSeries.aeval hzev (PowerSeries.log K)
  have hl : l = Polynomial.aeval z (PowerSeries.trunc n (PowerSeries.log K)) :=
    e1_la2_aeval_eq_trunc hzev hz _
  have hq0 : (PowerSeries.trunc n (PowerSeries.log K)).coeff 0 = 0 := by
    simp [PowerSeries.coeff_trunc]
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hq0
  have hln : l ^ n = 0 := by
    rw [hl, hq, map_mul, Polynomial.aeval_X, mul_pow, hz, zero_mul]
  have hlev : PowerSeries.HasEval l := by
    rw [PowerSeries.hasEval_def]
    exact IsNilpotent.isTopologicallyNilpotent ⟨n, hln⟩
  have hnested : PowerSeries.aeval hlev (PowerSeries.exp K) = 1 + z := by
    rw [← hid, ← PowerSeries.coe_aeval hzev]
    rw [← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log,
      PowerSeries.substAlgHom_eq_aeval]
    simpa [l] using
      (congrArg (fun f : PowerSeries K →ₐ[K] S ↦ f (PowerSeries.exp K)) hcomp).symm
  let φ : Polynomial K →+* Module.End K V :=
    Polynomial.eval₂RingHom' (algebraMap K (Module.End K V)) x
      (fun a ↦ Algebra.commutes a x)
  have hφI : I ≤ RingHom.ker φ := by
    dsimp [I]
    rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_singleton_iff] at hp
    subst p
    change Polynomial.eval₂ (algebraMap K (Module.End K V)) x (Polynomial.X ^ n) = 0
    simp [hxn]
  let ρ : S →+* Module.End K V := Ideal.Quotient.lift I φ hφI
  have hρz : ρ z = x := by
    change Polynomial.eval₂ (algebraMap K (Module.End K V)) x Polynomial.X = x
    simp
  have hρC (a : K) : ρ ((algebraMap K S) a) = (algebraMap K (Module.End K V)) a := by
    change φ (Polynomial.C a) = _
    change Polynomial.eval₂ (algebraMap K (Module.End K V)) x (Polynomial.C a) = _
    simp
  have hρpoly (y : S) (p : Polynomial K) :
      ρ (Polynomial.aeval y p) =
        Polynomial.eval₂ (algebraMap K (Module.End K V)) (ρ y) p := by
    rw [Polynomial.aeval_def]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial j a => simp [Polynomial.eval₂_monomial, hρC]
  have hρl : ρ l = e1_logUnipotent (1 + x) := by
    rw [hl, hρpoly, hρz, e1_logUnipotent, add_sub_cancel_left]
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    let f : ℕ → Module.End K V := fun j ↦
      (algebraMap K (Module.End K V)) (PowerSeries.coeff j (PowerSeries.log K)) * x ^ j
    have hlast : f n = 0 := by simp [f, hxn]
    rw [← add_zero (∑ j ∈ Finset.range n, f j), ← hlast, ← Finset.sum_range_succ]
    rw [Finset.sum_range_succ']
    simp only [f, PowerSeries.coeff_log, if_pos, map_zero, zero_mul, zero_add, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Nat.succ_ne_zero, if_false]
    norm_num [pow_add, Algebra.smul_def]
  have hexp : PowerSeries.aeval hlev (PowerSeries.exp K) =
      Polynomial.aeval l (PowerSeries.trunc n (PowerSeries.exp K)) :=
    e1_la2_aeval_eq_trunc hlev hln _
  have hρexp : ρ (PowerSeries.aeval hlev (PowerSeries.exp K)) = e1_expNil (ρ l) := by
    rw [hexp, hρpoly, PowerSeries.eval₂_trunc_eq_sum_range]
    unfold e1_expNil
    apply Finset.sum_congr rfl
    intro j hj
    simp [PowerSeries.coeff_exp, Algebra.smul_def]
  have := congrArg ρ hnested
  rw [hρexp, map_add, map_one, hρz, hρl] at this
  exact this

theorem e1_la2_exp_eq_one_iff {x : Module.End K V} (hx : IsNilpotent x) :
    IsNilpotent.exp x = 1 ↔ x = 0 := by
  constructor
  · intro hexp
    have hx0 := hx
    obtain ⟨r, hr⟩ := hx
    let n := r + 1
    have hn : x ^ n = 0 := pow_eq_zero_of_le (by simp [n]) hr
    rw [IsNilpotent.exp_eq_sum hn] at hexp
    have hexp' : ∑ i ∈ Finset.range (n + 1),
        ((i.factorial : ℚ)⁻¹) • x ^ i = 1 := by
      rw [Finset.sum_range_succ, hn, smul_zero, add_zero]
      exact hexp
    rw [Finset.sum_range_succ'] at hexp'
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      add_eq_right] at hexp'
    let u : Module.End K V :=
      ∑ j ∈ Finset.range n, (((j + 1).factorial : ℚ)⁻¹) • x ^ j
    have hxu : x * u = 0 := by
      dsimp [u]
      rw [Finset.mul_sum]
      simpa only [mul_smul_comm, ← pow_succ'] using hexp'
    have hu1 : IsNilpotent (u - 1) := by
      rw [show u - 1 = ∑ j ∈ Finset.Ico 1 n,
          (((j + 1).factorial : ℚ)⁻¹) • x ^ j by
        dsimp [u]
        have hone : ∑ j ∈ Finset.range 1,
            (((j + 1).factorial : ℚ)⁻¹) • x ^ j = 1 := by simp
        rw [← hone]
        calc
          (∑ j ∈ Finset.range n, (((j + 1).factorial : ℚ)⁻¹) • x ^ j) -
              ∑ j ∈ Finset.range 1, (((j + 1).factorial : ℚ)⁻¹) • x ^ j =
              ((∑ j ∈ Finset.range 1, (((j + 1).factorial : ℚ)⁻¹) • x ^ j) +
                ∑ j ∈ Finset.Ico 1 n, (((j + 1).factorial : ℚ)⁻¹) • x ^ j) -
              ∑ j ∈ Finset.range 1, (((j + 1).factorial : ℚ)⁻¹) • x ^ j := by
                have hsplit := Finset.sum_range_add_sum_Ico
                  (f := fun j ↦ (((j + 1).factorial : ℚ)⁻¹) • x ^ j)
                  (m := 1) (n := n) (by simp [n])
                rw [← hsplit]
          _ = _ := by abel]
      apply Commute.isNilpotent_sum
      · intro j hj
        exact (IsNilpotent.pow_of_pos hx0
          (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hj).1))).smul _
      · intro i j hi hj
        exact ((Commute.refl x).pow_pow i j).smul_left _ |>.smul_right _
    have hu : IsUnit u := by
      rw [show u = 1 + (u - 1) by abel]
      exact hu1.isUnit_one_add
    calc
      x = (x * u) * (↑hu.unit⁻¹ : Module.End K V) := by
        rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
      _ = 0 := by rw [hxu, zero_mul]
  · rintro rfl
    exact IsNilpotent.exp_zero

theorem e1_la2_exp_injective_of_commute {x y : Module.End K V}
    (hxy : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y)
    (h : IsNilpotent.exp x = IsNilpotent.exp y) : x = y := by
  have hsub : IsNilpotent (x - y) := by
    rw [sub_eq_add_neg]
    exact hxy.neg_right.isNilpotent_add hx hy.neg
  apply sub_eq_zero.mp
  rw [← e1_la2_exp_eq_one_iff hsub]
  rw [sub_eq_add_neg]
  rw [IsNilpotent.exp_add_of_commute hxy.neg_right hx hy.neg, h,
    IsNilpotent.exp_mul_exp_neg_self hy]

theorem e1_la2_exp_nsmul (n : ℕ) {x : Module.End K V} (hx : IsNilpotent x) :
    IsNilpotent.exp (n • x) = IsNilpotent.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul, IsNilpotent.exp_add_of_commute]
      · rw [ih, pow_succ']
        exact (Commute.refl (IsNilpotent.exp x)).pow_left n
      · simpa only [nsmul_eq_mul, Nat.cast_id] using
          (Commute.refl x).smul_left (n : ℕ)
      · simpa only [nsmul_eq_mul, Nat.cast_id] using hx.smul (n : ℕ)
      · exact hx

theorem e1_la2_commute_nsmul (n : ℕ) {x y : Module.End K V} (hxy : Commute x y) :
    Commute x (n • y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul]
      exact ih.add_right hxy

theorem e1_la2_exp_sub_one_pow_eq_zero {x : Module.End K V} {q : ℕ}
    (hx : x ^ q = 0) : (IsNilpotent.exp x - 1) ^ q = 0 := by
  let u : Module.End K V :=
    ∑ j ∈ Finset.range q, (((j + 1).factorial : ℚ)⁻¹) • x ^ j
  have hfac : IsNilpotent.exp x - 1 = x * u := by
    have hx' : x ^ (q + 1) = 0 := by rw [pow_succ, hx, zero_mul]
    rw [IsNilpotent.exp_eq_sum hx', Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    rw [add_sub_cancel_right]
    dsimp [u]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_smul_comm, ← pow_succ']
  have hcomm : Commute x u := by
    dsimp [u]
    exact Commute.sum_right _ _ _ fun j _ ↦ ((Commute.refl x).pow_right j).smul_right _
  rw [hfac, hcomm.mul_pow]
  rw [hx, zero_mul]

theorem e1_la2_nilpotent_skew_of_exp_isometry (Q : LinearMap.BilinForm K V)
    {L : Module.End K V} (hL : IsNilpotent L)
    (hiso : ∀ x y, Q (IsNilpotent.exp L x) (IsNilpotent.exp L y) = Q x y) :
    ∀ x y, Q (L x) y + Q x (L y) = 0 := by
  intro x y
  let d := Module.finrank K V
  have hLd : L ^ d = 0 := e1_la1_nilpotent_pow_finrank_eq_zero hL
  by_cases hd : d < 2
  · have hL0 : L = 0 := by
      by_cases hd0 : d = 0
      · have : Subsingleton V := Module.finrank_zero_iff.mp hd0
        exact Subsingleton.elim _ _
      · have hd1 : d = 1 := by omega
        simpa [hd1] using hLd
    simp [hL0]
  let P : Polynomial K :=
    ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
      Polynomial.monomial (i + j)
        (((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) * Q ((L ^ j) x) ((L ^ i) y))
  have hpowIso (n : ℕ) (a b : V) : Q ((IsNilpotent.exp L ^ n) a)
      ((IsNilpotent.exp L ^ n) b) = Q a b := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ']
        change Q (IsNilpotent.exp L ((IsNilpotent.exp L ^ n) a))
          (IsNilpotent.exp L ((IsNilpotent.exp L ^ n) b)) = _
        rw [hiso, ih]
  have heval (n : ℕ) : P.eval (n : K) = Q x y := by
    have hnL : IsNilpotent ((n : K) • L) := hL.smul _
    have hnLd : ((n : K) • L) ^ d = 0 := by rw [smul_pow, hLd, smul_zero]
    have hexp : IsNilpotent.exp ((n : K) • L) = IsNilpotent.exp L ^ n := by
      rw [← e1_la2_exp_nsmul n hL, ← Nat.cast_smul_eq_nsmul K]
    calc
      P.eval (n : K) = Q (IsNilpotent.exp ((n : K) • L) x)
          (IsNilpotent.exp ((n : K) • L) y) := by
        rw [IsNilpotent.exp_eq_sum hnLd]
        dsimp [P]
        simp_rw [Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_monomial, smul_pow, LinearMap.sum_apply, map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        have hrat (q : ℚ) (f : Module.End K V) (v : V) :
            (q • f) v = (algebraMap ℚ K q) • f v := by rfl
        rw [hrat, hrat]
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, map_inv₀, map_natCast, pow_add]
        ring
      _ = Q ((IsNilpotent.exp L ^ n) x) ((IsNilpotent.exp L ^ n) y) := by rw [hexp]
      _ = Q x y := hpowIso n x y
  have hP : P = Polynomial.C (Q x y) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem
      (Nat.cast_injective : Function.Injective (fun n : ℕ ↦ (n : K)))
    intro n
    simp [heval]
  have hcoeff : P.coeff 1 = 0 := by rw [hP]; simp
  rw [show P.coeff 1 = Q (L x) y + Q x (L y) by
    classical
    have hd2 : 2 ≤ d := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hd2
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [ht]
    rw [Finset.sum_range_add (f := fun i ↦ ∑ j ∈ Finset.range (2 + t),
      if i + j = 1 then
        (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ * Q ((L ^ j) x) ((L ^ i) y)
      else 0) 2 t]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · norm_num
        apply Finset.sum_eq_zero
        intro i hi
        apply Finset.sum_eq_zero
        intro j hj
        rw [if_neg (by omega)]
      · intro b hb hb0
        rw [if_neg (by omega)]
      · simp
    · intro b hb hb1
      rw [if_neg (by omega)]
    · simp only [Finset.mem_range]
      omega
    ] at hcoeff
  exact hcoeff

set_option maxHeartbeats 400000 in
theorem e1_la2_logUnipotent_pow {A : Module.End K V} (hA : IsNilpotent (A - 1)) (n : ℕ) :
    e1_logUnipotent (A ^ n) = n • e1_logUnipotent A := by
  let L := e1_logUnipotent A
  have hL : IsNilpotent L := by
    let p : Module.End K V :=
      ∑ j ∈ Finset.range (Module.finrank K V),
        ((-1 : K) ^ j / (j + 1)) • (A - 1) ^ j
    have hp : Commute p (A - 1) := by
      exact (Commute.sum_right _ _ (A - 1) (fun j _ ↦
        (Commute.refl (A - 1)).pow_right j |>.smul_right _)).symm
    have hLp : L = p * (A - 1) := by
      simp only [L, e1_logUnipotent, p, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_mul_assoc, pow_succ]
    rw [hLp]
    exact hp.isNilpotent_mul_left hA
  have hexpL : IsNilpotent.exp L = A := by
    rw [← e1_la1_expNil_eq_exp hL]
    have hx := e1_la2_expNil_logUnipotent_add_one (x := A - 1) hA
    have hadd : (1 : Module.End K V) + (A - 1) = A := by abel
    rw [hadd] at hx
    exact hx
  have hAn : IsNilpotent (A ^ n - 1) := by
    rw [← hexpL, ← e1_la2_exp_nsmul n hL]
    exact IsNilpotent.isNilpotent_exp_sub_one (by
      simpa only [nsmul_eq_mul, Nat.cast_id] using hL.smul (n : ℕ))
  have hlog : IsNilpotent (e1_logUnipotent (A ^ n)) := by
    let p : Module.End K V :=
      ∑ j ∈ Finset.range (Module.finrank K V),
        ((-1 : K) ^ j / (j + 1)) • (A ^ n - 1) ^ j
    have hp : Commute p (A ^ n - 1) := by
      exact (Commute.sum_right _ _ (A ^ n - 1) (fun j _ ↦
        (Commute.refl (A ^ n - 1)).pow_right j |>.smul_right _)).symm
    have heq : e1_logUnipotent (A ^ n) = p * (A ^ n - 1) := by
      simp only [e1_logUnipotent, p, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_mul_assoc, pow_succ]
    rw [heq]
    exact hp.isNilpotent_mul_left hAn
  have hcommBase : Commute (A ^ n - 1) (A - 1) := by
    exact (((Commute.refl A).pow_left n).sub_right (Commute.one_right _)).sub_left
      (Commute.one_left _)
  have hcomm : Commute (e1_logUnipotent (A ^ n)) (n • e1_logUnipotent A) := by
    simp only [e1_logUnipotent]
    apply Commute.sum_left
    intro i hi
    apply e1_la2_commute_nsmul
    apply Commute.sum_right
    intro j hj
    exact ((hcommBase.pow_pow (i + 1) (j + 1)).smul_left _).smul_right _
  apply e1_la2_exp_injective_of_commute hcomm hlog (by
    simpa only [nsmul_eq_mul, Nat.cast_id] using hL.smul (n : ℕ))
  rw [e1_la2_exp_nsmul n hL, hexpL]
  rw [← e1_la1_expNil_eq_exp hlog]
  have hx := e1_la2_expNil_logUnipotent_add_one (x := A ^ n - 1) hAn
  have hadd : (1 : Module.End K V) + (A ^ n - 1) = A ^ n := by abel
  rw [hadd] at hx
  exact hx

end HodgeLean.Foundations.Program
