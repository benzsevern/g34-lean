module

public import HodgeLean.Foundations.Program.RelativeFramePlumbingDefs
public import HodgeLean.Foundations.Program.RelativeFrameCovering

@[expose] public section

/-! # Proof obligations for the plumbing statements of stages A′ and B -/

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace HodgeLean.Foundations.Program

theorem rf3_radius_separation_aux (b : Fin 10 → ℂ) (hb : b ∈ b6_chart) :
    (∀ i j : Fin 10, i ≠ j → 8 * b6t_radius b < dist (b i) (b j)) ∧
      ∀ i : Fin 10, 4 * b6t_radius b < ‖b i‖ ∧ 4 * b6t_radius b < ‖b i - 1‖ := by
  classical
  let a : Fin 10 → ℝ := fun i ↦ ‖b i‖⁻¹ + ‖b i - 1‖⁻¹ +
    ∑ j : Fin 10, if i = j then 0 else (dist (b i) (b j))⁻¹
  have ha (i) : 0 ≤ a i := by dsimp [a]; positivity
  have hs : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ ha i
  have hbound (x m : ℝ) (hx : 0 < x) (hm : 0 < m)
      (h : m * x⁻¹ ≤ ∑ i, a i) : 4 * m * b6t_radius b < x := by
    have hd : 0 < 4 * (1 + ∑ i, a i) := by positivity
    have hh : 4 * m < x * (4 * (1 + ∑ i, a i)) := by
      have hh := (mul_le_mul_of_nonneg_left h hx.le)
      rw [mul_left_comm, mul_inv_cancel₀ hx.ne', mul_one] at hh
      nlinarith
    change 4 * m * (4 * (1 + ∑ i, a i))⁻¹ < x
    exact (mul_inv_lt_iff₀ hd).2 hh
  have hc := (b6_chart_coordinates b).mp hb
  have hpair (i j : Fin 10) (hij : i ≠ j) : (dist (b i) (b j))⁻¹ ≤ a i := by
    have hh : (dist (b i) (b j))⁻¹ ≤
        ∑ l : Fin 10, if i = l then 0 else (dist (b i) (b l))⁻¹ := by
      simpa [hij] using (Finset.single_le_sum (s := Finset.univ)
        (f := fun l : Fin 10 ↦ if i = l then (0 : ℝ) else (dist (b i) (b l))⁻¹)
        (fun l _ ↦ by split <;> positivity) (Finset.mem_univ j))
    dsimp [a]
    have h₁ : 0 ≤ ‖b i‖⁻¹ := by positivity
    have h₂ : 0 ≤ ‖b i - 1‖⁻¹ := by positivity
    linarith
  constructor
  · intro i j hij
    have hh : a i + a j ≤ ∑ l, a l := by
      have hh := Finset.sum_le_sum_of_subset_of_nonneg
        (show ({i, j} : Finset (Fin 10)) ⊆ Finset.univ by simp)
        (fun l _ _ ↦ ha l)
      simpa [Finset.sum_pair hij] using hh
    have hi := hpair i j hij
    have hj := hpair j i hij.symm
    rw [dist_comm (b j)] at hj
    have := hbound (dist (b i) (b j)) 2 (dist_pos.mpr (hc.1.ne hij)) (by norm_num)
      (by linarith)
    norm_num at this ⊢
    exact this
  · intro i
    have hi : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)
    have hp : 0 ≤ ∑ j : Fin 10, if i = j then (0 : ℝ) else (dist (b i) (b j))⁻¹ := by
      exact Finset.sum_nonneg fun j _ ↦ by split <;> positivity
    have h₁ : 0 ≤ ‖b i‖⁻¹ := by positivity
    have h₂ : 0 ≤ ‖b i - 1‖⁻¹ := by positivity
    dsimp [a] at hi
    constructor
    · simpa using hbound ‖b i‖ 1 (norm_pos_iff.mpr (hc.2 i).1) (by norm_num) (by linarith)
    · simpa using hbound ‖b i - 1‖ 1
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hc.2 i).2)) (by norm_num) (by linarith)

theorem rf3_tent_preimage_aux (b : Fin 10 → ℂ) (hb : b ∈ b6_chart) (t : Fin 10 → ℂ)
    (ht : t ∈ b6t_polydisc b) :
    (∀ z : ℂ, (∀ i, b6t_radius b ≤ dist z (b i)) → b6t_plane b t z = z) ∧
      (∀ i : Fin 10, b6t_plane b t (b i) = t i ∧
        MapsTo (b6t_plane b t) (Metric.ball (b i) (b6t_radius b))
          (Metric.ball (b i) (b6t_radius b)) ∧
        ∀ ρ : ℝ, b6t_radius b < ρ → ρ ≤ 3 * b6t_radius b →
          b6t_plane b t ⁻¹' Metric.ball (b i) ρ = Metric.ball (b i) ρ) := by
  classical
  have hr := (b6t_discs b hb).1
  have hsep := (rf3_radius_separation_aux b hb).1
  have hfix (z : ℂ) (hz : ∀ i, b6t_radius b ≤ dist z (b i)) : b6t_plane b t z = z := by
    unfold b6t_plane
    have hh (i) : max 0 (1 - dist z (b i) / b6t_radius b) = 0 := by
      exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).2 (by simpa using hz i)))
    simp only [hh, zero_smul, Finset.sum_const_zero, add_zero]
  have hlocal (i : Fin 10) (z : ℂ) (hz : dist z (b i) < b6t_radius b) :
      b6t_plane b t z = z + (1 - dist z (b i) / b6t_radius b) • (t i - b i) := by
    rw [b6t_plane, Finset.sum_eq_single i]
    · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hr).2 hz.le))]
    · intro j _ hji
      have hd := dist_triangle (b i) z (b j)
      rw [dist_comm (b i) z] at hd
      have hj := hsep i j (Ne.symm hji)
      have hjz : b6t_radius b ≤ dist z (b j) := by linarith
      rw [max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).2 (by simpa using hjz))), zero_smul]
    · simp
  have hmaps (i : Fin 10) : MapsTo (b6t_plane b t)
      (Metric.ball (b i) (b6t_radius b)) (Metric.ball (b i) (b6t_radius b)) := by
    intro z hz
    have hs : 0 < 1 - dist z (b i) / b6t_radius b :=
      sub_pos.mpr ((div_lt_one hr).2 hz)
    have ht' : ‖t i - b i‖ < b6t_radius b := by simpa [Metric.mem_ball, dist_eq_norm] using ht i
    rw [Metric.mem_ball, hlocal i z hz, dist_eq_norm]
    calc
      ‖z + (1 - dist z (b i) / b6t_radius b) • (t i - b i) - b i‖ =
          ‖(z - b i) + (1 - dist z (b i) / b6t_radius b) • (t i - b i)‖ := by congr 1; abel
      _ ≤ ‖z - b i‖ + ‖(1 - dist z (b i) / b6t_radius b) • (t i - b i)‖ := norm_add_le _ _
      _ = dist z (b i) + (1 - dist z (b i) / b6t_radius b) * ‖t i - b i‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]
      _ < dist z (b i) + (1 - dist z (b i) / b6t_radius b) * b6t_radius b := by nlinarith
      _ = b6t_radius b := by field_simp; ring
  refine ⟨hfix, fun i ↦ ⟨?_, hmaps i, ?_⟩⟩
  · rw [hlocal i (b i) (by simpa using hr)]
    simp
  · intro ρ hρ hρmax
    ext z
    change dist (b6t_plane b t z) (b i) < ρ ↔ dist z (b i) < ρ
    by_cases hz : ∃ j, z ∈ Metric.ball (b j) (b6t_radius b)
    · obtain ⟨j, hj⟩ := hz
      have hm := hmaps j hj
      by_cases hji : j = i
      · subst j
        exact ⟨fun _ ↦ lt_trans hj hρ, fun _ ↦ lt_trans hm hρ⟩
      · have hh := hsep i j (Ne.symm hji)
        have hd := dist_triangle (b i) z (b j)
        have hd' := dist_triangle (b i) (b6t_plane b t z) (b j)
        rw [dist_comm (b i) z] at hd
        rw [dist_comm (b i) (b6t_plane b t z)] at hd'
        have hzout : ¬ dist z (b i) < ρ := by change dist z (b j) < _ at hj; linarith
        have hmout : ¬ dist (b6t_plane b t z) (b i) < ρ := by
          change dist (b6t_plane b t z) (b j) < _ at hm
          linarith
        exact iff_of_false hmout hzout
    · have hh : ∀ j, b6t_radius b ≤ dist z (b j) := by
        simpa only [not_exists, Metric.mem_ball, not_lt] using hz
      rw [hfix z hh]

set_option backward.isDefEq.respectTransparency false in
theorem rf3_sector_pullback_aux (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (c ε : ℂ)
    (hε : ‖ε‖ < r) (u : ℂ) (hu : u ∈ b63r_annulus n r) (g : Fin n → ℂ → ℂ) :
    rf3_rootMap n ε u ^ n = u ^ n - ε ∧
      HasDerivAt (rf3_rootMap n ε) ((1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1)) u ∧
      rf3_sectorCoeff n g (c + ε) (rf3_rootMap n ε u) *
          (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1) =
        rf3_sectorPull n g c ε u := by
  have hn0 : n ≠ 0 := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hun : 0 < ‖u‖ ^ n := hr.trans hu.1
  have hu0 : u ≠ 0 := by
    intro h
    simpa [h, hn0] using hun
  have hsmall : ‖-ε * u ^ (-(n : ℤ))‖ < 1 := by
    rw [norm_mul, norm_neg, norm_zpow, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, div_lt_one hun]
    exact hε.trans hu.1
  have hslit : 1 - ε * u ^ (-(n : ℤ)) ∈ Complex.slitPlane := by
    convert Complex.mem_slitPlane_of_norm_lt_one hsmall using 1 <;> ring
  have hA := Complex.slitPlane_ne_zero hslit
  have hp : rf3_rootMap n ε u ^ n = u ^ n - ε := by
    rw [rf3_rootMap, mul_pow, Complex.cpow_nat_inv_pow _ hn0,
      zpow_neg, zpow_natCast]
    field_simp
  have hpow : (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹) =
      (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1) *
        (1 - ε * u ^ (-(n : ℤ))) := by
    calc
      _ = (1 - ε * u ^ (-(n : ℤ))) ^ (((n : ℂ)⁻¹ - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hA, Complex.cpow_one]
  have hz : u * u ^ (-(n : ℤ) - 1) = u ^ (-(n : ℤ)) := by
    calc
      _ = u ^ (1 : ℤ) * u ^ (-(n : ℤ) - 1) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hu0]; congr 1; ring
  have hd := (hasDerivAt_id u).mul
    ((((hasDerivAt_zpow (-(n : ℤ)) u (Or.inl hu0)).const_mul ε).const_sub 1).cpow_const
      (c := (n : ℂ)⁻¹) hslit)
  have hder : HasDerivAt (rf3_rootMap n ε)
      ((1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1)) u := by
    convert! hd using 1
    symm
    simp only [id_eq, one_mul, Int.cast_neg, Int.cast_natCast]
    rw [hpow]
    have hninv : (n : ℂ)⁻¹ * n = 1 := inv_mul_cancel₀ hnC
    calc
      _ = (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1) *
          (1 - ε * u ^ (-(n : ℤ)) + ε * ((n : ℂ)⁻¹ * n) *
            (u * u ^ (-(n : ℤ) - 1))) := by ring
      _ = _ := by rw [hninv, hz]; ring
  refine ⟨hp, hder, ?_⟩
  simp only [rf3_sectorCoeff, rf3_sectorPull, hp,
    show c + ε + (u ^ n - ε) = c + u ^ n by ring]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [rf3_rootMap, mul_pow]
  have hexp : (j : ℂ) * (n : ℂ)⁻¹ + ((n : ℂ)⁻¹ - 1) = rf3_sectorExp n j := by
    simp only [rf3_sectorExp, div_eq_mul_inv]
    ring
  rw [← Complex.cpow_nat_mul]
  rw [show u ^ (j : ℕ) * (1 - ε * u ^ (-(n : ℤ))) ^ ((j : ℕ) * (n : ℂ)⁻¹) *
      g j (c + u ^ n) * (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1) =
      u ^ (j : ℕ) * ((1 - ε * u ^ (-(n : ℤ))) ^ ((j : ℕ) * (n : ℂ)⁻¹) *
        (1 - ε * u ^ (-(n : ℤ))) ^ ((n : ℂ)⁻¹ - 1)) * g j (c + u ^ n) by ring]
  rw [← Complex.cpow_add _ _ hA, hexp]

set_option backward.isDefEq.respectTransparency false in
/-- Source: restriction of the holomorphic integer power to a bounded range. -/
def rf3_boundedPower (U : Set ℂ) (m : ℤ) (h0 : (0 : ℂ) ∉ U ∨ 0 ≤ m)
    (B : ℝ) (hB : ∀ z ∈ U, ‖z ^ m‖ ≤ B) : b63r_bddHol U :=
  let hd := differentiableOn_zpow m U h0
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ (z : ℂ) ^ m, by convert! hd.continuousOn.domRestrict using 1⟩ (2 * B)
      (fun x y ↦ (show dist ((x : ℂ) ^ m) ((y : ℂ) ^ m) ≤ ‖(x : ℂ) ^ m‖ + ‖(y : ℂ) ^ m‖ by
        rw [dist_eq_norm]; exact norm_sub_le _ _).trans (by
          have hx := hB x x.2
          have hy := hB y y.2
          change ‖(x : ℂ) ^ m‖ + ‖(y : ℂ) ^ m‖ ≤ 2 * B
          linarith)), ⟨_, hd, fun _ ↦ rfl⟩⟩

theorem rf3_boundedPower_norm (U : Set ℂ) (m : ℤ) (h0 : (0 : ℂ) ∉ U ∨ 0 ≤ m)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ z ∈ U, ‖z ^ m‖ ≤ B) :
    ‖rf3_boundedPower U m h0 B hB‖ ≤ B := by
  apply (BoundedContinuousFunction.norm_le hB0).mpr
  intro z
  dsimp [rf3_boundedPower]
  exact hB z z.2

theorem rf3_annulus_open (n : ℕ) (r : ℝ) : IsOpen (b63r_annulus n r) :=
  (isOpen_lt continuous_const (continuous_norm.pow n)).inter
    (isOpen_lt (continuous_norm.pow n) continuous_const)

theorem rf3_annulus_zero (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    (0 : ℂ) ∉ b63r_annulus n r := by
  simp only [b63r_annulus, mem_ofPred_eq, norm_zero, zero_pow (by omega : n ≠ 0)]
  exact fun h ↦ (not_lt_of_ge hr.le) h.1

theorem rf3_binomial_norm_summable (s : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    Summable (fun k : ℕ ↦ ‖Ring.choose s k‖ * a ^ k) := by
  let p := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := s))
  have hmem : (a : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ s).radius := by
    apply lt_of_lt_of_le ?_ p.r_le
    rw [edist_zero_right, ← ofReal_norm]
    simpa [abs_of_nonneg ha] using ENNReal.ofReal_lt_one.mpr ha1
  have hs := (binomialSeries ℂ s).summable_norm_apply hmem
  convert hs using 1
  ext k
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

set_option backward.isDefEq.respectTransparency false in
theorem rf3_binomial_operator (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (s : ℂ) :
    ∃ M : ℂ → (b63r_bddHol (b63r_annulus n r) →L[ℂ] b63r_bddHol (b63r_annulus n r)),
      AnalyticOnNhd ℂ M (Metric.ball 0 r) ∧
        ∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ (g : b63r_bddHol (b63r_annulus n r))
          (u : b63r_annulus n r),
          ((M ε g : b63r_bddHol (b63r_annulus n r)) : b63r_annulus n r →ᵇ ℂ) u =
            (1 - ε * (u : ℂ) ^ (-(n : ℤ))) ^ s * (g : b63r_annulus n r →ᵇ ℂ) u := by
  let A := b63r_annulus n r
  have hA := rf3_annulus_open n r
  letI : CompleteSpace (b63r_bddHol A) := b63r_bddHol_completeSpace hA
  have hb (k : ℕ) (z : ℂ) (hz : z ∈ A) :
      ‖z ^ (-((n * k : ℕ) : ℤ))‖ ≤ r ^ (-(k : ℤ)) :=
    (b63r_binomial_multiplier n hn r hr).2 k |>.1 ⟨z, hz, rfl⟩
  let f (k : ℕ) := rf3_boundedPower A (-((n * k : ℕ) : ℤ))
    (Or.inl (rf3_annulus_zero n hn r hr)) (r ^ (-(k : ℤ))) (hb k)
  let c (k : ℕ) : b63r_bddHol A := ((-1 : ℂ) ^ k * Ring.choose s k) • f k
  have hc (k : ℕ) : ‖c k‖ ≤ ‖Ring.choose s k‖ * r ^ (-(k : ℤ)) := by
    simp only [c, norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left (rf3_boundedPower_norm _ _ _ _ (by positivity) _) (norm_nonneg _)
  have hsum (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) :
      Summable (fun k ↦ ρ ^ k * ‖c k‖) := by
    have hh := rf3_binomial_norm_summable s (ρ / r) (by positivity) ((div_lt_one hr).2 hρr)
    apply Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hh
    calc
      _ ≤ ρ ^ k * (‖Ring.choose s k‖ * r ^ (-(k : ℤ))) :=
        mul_le_mul_of_nonneg_left (hc k) (by positivity)
      _ = ‖Ring.choose s k‖ * (ρ / r) ^ k := by
        rw [div_pow, zpow_neg, zpow_natCast]
        ring
  let M (ε : ℂ) := ∑' k, ε ^ k • b63r_bddHol_mul (c k)
  have hlocal (ε : ℂ) (hε : ε ∈ Metric.ball (0 : ℂ) r) :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ε ∈ Metric.ball (0 : ℂ) ρ := by
    obtain ⟨ρ, hερ, hρr⟩ := exists_between (show ‖ε‖ < r from by simpa using hε)
    exact ⟨ρ, (norm_nonneg ε).trans_lt hερ, hρr, by simpa using hερ⟩
  refine ⟨M, ?_, ?_⟩
  · intro ε hε
    obtain ⟨ρ, hρ, hρr, hερ⟩ := hlocal ε hε
    exact (b63r_mulSeries_analytic hA c ρ hρ (hsum ρ hρ hρr)).2 ε hερ
  · intro ε hε g u
    have huA : (u : ℂ) ∈ A := u.2
    obtain ⟨ρ, hρ, hρr, hερ⟩ := hlocal ε hε
    have hS := ((b63r_mulSeries_analytic hA c ρ hρ (hsum ρ hρ hρr)).1 ε hερ).hasSum
    have hG := ((ContinuousLinearMap.apply ℂ (b63r_bddHol A)) g).hasSum hS
    have hU := (b63r_eval_G A u).hasSum hG
    have hbin := ((b63r_binomial_multiplier n hn r hr).1 s ε
      (by simpa using hε) u u.2).mul_right ((g : A →ᵇ ℂ) u)
    have hterm (k : ℕ) :
        b63r_eval_G A u (((ε ^ k) • b63r_bddHol_mul (c k)) g) =
          Ring.choose s k * (-ε) ^ k * (u : ℂ) ^ (-((n * k : ℕ) : ℤ)) * (g : A →ᵇ ℂ) u := by
      simp only [b63r_eval_G_apply, b63r_eval_ext, dite_eq_left huA]
      dsimp [b63r_bddHol_mul, c, f, rf3_boundedPower]
      change ε ^ k * (((-1 : ℂ) ^ k * Ring.choose s k) *
        (u : ℂ) ^ (-((n * k : ℕ) : ℤ)) * (g : A →ᵇ ℂ) u) = _
      rw [neg_eq_neg_one_mul, mul_pow]
      push_cast
      ring
    have heq := (hU.congr_fun (fun k ↦ (hterm k).symm)).unique hbin
    simp only [b63r_eval_G_apply, b63r_eval_ext, dite_eq_left huA] at heq
    convert! heq using 1

set_option backward.isDefEq.respectTransparency false in
theorem rf3_sectorPull_analytic_aux (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) (c : ℂ) :
    ∃ S : ℂ → ((Fin n → b63r_bddHol (Metric.ball c (2 * r))) →L[ℂ]
        b63r_bddHol (b63r_annulus n r)),
      AnalyticOnNhd ℂ S (Metric.ball 0 r) ∧
        ∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ (g : Fin n → b63r_bddHol (Metric.ball c (2 * r)))
          (u : b63r_annulus n r),
          ((S ε g : b63r_bddHol (b63r_annulus n r)) : b63r_annulus n r →ᵇ ℂ) u =
            rf3_sectorPull n (fun j ↦ rf3_extendBdd (g j)) c ε u := by
  classical
  let A := b63r_annulus n r
  let D := Metric.ball c (2 * r)
  have hnorm (z : ℂ) (hz : z ∈ A) : ‖z‖ ≤ max 1 (2 * r) := by
    by_cases h : ‖z‖ ≤ 1
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ (le_of_not_ge h) (by omega : n ≠ 0)).trans hz.2.le).trans
        (le_max_right _ _)
  let p (j : Fin n) : b63r_bddHol A := rf3_boundedPower A (j : ℤ)
    (Or.inr (by positivity)) ((max 1 (2 * r)) ^ (j : ℕ)) (by
      intro z hz
      simpa only [zpow_natCast, norm_pow] using
        pow_le_pow_left₀ (norm_nonneg z) (hnorm z hz) (j : ℕ))
  have hmaps : MapsTo (fun z : ℂ ↦ c + z ^ n) A D := by
    intro z hz
    simpa [D, Metric.mem_ball, dist_eq_norm, norm_pow] using hz.2
  let Cmap := b63r_bddHol_comp (fun z : ℂ ↦ c + z ^ n)
    ((differentiableOn_const c).add (differentiableOn_id.pow n)) hmaps
  let T (j : Fin n) : (Fin n → b63r_bddHol D) →L[ℂ] b63r_bddHol A :=
    (b63r_bddHol_mul (p j)).comp (Cmap.comp (ContinuousLinearMap.proj j))
  choose M hM hMv using fun j : Fin n ↦ rf3_binomial_operator n hn r hr (rf3_sectorExp n j)
  let S (ε : ℂ) : (Fin n → b63r_bddHol D) →L[ℂ] b63r_bddHol A :=
    (n : ℂ) • ∑ j : Fin n, (M j ε).comp (T j)
  refine ⟨S, ?_, ?_⟩
  · have hcomp (j : Fin n) : AnalyticOnNhd ℂ (fun ε ↦ (M j ε).comp (T j))
        (Metric.ball 0 r) := b63r_schur_analyticOnNhd_comp (hM j) analyticOnNhd_const
    intro ε hε
    convert! (Finset.analyticAt_sum Finset.univ (fun j _ ↦ hcomp j ε hε)).const_smul
      (c := (n : ℂ)) using 1
    funext z
    simp only [S, Pi.smul_apply, Finset.sum_apply]
  · intro ε hε g u
    simp only [S, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_smul, Submodule.coe_sum,
      BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_sum,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, rf3_sectorPull]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hMv j ε hε]
    have hval : ((T j g : b63r_bddHol A) : A →ᵇ ℂ) u =
        (u : ℂ) ^ (j : ℕ) * rf3_extendBdd (g j) (c + (u : ℂ) ^ n) := by
      dsimp [T, Cmap, b63r_bddHol_mul, b63r_bddHol_comp,
        b63r_restrictMap, p, rf3_boundedPower]
      change (u : ℂ) ^ (j : ℤ) * (g j : D →ᵇ ℂ) ⟨c + (u : ℂ) ^ n, hmaps u.2⟩ = _
      rw [rf3_extendBdd, dite_eq_left (hmaps u.2), zpow_natCast]
    rw [hval]
    ring

set_option backward.isDefEq.respectTransparency false in
theorem rf3_holForm_coeff_bdd_aux {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : b3_HolForm ℂ C) (e : OpenPartialHomeomorph C ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω C) (V : Set ℂ)
    (hVc : IsCompact (closure V)) (hVe : closure V ⊆ e.target) :
    ∃ g ∈ b63r_bddHol V, ∀ z : V,
      (g : V →ᵇ ℂ) z = rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e z := by
  let σ : ℂ → TangentBundle 𝓘(ℂ, ℂ) ℂ := fun z ↦ ⟨z, (1 : ℂ)⟩
  have hσ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ)).tangent ω σ :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have he' := contMDiffOn_symm_of_mem_maximalAtlas he
  have ht := he'.contMDiffOn_tangentMapWithin (m := ω) (by simp)
    e.open_target.uniqueMDiffOn
  have hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e) e.target := by
    have hh := θ.2.1.comp_contMDiffOn (ht.comp hσ.contMDiffOn (fun z hz ↦ hz))
    apply hh.congr
    intro z hz
    change (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) ⟨e.symm z, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z (1 : ℂ)⟩ =
      (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) ⟨e.symm z, mfderivWithin 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm e.target z (1 : ℂ)⟩
    rw [mfderivWithin_eq_mfderiv (e.open_target.uniqueMDiffOn z hz)
      ((contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp))]
  have hd := hc.contDiffOn.differentiableOn (by simp)
  have hv : V ⊆ e.target := subset_trans subset_closure hVe
  obtain ⟨M, hM⟩ := hVc.exists_bound_of_continuousOn (hc.continuousOn.mono hVe)
  let g : V →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e z,
      (hc.continuousOn.mono hv).domRestrict⟩ (2 * M) (by
        intro x y
        exact (show dist (rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e x)
            (rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e y) ≤
            ‖rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e x‖ +
              ‖rf3_chartCoeff (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ) e y‖ by
          rw [dist_eq_norm]
          exact norm_sub_le _ _).trans (by
          have hx := hM x (subset_closure x.2)
          have hy := hM y (subset_closure y.2)
          linarith))
  exact ⟨g, ⟨_, hd.mono hv, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

theorem rf3_punctured_cover_degree_one {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω Y] (c : ℂ) (ρ : ℝ) (q : Y → ℂ)
    (hq : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q)
    (hrange : ∀ y, q y ∈ Metric.ball c ρ \ {c})
    (hdeg : ∀ z ∈ Metric.ball c ρ \ {c}, Nat.card (q ⁻¹' {z}) = 1) :
    ∃ v : Y → ℂ, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) v ∧ Function.Injective v ∧
      range v = {w : ℂ | w ≠ 0 ∧ ‖w‖ < ρ} ∧ ∀ y, q y = c + v y := by
  have hinj : Function.Injective q := by
    intro x y hxy
    have hh := (Nat.card_eq_one_iff_unique.mp (hdeg (q x) (hrange x))).1
    letI : Subsingleton (q ⁻¹' {q x}) := hh
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨x, rfl⟩ : q ⁻¹' {q x}) (⟨y, hxy.symm⟩ : q ⁻¹' {q x}))
  refine ⟨fun y ↦ q y - c, hq.sub mdifferentiable_const, ?_, ?_, ?_⟩
  · intro x y hxy
    exact hinj (sub_left_inj.mp hxy)
  · ext w
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨sub_ne_zero.mpr (by simpa using (hrange y).2), ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm] using (hrange y).1
    · rintro ⟨hw, hnorm⟩
      have hz : c + w ∈ Metric.ball c ρ \ {c} := by
        constructor
        · simpa [Metric.mem_ball, dist_eq_norm] using hnorm
        · simpa using hw
      obtain ⟨y, hy⟩ := (Nat.card_eq_one_iff_unique.mp (hdeg (c + w) hz)).2
      refine ⟨y, ?_⟩
      change q y = c + w at hy
      change q y - c = w
      rw [hy]
      ring
  · intro y
    ring

theorem rf3_punctured_cover_classify_aux {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω Y] [ConnectedSpace Y] (c : ℂ) (ρ : ℝ) (k : ℕ) (hk : 0 < k)
    (q : Y → ℂ) (hq : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q)
    (hrange : ∀ y, q y ∈ Metric.ball c ρ \ {c})
    (hcov : IsCoveringMapOn q (Metric.ball c ρ \ {c}))
    (hdeg : ∀ z ∈ Metric.ball c ρ \ {c}, Nat.card (q ⁻¹' {z}) = k) :
    ∃ v : Y → ℂ, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) v ∧ Function.Injective v ∧
      range v = {w : ℂ | w ≠ 0 ∧ ‖w‖ ^ k < ρ} ∧ ∀ y, q y = c + v y ^ k := by
  classical
  letI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  letI : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg (hrange (Classical.arbitrary Y)).1
  obtain ⟨v, hv, hinj, hr, heq⟩ := rf3_punctured_cover_topological
    c ρ hρ k hk q hrange hcov hdeg
  have h0 (y : Y) : v y ≠ 0 := by
    intro hh
    have hh' := heq y
    rw [hh, zero_pow hk.ne', add_zero] at hh'
    exact (hrange y).2 hh'
  have hp : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y ↦ v y ^ k) := by
    have hh : (fun y ↦ v y ^ k) = (fun y ↦ q y - c) := by
      funext y
      rw [heq y]
      ring
    rw [hh]
    exact hq.sub mdifferentiable_const
  exact ⟨v, rf3_mdifferentiable_root k hk v hv h0 hp, hinj, hr, heq⟩

theorem rf3_continuousAt_zero_of_pow {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (n : ℕ) (hn : 1 ≤ n) (x : X) (hf : f x = 0)
    (hp : ContinuousAt (fun y ↦ f y ^ n) x) : ContinuousAt f x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := Metric.tendsto_nhds.mp hp (ε ^ n) (pow_pos hε n)
  filter_upwards [hh] with y hy
  rw [hf, zero_pow (by omega : n ≠ 0), dist_zero_right, norm_pow] at hy
  rw [hf, dist_zero_right]
  by_contra! h
  have hh := pow_le_pow_left₀ hε.le h n
  exact (not_lt_of_ge hh) hy

theorem rf3_rootMap_pow (n : ℕ) (hn : 1 ≤ n) (ε u : ℂ) (hu : u ≠ 0) :
    rf3_rootMap n ε u ^ n = u ^ n - ε := by
  rw [rf3_rootMap, mul_pow, Complex.cpow_nat_inv_pow _ (by omega : n ≠ 0),
    zpow_neg, zpow_natCast]
  field_simp

set_option backward.isDefEq.respectTransparency false in
theorem rf3_rootMap_continuous {X : Type*} [TopologicalSpace X]
    (n : ℕ) (hn : 1 ≤ n) (ε u : X → ℂ) (hε : Continuous ε) (hu : Continuous u)
    (hu0 : ∀ x, u x ≠ 0) (hsmall : ∀ x, ‖ε x‖ < ‖u x‖ ^ n) :
    Continuous (fun x ↦ rf3_rootMap n (ε x) (u x)) := by
  have hz := hu.zpow₀ (-(n : ℤ)) (fun x ↦ Or.inl (hu0 x))
  apply hu.mul
  apply (continuous_const.sub (hε.mul hz)).cpow continuous_const
  intro x
  have hp : 0 < ‖u x‖ ^ n := pow_pos (norm_pos_iff.mpr (hu0 x)) n
  have hh : ‖-ε x * u x ^ (-(n : ℤ))‖ < 1 := by
    rw [norm_mul, norm_neg, norm_zpow, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, div_lt_one hp]
    exact hsmall x
  change 1 - ε x * u x ^ (-(n : ℤ)) ∈ Complex.slitPlane
  convert Complex.mem_slitPlane_of_norm_lt_one hh using 1 <;> ring

set_option backward.isDefEq.respectTransparency false in
theorem rf3_moving_root_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (hP : Convex ℝ P) (n : ℕ) (hn : 1 ≤ n) (ρ' ρ : ℝ) (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) (F : E × ℂ → ℂ) (hF : ContinuousOn F (P ×ˢ Metric.ball 0 ρ))
    (hF0 : ∀ t ∈ P, ∀ u ∈ Metric.ball (0 : ℂ) ρ, F (t, u) = 0 ↔ u = 0) (e : E → ℂ)
    (he : ∀ t ∈ P, ‖e t‖ < ρ' ^ n)
    (hcollar : ∀ t ∈ P, ∀ u : ℂ, ρ' < ‖u‖ → ‖u‖ < ρ → F (t, u) = u ^ n - e t) :
    ∃ w : E × ℂ → ℂ, ContinuousOn w (P ×ˢ Metric.ball 0 ρ) ∧
      ∀ t ∈ P, ∀ u ∈ Metric.ball (0 : ℂ) ρ, w (t, u) ^ n = F (t, u) ∧
        (ρ' < ‖u‖ → w (t, u) = rf3_rootMap n (e t) u) := by
  classical
  let X := P ×ˢ Metric.ball (0 : ℂ) ρ
  let U := {x : X | x.val.2 ≠ 0}
  let R := (ρ' + ρ) / 2
  have hR : ρ' < R ∧ R < ρ := by dsimp [R]; constructor <;> linarith
  have hR0 : 0 < R := hρ'.trans hR.1
  let t : U → E := fun x ↦ x.val.val.1
  let z : U → ℂ := fun x ↦ x.val.val.2
  have ht : Continuous t := by dsimp [t]; fun_prop
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hz0 (x : U) : z x ≠ 0 := x.2
  have hzn (x : U) : ‖z x‖ < ρ := by simpa [z, Metric.mem_ball] using x.val.2.2
  let v : unitInterval × U → ℂ := fun y ↦
    ((1 - (y.1 : ℝ)) * R / ‖z y.2‖ + (y.1 : ℝ)) • z y.2
  have hv : Continuous v := by
    change Continuous (fun y : unitInterval × U ↦
      (((1 - (y.1 : ℝ)) * R / ‖z y.2‖ + (y.1 : ℝ) : ℝ) : ℂ) * z y.2)
    apply Continuous.mul
    · apply Complex.continuous_ofReal.comp
      exact (((continuous_const.sub continuous_fst.subtype_val).mul continuous_const).div
        (hz.comp continuous_snd).norm (fun y ↦ norm_ne_zero_iff.mpr (hz0 y.2))).add
        continuous_fst.subtype_val
    · exact hz.comp continuous_snd
  have hvnorm (s : unitInterval) (x : U) :
      ‖v (s, x)‖ = (1 - (s : ℝ)) * R + (s : ℝ) * ‖z x‖ := by
    change ‖((1 - (s : ℝ)) * R / ‖z x‖ + (s : ℝ)) • z x‖ = _
    have hcoef : 0 ≤ (1 - (s : ℝ)) * R / ‖z x‖ + (s : ℝ) :=
      add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) hR0.le) (norm_nonneg _)) s.2.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
    field_simp [norm_ne_zero_iff.mpr (hz0 x)]
  have hvbounds (s : unitInterval) (x : U) : 0 < ‖v (s, x)‖ ∧ ‖v (s, x)‖ < ρ := by
    rw [hvnorm]
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hx := norm_pos_iff.mpr (hz0 x)
    have hxρ := hzn x
    by_cases hs : (s : ℝ) = 0
    · simp only [hs, sub_zero, one_mul, zero_mul, add_zero]
      exact ⟨hR0, hR.2⟩
    · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hR0.le, mul_pos hsp hx]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hR.2.le),
          mul_pos hsp (sub_pos.mpr hxρ)]
  have hv0 (x : U) : ‖v (0, x)‖ = R := by rw [hvnorm]; norm_num
  have hv1 (x : U) : v (1, x) = z x := by simp [v]
  let G : unitInterval × U → ℂ := fun y ↦ F (t y.2, v y)
  have hG : Continuous G := hF.comp_continuous (ht.comp continuous_snd |>.prodMk hv)
    (fun y ↦ ⟨y.2.val.2.1, by simpa [Metric.mem_ball] using (hvbounds y.1 y.2).2⟩)
  have hG0 (y : unitInterval × U) : G y ≠ 0 := by
    intro hh
    have hh' := (hF0 (t y.2) y.2.val.2.1 (v y)
      (by simpa [Metric.mem_ball] using (hvbounds y.1 y.2).2)).mp hh
    exact (norm_pos_iff.mp (hvbounds y.1 y.2).1) hh'
  let d : unitInterval × U → ℂ := fun y ↦ v y ^ n - G y
  have hd : Continuous d := (hv.pow n).sub hG
  have hdcollar (s : unitInterval) (x : U) (hx : ρ' < ‖v (s, x)‖) : d (s, x) = e (t x) := by
    dsimp [d, G]
    rw [hcollar (t x) x.val.2.1 _ hx (hvbounds s x).2]
    ring
  let a : U → ℂ := fun x ↦ rf3_rootMap n (d (0, x)) (v (0, x))
  have ha : Continuous a := rf3_rootMap_continuous n hn _ _
    (hd.comp (continuous_const.prodMk continuous_id))
    (hv.comp (continuous_const.prodMk continuous_id))
    (fun x ↦ norm_pos_iff.mp (hvbounds 0 x).1) (by
      intro x
      rw [hdcollar 0 x (by rw [hv0]; exact hR.1), hv0]
      exact (he (t x) x.val.2.1).trans
        (pow_lt_pow_left₀ hR.1 hρ'.le (by omega : n ≠ 0)))
  have hapow (x : U) : a x ^ n = G (0, x) := by
    dsimp only [a]
    rw [rf3_rootMap_pow n hn _ _ (norm_pos_iff.mp (hvbounds 0 x).1)]
    dsimp [d]
    ring
  let H : C(unitInterval × U, {x : ℂ // x ≠ 0}) :=
    ⟨fun y ↦ ⟨G y, hG0 y⟩, hG.subtype_mk _⟩
  let a' : C(U, {x : ℂ // x ≠ 0}) := ⟨fun x ↦ ⟨a x, fun h ↦ hG0 (0, x)
    (by rw [← hapow, h, zero_pow (by omega : n ≠ 0)])⟩, ha.subtype_mk _⟩
  let cov := isCoveringMap_npow n (Nat.cast_ne_zero.mpr (by omega : n ≠ 0) : (n : ℂ) ≠ 0)
  have hinit (x : U) : H (0, x) = ⟨(a' x : ℂ) ^ n, pow_ne_zero n (a' x).2⟩ := by
    apply Subtype.ext
    exact (hapow x).symm
  let L := cov.liftHomotopy H a' hinit
  let b : U → ℂ := fun x ↦ L (1, x)
  have hb : Continuous b := continuous_subtype_val.comp
    (L.continuous.comp (continuous_const.prodMk continuous_id))
  have hbpow (x : U) : b x ^ n = F (t x, z x) := by
    have hh := congrArg (fun f ↦ (f (1, x) : ℂ)) (cov.liftHomotopy_lifts H a' hinit)
    simpa only [b, L, H, G, Function.comp_apply, ContinuousMap.coe_mk, hv1] using hh
  have hbcollar (x : U) (hx : ρ' < ‖z x‖) : b x = rf3_rootMap n (e (t x)) (z x) := by
    have hvlarge (s : unitInterval) : ρ' < ‖v (s, x)‖ := by
      rw [hvnorm]
      have hs0 := s.2.1
      have hs1 := s.2.2
      by_cases hs : (s : ℝ) = 0
      · simpa [hs] using hR.1
      · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
        nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hR.1.le),
          mul_pos hsp (sub_pos.mpr hx)]
    let q : unitInterval → ℂ := fun s ↦ rf3_rootMap n (d (s, x)) (v (s, x))
    have hq : Continuous q := rf3_rootMap_continuous n hn _ _
      (hd.comp (continuous_id.prodMk continuous_const))
      (hv.comp (continuous_id.prodMk continuous_const))
      (fun s ↦ norm_pos_iff.mp (hvbounds s x).1) (by
        intro s
        rw [hdcollar s x (hvlarge s)]
        exact (he (t x) x.val.2.1).trans
          (pow_lt_pow_left₀ (hvlarge s) hρ'.le (by omega : n ≠ 0)))
    have hqpow (s : unitInterval) : q s ^ n = G (s, x) := by
      dsimp only [q]
      rw [rf3_rootMap_pow n hn _ _ (norm_pos_iff.mp (hvbounds s x).1)]
      dsimp [d]
      ring
    let q' : unitInterval → {x : ℂ // x ≠ 0} := fun s ↦ ⟨q s, fun hh ↦ hG0 (s, x)
      (by rw [← hqpow, hh, zero_pow (by omega : n ≠ 0)])⟩
    have hq' : Continuous q' := hq.subtype_mk _
    have heq := cov.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const)) hq'
      (by
        funext s
        apply Subtype.ext
        have hh := congrArg (fun f ↦ (f (s, x) : ℂ)) (cov.liftHomotopy_lifts H a' hinit)
        exact hh.trans (hqpow s).symm)
      (0 : unitInterval) (by
        change L (0, x) = q' 0
        rw [show L (0, x) = a' x from cov.liftHomotopy_zero H a' hinit x]
        rfl)
    have hh := congrArg (fun f ↦ (f 1 : ℂ)) heq
    change b x = rf3_rootMap n (d (1, x)) (v (1, x)) at hh
    rw [hdcollar 1 x (hvlarge 1), hv1] at hh
    exact hh
  let B : X → ℂ := fun x ↦ if hx : x.val.2 ≠ 0 then b ⟨x, hx⟩ else 0
  have hBpow (x : X) : B x ^ n = F x.val := by
    by_cases hx : x.val.2 ≠ 0
    · dsimp only [B]
      rw [dite_eq_left hx]
      exact hbpow ⟨x, hx⟩
    · dsimp only [B]
      rw [dite_eq_right hx, zero_pow (by omega : n ≠ 0)]
      exact ((hF0 x.val.1 x.2.1 x.val.2 x.2.2).mpr (not_ne_iff.mp hx)).symm
  have hBoff : ContinuousOn B {x : X | x.val.2 ≠ 0} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert! hb using 1
    funext x
    have hx : x.val.val.2 ≠ 0 := x.2
    simp only [B, Set.domRestrict_apply, dite_eq_left hx]
    exact congrArg b (Subtype.ext rfl)
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x.val.2 ≠ 0
    · exact hBoff.continuousAt
        ((isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds hx)
    · apply rf3_continuousAt_zero_of_pow B n hn x
      · simp only [B, dite_eq_right hx]
      · have hh : (fun x ↦ B x ^ n) = (fun x : X ↦ F x.val) := funext hBpow
        rw [hh]
        exact hF.domRestrict.continuousAt
  let w : E × ℂ → ℂ := fun p ↦ if h : p ∈ X then B ⟨p, h⟩ else 0
  have hw (x : X) : w x.val = B x := by simp only [w, dite_eq_left x.2]
  refine ⟨w, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    convert! hB using 1
    exact funext hw
  · intro t ht u hu
    let x : X := ⟨(t, u), ht, hu⟩
    rw [show (t, u) = x.val from rfl, hw]
    refine ⟨hBpow x, ?_⟩
    intro hu'
    have hu0 : u ≠ 0 := by intro hh; simpa [hh] using hρ'.trans hu'
    dsimp only [B]
    rw [dite_eq_left hu0]
    exact hbcollar ⟨x, hu0⟩ hu'

set_option backward.isDefEq.respectTransparency false in
theorem rf3_root_differentiable_aux (U : Set ℂ) (hU : IsOpen U) (n : ℕ) (hn : 1 ≤ n)
    (w : ℂ → ℂ) (hw : ContinuousOn w U) (hwn : DifferentiableOn ℂ (fun z ↦ w z ^ n) U) :
    DifferentiableOn ℂ w U := by
  have hn0 : n ≠ 0 := by omega
  have hnonzero (z : ℂ) (hz : z ∈ U) (hwz : w z ≠ 0) : DifferentiableAt ℂ w z := by
    have hp : HasStrictDerivAt (fun y : ℂ ↦ y ^ n) ((n : ℂ) * w z ^ (n - 1)) (w z) := by
      convert! (hasStrictDerivAt_id (w z)).pow n using 1 <;> simp
    have hd : (n : ℂ) * w z ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hn0) (pow_ne_zero _ hwz)
    have hc : ContinuousAt w z := hw.continuousAt (hU.mem_nhds hz)
    have heq := hc.eventually (hp.eventually_left_inverse hd)
    exact ((hp.to_localInverse hd).hasDerivAt.differentiableAt.comp z
      (hwn.differentiableAt (hU.mem_nhds hz))).congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)
  intro z hz
  have hc : ContinuousAt w z := hw.continuousAt (hU.mem_nhds hz)
  have ha : AnalyticAt ℂ (fun z ↦ w z ^ n) z :=
    (hwn.analyticOnNhd hU) z hz
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · have heq : w =ᶠ[𝓝 z] fun _ ↦ 0 := hzero.mono fun y hy ↦ eq_zero_of_pow_eq_zero hy
    exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq heq |>.differentiableWithinAt
  · apply DifferentiableAt.differentiableWithinAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc
      |>.differentiableAt
    filter_upwards [hne, self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hz)]
      with y hy _ hyU
    exact hnonzero y hyU (fun h ↦ hy (by simp [h, hn0]))

end HodgeLean.Foundations.Program
