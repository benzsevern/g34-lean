module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.TentMove

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

noncomputable section

open HodgeLean.Foundations.Program
open Manifold
open scoped Manifold ContDiff Topology

open Filter Metric Set Topology

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

namespace HodgeLean.Foundations.Library.Families

private theorem smooth_radial_cutoff (d R : ℝ) (hd : 0 ≤ d) (h : d < R) :
    ∃ (ρ : ℝ → ℝ) (K : NNReal) (ε : ℝ), 0 < ε ∧
      ContDiff ℝ ∞ ρ ∧ LipschitzWith K ρ ∧ (K : ℝ) * d < 1 ∧
      (∀ x ≤ ε, ρ x = 1) ∧ (∀ x, R - ε ≤ x → ρ x = 0) := by
  let m := R / 2
  let r := (R + d) / 4
  let s := (r + m) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [s, r, m]; linarith
  have hsm : s < m := by dsimp [s, r, m]; linarith
  let bump : ContDiffBump m := ⟨r, s, hr, hrs⟩
  let L := m - s
  let U := m + s
  let M := ∫ x in L..U, bump x
  have hc : Continuous (bump : ℝ → ℝ) := bump.continuous
  have hleft : L ≤ m - r := by dsimp [L]; linarith
  have hright : m + r ≤ U := by dsimp [U]; linarith
  have hmiddle : (∫ x in m - r..m + r, bump x) = 2 * r := by
    calc
      _ = ∫ _ in m - r..m + r, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (show m - r ≤ m + r by linarith)] at hx
        apply bump.one_of_mem_closedBall
        change dist x m ≤ r
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hx.1, hx.2]
      _ = _ := by rw [intervalIntegral.integral_const]; ring
  have hM : d < M := by
    have h₁ := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hleft (fun x _ ↦ bump.nonneg (x := x))
    have h₂ := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hright (fun x _ ↦ bump.nonneg (x := x))
    dsimp [M]
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable L (m + r)) (hc.intervalIntegrable (m + r) U),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable L (m - r)) (hc.intervalIntegrable (m - r) (m + r)), hmiddle]
    dsimp [r]
    linarith
  have hMpos : 0 < M := hd.trans_lt hM
  let F (x : ℝ) := ∫ t in L..x, bump t
  have hF (x : ℝ) : HasDerivAt F (bump x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let ρ (x : ℝ) := 1 - F x / M
  have hρ (x : ℝ) : HasDerivAt ρ (-(bump x / M)) x := by
    exact ((hF x).div_const M).const_sub 1
  have hderiv (x : ℝ) :
      fderiv ℝ ρ x = (-(bump x / M)) • ContinuousLinearMap.id ℝ ℝ := by
    rw [(hρ x).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    exact mul_comm _ _
  let K : NNReal := ⟨M⁻¹, inv_nonneg.mpr hMpos.le⟩
  refine ⟨ρ, K, L, sub_pos.mpr hsm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_fderiv]
    refine ⟨fun x ↦ (hρ x).differentiableAt, ?_⟩
    have heq : fderiv ℝ ρ = fun x ↦ (-(bump x / M)) • ContinuousLinearMap.id ℝ ℝ :=
      funext hderiv
    rw [heq]
    exact (bump.contDiff.div_const M).neg.smul contDiff_const
  · apply lipschitzWith_of_nnnorm_fderiv_le (fun x ↦ (hρ x).differentiableAt)
    intro x
    change ‖fderiv ℝ ρ x‖ ≤ M⁻¹
    rw [hderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hMpos.le)
    intro y
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      norm_smul, norm_neg, norm_div, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_nonneg (bump.nonneg (x := x)),
      abs_of_pos hMpos]
    rw [← one_div M]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (bump.le_one (x := x)) hMpos.le) (abs_nonneg y)
  · change M⁻¹ * d < 1
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_lt_one hMpos).mpr hM
  · intro x hx
    have hz : F x = 0 := by
      change (∫ t in L..x, bump t) = 0
      trans (∫ _ in L..x, (0 : ℝ))
      swap
      · exact intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_comm, Set.uIcc_of_le hx] at ht
      apply bump.zero_of_le_dist
      change s ≤ dist t m
      rw [Real.dist_eq]
      have ht' : t ≤ m - s := ht.2
      exact le_trans (by linarith) (neg_le_abs (t - m))
    simp only [ρ, hz, zero_div, sub_zero]
  · intro x hx
    have hx' : U ≤ x := by dsimp [L, U, m] at *; linarith
    have hz : (∫ t in U..x, bump t) = 0 := by
      trans (∫ _ in U..x, (0 : ℝ))
      swap
      · exact intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx'] at ht
      apply bump.zero_of_le_dist
      change s ≤ dist t m
      rw [Real.dist_eq]
      have ht' : m + s ≤ t := ht.1
      exact le_trans (by linarith) (le_abs_self (t - m))
    have heq : F x = M := by
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hc.intervalIntegrable L U) (hc.intervalIntegrable U x)
      rw [hz, add_zero] at ha
      exact ha.symm
    simp only [ρ, heq, div_self hMpos.ne', sub_self]

private def applyPushes {n : ℕ} (P : Fin n → ℂ → ℂ) : List (Fin n) → ℂ → ℂ
  | [] => id
  | j :: js => fun z ↦ applyPushes P js (P j z)

private theorem applyPushes_of_fixed {n : ℕ} (P : Fin n → ℂ → ℂ)
    (l : List (Fin n)) (z : ℂ) (hz : ∀ j ∈ l, P j z = z) : applyPushes P l z = z := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change applyPushes P l (P j z) = z
    rw [hz j List.mem_cons_self]
    exact ih (fun k hk ↦ hz k (List.mem_cons_of_mem _ hk))

private theorem applyPushes_of_single {n : ℕ} (P : Fin n → ℂ → ℂ)
    (l : List (Fin n)) (hl : l.Nodup) {j : Fin n} (hj : j ∈ l) (z : ℂ)
    (h₁ : ∀ k ≠ j, P k z = z) (h₂ : ∀ k ≠ j, P k (P j z) = P j z) :
    applyPushes P l z = P j z := by
  induction l with
  | nil => exact (List.not_mem_nil hj).elim
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hj with rfl | hj
    · exact applyPushes_of_fixed P l _ (fun i hi ↦ h₂ i (fun e ↦ hk (e ▸ hi)))
    · have hne : k ≠ j := fun e ↦ hk (e ▸ hj)
      change applyPushes P l (P k z) = P j z
      rw [h₁ k hne]
      exact ih hl hj

private theorem compact_plane_extension (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (A : ℝ)
    (hfar : ∀ z, A ≤ ‖z‖ → f z = z) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.map f) ∧
      (∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map f) (z : OnePoint ℂ) =
        fderiv ℝ f z) ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map f) OnePoint.infty =
        ContinuousLinearMap.id ℝ ℂ := by
  have hc : Continuous (OnePoint.map f) :=
    (b65x_lift_continuous (fun _ : Unit ↦ f) (hf.continuous.comp continuous_snd)
      A (fun _ ↦ hfar)).comp ((continuous_const (y := ())).prodMk continuous_id)
  let V := (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 A)ᶜ
  have hV : IsOpen V :=
    OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall 0 A⟩
  have hInfty : OnePoint.infty ∈ V := fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz
  have he : OnePoint.map f =ᶠ[𝓝 (OnePoint.infty : OnePoint ℂ)] id := by
    filter_upwards [hV.mem_nhds hInfty] with x hx
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change (f z : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [hfar z]
      exact le_of_not_ge (fun hz ↦ hx ⟨z, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩)
  have hw (z : ℂ) : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (z : OnePoint ℂ)
      (OnePoint.map f) = f := by
    funext x
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OnePoint.map_some,
      b4cov_chartAt_coe, b4cov_chart0_symm, b4cov_chart0_coe, id_eq]
  have hfin (z : ℂ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OnePoint.map f) (z : OnePoint ℂ) := by
    rw [contMDiffAt_iff]
    refine ⟨hc.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (z : OnePoint ℂ) (OnePoint.map f)) _ _
    rw [hw]
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply,
      b4cov_chartAt_coe, b4cov_chart0_coe, id_eq] using
      (hf.contDiffAt (x := z)).contDiffWithinAt
  refine ⟨fun x ↦ ?_, fun z ↦ ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact contMDiff_id.contMDiffAt.congr_of_eventuallyEq he
    | coe z => exact hfin z
  · have hd := (hfin z).mdifferentiableAt (by simp)
    rw [hd.mfderiv, hw]
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
      Function.comp_apply, b4cov_chartAt_coe, b4cov_chart0_coe, id_eq]
    apply ContinuousLinearMap.ext
    intro a
    rfl
  · rw [he.mfderiv_eq, mfderiv_id]
    rfl

theorem tentRound_smooth_isotopy_rel_marks_aux {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv : ∀ j, ‖v j‖ < R) (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j)) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, ∃ H : unitInterval × OnePoint ℂ ≃ₜ unitInterval × OnePoint ℂ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E ∧
      (∀ t z, (H (t, z)).1 = t) ∧
      (∀ z, (H (0, z)).2 = OnePoint.map (b65x_round c v R) z) ∧
      (∀ z, (H (1, z)).2 = E z) ∧
      (∀ t j, (H (t, (c j : OnePoint ℂ))).2 = ((c j + v j : ℂ) : OnePoint ℂ)) ∧
      (∃ U ∈ 𝓝 (OnePoint.infty : OnePoint ℂ), ∀ t z, z ∈ U → (H (t, z)).2 = z) ∧
      (∀ j, ∀ᶠ z : ℂ in 𝓝 (c j), E (z : OnePoint ℂ) = ((z + v j : ℂ) : OnePoint ℂ)) ∧
      ∀ (z : OnePoint ℂ) (a d : ℂ), SignType.sign (b3_orient ℂ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z d)) = SignType.sign (b3_orient ℂ a d) := by
  classical
  choose ρ K ε hε hρ hK hsmall hone hzero using
    (fun j ↦ smooth_radial_cutoff ‖v j‖ R (norm_nonneg _) (hv j))
  let smooth (j : Fin n) (z : ℂ) := ρ j (dist z (c j))
  let tent (j : Fin n) (z : ℂ) := max 0 (1 - dist z (c j) / R)
  let g (t : unitInterval) (j : Fin n) (z : ℂ) :=
    (1 - (t : ℝ)) * tent j z + (t : ℝ) * smooth j z
  let P (t : unitInterval) (j : Fin n) (z : ℂ) := z + g t j z • v j
  let Φ (t : unitInterval) := applyPushes (P t) (List.finRange n)
  have hsc (j : Fin n) : ContDiff ℝ ∞ (smooth j) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = c j
    · subst z
      apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (c j) (hε j)] with w hw
      exact hone j _ (Metric.mem_ball.mp hw).le
    · have hw : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w - c j) z :=
        (contDiff_id.sub contDiff_const).contDiffAt
      simp only [smooth, dist_eq_norm]
      change ContDiffAt ℝ ∞ (ρ j ∘ fun y : ℂ ↦ ‖y - c j‖) z
      exact (hρ j).contDiffAt.comp z (ContDiffAt.norm ℂ hw (sub_ne_zero.mpr hz))
  have hsl (j : Fin n) : LipschitzWith (K j) (smooth j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((hK j).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [Real.dist_eq]; exact abs_dist_sub_le x y (c j)) (K j).coe_nonneg)
  have hPfar (t : unitInterval) (j : Fin n) (z : ℂ) (hz : R ≤ dist z (c j)) : P t j z = z := by
    have htent : tent j z = 0 := max_eq_left (sub_nonpos.mpr
      ((le_div_iff₀ hR).mpr (by simpa only [one_mul] using hz)))
    have hsm : smooth j z = 0 := hzero j _ (by linarith [hε j])
    simp only [P, g, htent, hsm, mul_zero, add_zero, zero_smul]
  have hPbij (t : unitInterval) (j : Fin n) : Function.Bijective (P t j) := by
    let A : NNReal := ⟨R⁻¹, inv_nonneg.mpr hR.le⟩
    let B : NNReal := ⟨(1 - (t : ℝ)) * (A : ℝ) * ‖v j‖ + (t : ℝ) * (K j : ℝ) * ‖v j‖,
      add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) A.coe_nonneg)
        (norm_nonneg _)) (mul_nonneg (mul_nonneg t.property.1 (K j).coe_nonneg) (norm_nonneg _))⟩
    have ht : (A : ℝ) * ‖v j‖ < 1 := by
      change R⁻¹ * ‖v j‖ < 1
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_lt_one hR).mpr (hv j)
    have hB : B < 1 := by
      change (1 - (t : ℝ)) * (A : ℝ) * ‖v j‖ + (t : ℝ) * (K j : ℝ) * ‖v j‖ < 1
      have hmax : max ((A : ℝ) * ‖v j‖) ((K j : ℝ) * ‖v j‖) < 1 :=
        max_lt ht (hsmall j)
      have h₁ := mul_le_mul_of_nonneg_left
        (le_max_left ((A : ℝ) * ‖v j‖) ((K j : ℝ) * ‖v j‖)) (sub_nonneg.mpr t.property.2)
      have h₂ := mul_le_mul_of_nonneg_left
        (le_max_right ((A : ℝ) * ‖v j‖) ((K j : ℝ) * ‖v j‖)) t.property.1
      nlinarith only [hmax, h₁, h₂]
    apply b65x_add_contracting_bijective (K := B)
    refine ⟨hB, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h₁ : |tent j x - tent j y| ≤ (A : ℝ) * dist x y := by
      rw [← Real.dist_eq]
      exact (b6m_radial_tent_lipschitz (c j) R hR).dist_le_mul x y
    have h₂ : |smooth j x - smooth j y| ≤ (K j : ℝ) * dist x y := by
      rw [← Real.dist_eq]
      exact (hsl j).dist_le_mul x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have heq : g t j x - g t j y = (1 - (t : ℝ)) * (tent j x - tent j y) +
        (t : ℝ) * (smooth j x - smooth j y) := by dsimp [g]; ring
    rw [heq]
    apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (norm_nonneg _)).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.property.2),
      abs_of_nonneg t.property.1]
    change _ ≤ ((1 - (t : ℝ)) * (A : ℝ) * ‖v j‖ +
      (t : ℝ) * (K j : ℝ) * ‖v j‖) * dist x y
    calc
      _ ≤ ((1 - (t : ℝ)) * ((A : ℝ) * dist x y) +
          (t : ℝ) * ((K j : ℝ) * dist x y)) * ‖v j‖ :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr t.property.2))
            (mul_le_mul_of_nonneg_left h₂ t.property.1)) (norm_nonneg _)
      _ = _ := by ring
  have hPball (t : unitInterval) (j : Fin n) (z : ℂ) (hz : dist z (c j) < R) :
      dist (P t j z) (c j) < R := by
    by_contra! h
    have he := (hPbij t j).injective (hPfar t j _ h)
    exact (not_le_of_gt hz) (he ▸ h)
  have hΦone (t : unitInterval) (j : Fin n) (z : ℂ) (hz : dist z (c j) < R) :
      Φ t z = P t j z := by
    apply applyPushes_of_single _ _ (List.nodup_finRange n) (List.mem_finRange j)
    · intro k hk
      apply hPfar
      have htri := dist_triangle (c j) z (c k)
      rw [dist_comm (c j) z] at htri
      linarith [hsep j k hk.symm]
    · intro k hk
      apply hPfar
      have htri := dist_triangle (c j) (P t j z) (c k)
      rw [dist_comm (c j) (P t j z)] at htri
      linarith [hsep j k hk.symm, hPball t j z hz]
  have hΦbij (t : unitInterval) : Function.Bijective (Φ t) := by
    change Function.Bijective (applyPushes (P t) (List.finRange n))
    generalize List.finRange n = l
    induction l with
    | nil => exact Function.bijective_id
    | cons j l ih => exact ih.comp (hPbij t j)
  have hPc (j : Fin n) : Continuous (fun q : unitInterval × ℂ ↦ P q.1 j q.2) := by
    change Continuous (fun q : unitInterval × ℂ ↦
      q.2 + ((1 - (q.1 : ℝ)) * tent j q.2 + (q.1 : ℝ) * smooth j q.2) • v j)
    have ht : Continuous fun z ↦ tent j z := by dsimp [tent]; fun_prop
    have hs := (hsc j).continuous
    fun_prop
  have hΦc : Continuous (fun q : unitInterval × ℂ ↦ Φ q.1 q.2) := by
    change Continuous (fun q : unitInterval × ℂ ↦ applyPushes (P q.1) (List.finRange n) q.2)
    generalize List.finRange n = l
    induction l with
    | nil => exact continuous_snd
    | cons j l ih => exact ih.comp (continuous_fst.prodMk (hPc j))
  let A : ℝ := R + ∑ j, ‖c j‖
  have hfar (t : unitInterval) (z : ℂ) (hz : A ≤ ‖z‖) : Φ t z = z := by
    apply applyPushes_of_fixed
    intro j _
    apply hPfar
    have ha : ‖c j‖ ≤ ∑ k, ‖c k‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_univ j)
    have hb := dist_triangle z (c j) 0
    rw [dist_zero_right, dist_zero_right] at hb
    dsimp [A] at hz
    linarith
  have hΦzero (z : ℂ) : Φ 0 z = b65x_round c v R z := by
    change applyPushes (P 0) (List.finRange n) z = b65x_pushList c v R (List.finRange n) z
    generalize List.finRange n = l
    induction l generalizing z with
    | nil => rfl
    | cons j l ih =>
      change applyPushes (P 0) l (P 0 j z) = b65x_pushList c v R l (b65x_tent (c j) (v j) R z)
      rw [ih]
      congr 1
      change z + ((1 - (0 : ℝ)) * tent j z + 0 * smooth j z) • v j = _
      simp only [tent, b65x_tent, sub_zero, one_mul, zero_mul, add_zero]
  have hPone (j : Fin n) (z : ℂ) : P 1 j z = z + smooth j z • v j := by
    change z + ((1 - (1 : ℝ)) * tent j z + 1 * smooth j z) • v j = _
    simp only [sub_self, zero_mul, one_mul, zero_add]
  have hPs (j : Fin n) : ContDiff ℝ ∞ (P 1 j) := by
    have heq : P 1 j = fun z ↦ z + smooth j z • v j := funext (hPone j)
    rw [heq]
    exact contDiff_id.add ((hsc j).smul_const _)
  have hPo (j : Fin n) (z w u : ℂ) :
      SignType.sign (b3_orient ℂ (fderiv ℝ (P 1 j) z w) (fderiv ℝ (P 1 j) z u)) =
        SignType.sign (b3_orient ℂ w u) := by
    rw [show P 1 j = (fun z ↦ z + smooth j z • v j) from funext (hPone j)]
    exact b6m_orient_sign_scalar_shift _ (K j) (hsl j) z (v j)
      ((hsc j).differentiable (by simp) z) (hsmall j) w u
  have hΦsmooth :
      ContDiff ℝ ∞ (Φ 1) ∧ ∀ z w u : ℂ,
        SignType.sign (b3_orient ℂ (fderiv ℝ (Φ 1) z w) (fderiv ℝ (Φ 1) z u)) =
        SignType.sign (b3_orient ℂ w u) := by
    change ContDiff ℝ ∞ (applyPushes (P 1) (List.finRange n)) ∧ ∀ z w u : ℂ,
      SignType.sign (b3_orient ℂ
        (fderiv ℝ (applyPushes (P 1) (List.finRange n)) z w)
        (fderiv ℝ (applyPushes (P 1) (List.finRange n)) z u)) =
      SignType.sign (b3_orient ℂ w u)
    generalize List.finRange n = l
    induction l with
    | nil =>
      refine ⟨contDiff_id, fun z w u ↦ ?_⟩
      change SignType.sign (b3_orient ℂ (fderiv ℝ id z w) (fderiv ℝ id z u)) = _
      rw [fderiv_id]
      rfl
    | cons j l ih =>
      obtain ⟨hs, ho⟩ := ih
      refine ⟨hs.comp (hPs j), fun z w u ↦ ?_⟩
      change SignType.sign (b3_orient ℂ
        (fderiv ℝ (applyPushes (P 1) l ∘ P 1 j) z w)
        (fderiv ℝ (applyPushes (P 1) l ∘ P 1 j) z u)) = _
      rw [fderiv_comp z (hs.differentiable (by simp) _) ((hPs j).differentiable (by simp) _)]
      exact (ho _ _ _).trans (hPo j z w u)
  let F : unitInterval × OnePoint ℂ → unitInterval × OnePoint ℂ :=
    fun q ↦ (q.1, OnePoint.map (Φ q.1) q.2)
  have hFc : Continuous F :=
    continuous_fst.prodMk (b65x_lift_continuous Φ hΦc A hfar)
  have hFb : Function.Bijective F := by
    constructor
    · rintro ⟨t, x⟩ ⟨u, y⟩ h
      change (t, OnePoint.map (Φ t) x) = (u, OnePoint.map (Φ u) y) at h
      obtain ⟨rfl, hxy⟩ := Prod.mk.inj h
      rw [(b65x_map_bijective (hΦbij t)).1 hxy]
    · rintro ⟨t, x⟩
      obtain ⟨y, hy⟩ := (b65x_map_bijective (hΦbij t)).2 x
      exact ⟨(t,y), Prod.ext rfl hy⟩
  let H := hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb)
  let G := OnePoint.map (Φ 1)
  have hGc : Continuous G :=
    (b65x_lift_continuous Φ hΦc A hfar).comp
      ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)
  let E := hGc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G (b65x_map_bijective (hΦbij 1)))
  obtain ⟨hEs, hEd, hEInfty⟩ := compact_plane_extension _ hΦsmooth.1 A (hfar 1)
  refine ⟨E, H, hEs, fun t z ↦ rfl, ?_, fun z ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro z
    change OnePoint.map (Φ 0) z = _
    rw [show Φ 0 = b65x_round c v R from funext hΦzero]
  · intro t j
    change (Φ t (c j) : OnePoint ℂ) = _
    rw [hΦone t j _ (by simpa only [dist_self] using hR)]
    have h₁ : tent j (c j) = 1 := by simp only [tent, dist_self, zero_div, sub_zero, max_eq_right zero_le_one]
    have h₂ : smooth j (c j) = 1 := by
      exact hone j _ (by rw [dist_self]; exact (hε j).le)
    have h₃ : g t j (c j) = 1 := by
      change (1 - (t : ℝ)) * tent j (c j) + (t : ℝ) * smooth j (c j) = 1
      rw [h₁, h₂]
      ring
    simp only [P, h₃, one_smul]
  · let U := (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 A)ᶜ
    refine ⟨U, ?_, ?_⟩
    · exact (OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closedBall,
        isCompact_closedBall 0 A⟩).mem_nhds (fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz)
    · intro t z hz
      induction z using OnePoint.rec with
      | infty => rfl
      | coe w =>
        change (Φ t w : OnePoint ℂ) = (w : OnePoint ℂ)
        rw [hfar t w (le_of_not_ge (fun hw ↦ hz ⟨w, by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hw, rfl⟩))]
  · intro j
    filter_upwards [Metric.ball_mem_nhds (c j) (lt_min hR (hε j))] with z hz
    change (Φ 1 z : OnePoint ℂ) = _
    have hd := Metric.mem_ball.mp hz
    rw [hΦone 1 j z (hd.trans_le (min_le_left _ _)), hPone]
    rw [show smooth j z = 1 from hone j _ (hd.le.trans (min_le_right _ _)), one_smul]
  · intro z w u
    change SignType.sign (b3_orient ℂ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z u)) = _
    induction z using OnePoint.rec with
    | infty => rw [hEInfty]; rfl
    | coe z => rw [hEd z]; exact hΦsmooth.2 z w u

#print axioms tentRound_smooth_isotopy_rel_marks_aux
