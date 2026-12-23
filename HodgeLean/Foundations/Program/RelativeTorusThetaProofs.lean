module

public import HodgeLean.Foundations.Program.RelativeTorusThetaDefs
import HodgeLean.Foundations.Program.RelativeTorusThetaPeriod
import HodgeLean.Foundations.Program.RelativeTorusThetaCover
import HodgeLean.Foundations.Program.RelativeTorusThetaSections
import HodgeLean.Foundations.Program.TorusAlgebraization
import HodgeLean.Foundations.Program.TorusAlgebraizationB52Gaussian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open AlgebraicGeometry.ComplexProjectiveSpace Manifold Filter
open scoped BigOperators ContDiff NNReal ENNReal LinearAlgebra.Projectivization TensorProduct Topology

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]

theorem RelativeTorusThetaProofs.local_flat_normalized_periods_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ) (hg : ∀ b, Module.finrank ℤ (L.fiber b) = 2 * g)
    (b : B) :
    ∃ (U : TopologicalSpace.Opens B) (_ : b ∈ U)
      (P : b2_NormalizedThetaPeriods (E := E) L F Q g U),
      ∃ hU : IsSimplyConnected (U : Set B),
      (∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) := by
  obtain ⟨V, hV, hb, hVo, _⟩ := hT.holomorphic b
  let U : TopologicalSpace.Opens B := ⟨V, hVo⟩
  let b₀ : U := ⟨b, hb⟩
  letI := hV.simplyConnectedSpace
  obtain ⟨d, initial, hd, hPair₀⟩ :=
    RelativeTorusThetaPeriod.integral_polarization_marking (L.fiber b) (Q b)
      (hT.polarized b).alt (b2_riemannForm_nondegenerate_aux (F b) (Q b)
        (hT.hodge b) (hT.polarized b)) g (hg b)
  let marking (x : U) : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] L.fiber (x : B) :=
    initial.trans (show L.fiber b ≃ₗ[ℤ] L.fiber (x : B) from
      (L.transport (show Path.Homotopic.Quotient b (x : B) from
        b2_LatticeLocalSystem.classIn V hV b₀ x)).toIntLinearEquiv)
  have hFlat (x y : U) (v : (Fin g → ℤ) × (Fin g → ℤ)) :
      L.transport (b2_LatticeLocalSystem.classIn V hV x y) (marking x v) = marking y v := by
    let p : Path b₀ x := PathConnectedSpace.somePath b₀ x
    let q : Path x y := PathConnectedSpace.somePath x y
    have hConcat : b2_LatticeLocalSystem.classIn V hV b₀ y =
        (b2_LatticeLocalSystem.classIn V hV b₀ x).trans
          (b2_LatticeLocalSystem.classIn V hV x y) := by
      rw [b2_LatticeLocalSystem.b2f_classIn_eq V hV (p.trans q), Path.map_trans]
      exact (Path.Homotopic.Quotient.mk_trans _ _).trans
        (congrArg₂ Path.Homotopic.Quotient.trans
          (b2_LatticeLocalSystem.b2f_classIn_eq V hV p).symm
          (b2_LatticeLocalSystem.b2f_classIn_eq V hV q).symm)
    change L.transport _ (L.transport _ (initial v)) = L.transport _ (initial v)
    rw [hConcat, L.b2f_transport_trans]
  have hPair (x : U) (m n m' n' : Fin g → ℤ) :
      Q x (marking x (m, n)) (marking x (m', n')) =
        ∑ i, (d i : ℤ) * (m i * n' i - n i * m' i) :=
    (hT.flat b x (b2_LatticeLocalSystem.classIn V hV b₀ x) _ _).trans (hPair₀ m n m' n')
  obtain ⟨P, hP⟩ :=
    RelativeTorusThetaPeriod.normalize_flat_polarization_marking L F Q hT U hV d hd marking hFlat hPair
  refine ⟨U, hb, P, hV, ?_⟩
  rw [hP]
  exact hFlat

theorem RelativeTorusThetaProofs.normalized_period_cover_charts_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (U : TopologicalSpace.Opens B)
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (hU : IsSimplyConnected (U : Set B))
    (hFlat : ∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) :
    letI := b2f_cs hT.holomorphic fr
    ∀ p : U × (Fin g → ℂ),
        ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
          p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source ∧
          ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source ∧
          ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω
            e.symm e.target := by
  letI := b2f_cs hT.holomorphic fr
  intro p
  obtain ⟨e, hp, he, hf⟩ :=
    RelativeTorusThetaCover.normalized_cover_forward L F Q hT g fr U P hU hFlat p
  exact ⟨e, hp, he, hf,
    RelativeTorusThetaCover.normalized_cover_inverse L F Q hT g fr U P hU hFlat e he⟩

theorem b2_local_normalizedPeriods_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hT : b2_IsPolarizedTorusFamily E L F Q)
    (g : ℕ) (hg : ∀ b, Module.finrank ℤ (L.fiber b) = 2 * g)
    (fr : ∀ x : B, b2f_Frame E L F g x)
    (b : B) :
    letI := b2f_cs hT.holomorphic fr
    ∃ (U : TopologicalSpace.Opens B) (_ : b ∈ U)
      (P : b2_NormalizedThetaPeriods (E := E) L F Q g U),
      ∃ hU : IsSimplyConnected (U : Set B),
      (∀ (b₁ b₂ : U) (v : (Fin g → ℤ) × (Fin g → ℤ)),
        L.transport (b2_LatticeLocalSystem.classIn (U : Set B) hU b₁ b₂) (P.marking b₁ v) =
          P.marking b₂ v) ∧
      ∀ p : U × (Fin g → ℂ),
        ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
          p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U P.coord) e.source ∧
          ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source ∧
          ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω
            e.symm e.target := by
  letI := b2f_cs hT.holomorphic fr
  obtain ⟨U, hb, P, hU, hFlat⟩ :=
    RelativeTorusThetaProofs.local_flat_normalized_periods_aux L F Q hT g hg b
  exact ⟨U, hb, P, hU, hFlat,
    RelativeTorusThetaProofs.normalized_period_cover_charts_aux L F Q hT g fr U P hU hFlat⟩


namespace RelativeTorusThetaProofs

private theorem levelThreeThetaExponent_apply {g : ℕ} (x : Fin g → ℂ)
    (q : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) :
    levelThreeThetaExponent x q = 3 * Real.pi * Complex.I *
      ((∑ i, ∑ j, x i * q.1 i j * x j) + 2 * ∑ i, x i * q.2 i) := by
  simp only [levelThreeThetaExponent, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ mul_right_comm (x i) (x j) (q.1 i j)


/-- A summable majorant for the Taylor series of continuous linear exponents.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem analyticAt_tsum_exp_linear_aux {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (exponent : ι → V →L[ℂ] ℂ) (p : V) (r : ℝ) (hr : 0 < r)
    (hmajor : Summable (fun n ↦
      ‖Complex.exp (exponent n p)‖ * Real.exp (r * ‖exponent n‖))) :
    AnalyticAt ℂ (fun q ↦ ∑' n, Complex.exp (exponent n q)) p := by
  let c (n : ι) := Complex.exp (exponent n p)
  let A (n : ι) (k : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ V) ℂ :=
    c n • (NormedSpace.expSeries ℂ ℂ k).compContinuousLinearMap (fun _ ↦ exponent n)
  let M (n : ι) (k : ℕ) : ℝ := ‖c n‖ * ((r * ‖exponent n‖) ^ k / (Nat.factorial k : ℝ))
  have hM (n : ι) (k : ℕ) : 0 ≤ M n k := by
    dsimp only [M]
    positivity
  have hrow (n : ι) : HasSum (M n) (‖c n‖ * Real.exp (r * ‖exponent n‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (r * ‖exponent n‖)).mul_left ‖c n‖
  have hprod : Summable (fun t : ι × ℕ ↦ M t.1 t.2) := by
    refine (summable_prod_of_nonneg (fun t ↦ hM t.1 t.2)).2 ⟨fun n ↦ (hrow n).summable, ?_⟩
    simpa only [(hrow _).tsum_eq, c] using hmajor
  have hswap := hprod.prod_symm
  have hbound (n : ι) (k : ℕ) : ‖A n k‖ * r ^ k ≤ M n k := by
    have hb := (NormedSpace.expSeries ℂ ℂ k).norm_compContinuousLinearMap_le
      (fun _ ↦ exponent n)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
    have he : ‖NormedSpace.expSeries ℂ ℂ k‖ = (1 : ℝ) / (Nat.factorial k : ℝ) := by
      simp [NormedSpace.expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin]
    rw [he] at hb
    rw [show ‖A n k‖ = ‖c n‖ *
        ‖(NormedSpace.expSeries ℂ ℂ k).compContinuousLinearMap (fun _ ↦ exponent n)‖
      from norm_smul _ _]
    unfold M
    rw [mul_pow]
    calc
      _ ≤ ‖c n‖ * ((1 / (Nat.factorial k : ℝ)) * ‖exponent n‖ ^ k) * r ^ k := by gcongr
      _ = _ := by ring
  have hcoef (k : ℕ) : Summable (fun n ↦ ‖A n k‖) := by
    have hs := ((hswap.prod_factor k).mul_right ((r ^ k)⁻¹))
    refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    calc
      ‖A n k‖ = (‖A n k‖ * r ^ k) * (r ^ k)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound n k) (by positivity)
  let S : FormalMultilinearSeries ℂ V ℂ := fun k ↦ ∑' n, A n k
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : 0 < (R : ℝ≥0∞) := ENNReal.coe_pos.mpr (show 0 < R from hr)
  have hsum : Summable (fun k ↦ ‖S k‖ * (R : ℝ) ^ k) := by
    refine hswap.prod.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    change ‖∑' n, A n k‖ * r ^ k ≤ ∑' n, M n k
    calc
      _ ≤ (∑' n, ‖A n k‖) * r ^ k :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hcoef k)) (by positivity)
      _ = ∑' n, ‖A n k‖ * r ^ k := ((hcoef k).tsum_mul_right _).symm
      _ ≤ _ := ((hcoef k).mul_right _).tsum_le_tsum (fun n ↦ hbound n k) (hswap.prod_factor k)
  refine HasFPowerSeriesOnBall.analyticAt
    (p := S) (r := (R : ℝ≥0∞)) ⟨S.le_radius_of_summable hsum, hR, ?_⟩
  intro y hy
  have hy' : ‖y‖ < r := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
    exact hy
  let a (n : ι) (k : ℕ) := A n k (fun _ ↦ y)
  have ha : Summable (fun t : ι × ℕ ↦ ‖a t.1 t.2‖) := by
    refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨n, k⟩ ↦ ?_)
    have hb := (A n k).le_opNorm (fun _ ↦ y)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
    exact hb.trans ((by gcongr : ‖A n k‖ * ‖y‖ ^ k ≤ ‖A n k‖ * r ^ k).trans (hbound n k))
  have hs : Summable (fun t : ι × ℕ ↦ a t.1 t.2) := ha.of_norm
  have heval (k : ℕ) : S k (fun _ ↦ y) = ∑' n, a n k :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ V) ℂ (fun _ ↦ y)).map_tsum (hcoef k).of_norm
  have hvalue (n : ι) : (∑' k, a n k) = Complex.exp (exponent n (p + y)) := by
    rw [map_add, Complex.exp_add]
    have he := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (exponent n y)).mul_left (c n)
    simpa only [a, A, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ← Complex.exp_eq_exp_ℂ, c] using he.tsum_eq
  have hcomm : (∑' k, ∑' n, a n k) = ∑' n, ∑' k, a n k :=
    Summable.tsum_comm (f := a) hs
  rw [show (∑' n, Complex.exp (exponent n (p + y))) = (∑' k, ∑' n, a n k)
    from (tsum_congr hvalue).symm.trans hcomm.symm]
  rw [funext heval]
  have hcol : Summable (fun t : ℕ × ι ↦ a t.2 t.1) := hs.prod_symm
  have hseries : Summable (fun k ↦ ∑' n, a n k) := hcol.prod
  exact hseries.hasSum

#print axioms analyticAt_tsum_exp_linear_aux

private theorem exponent_norm_bound {g : ℕ} (x : Fin g → ℂ) :
    ‖levelThreeThetaExponent x‖ ≤
      3 * Real.pi * ((g : ℝ) * g * ‖x‖ ^ 2 + 2 * g * ‖x‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  have hentry (i j : Fin g) : ‖q.1 i j‖ ≤ ‖q‖ :=
    (norm_le_pi_norm (q.1 i) j).trans
      ((norm_le_pi_norm q.1 i).trans (norm_fst_le q))
  have hquad : ‖∑ i, ∑ j, x i * q.1 i j * x j‖ ≤
      (g : ℝ) * g * ‖x‖ ^ 2 * ‖q‖ := by
    calc
      _ ≤ ∑ i : Fin g, ∑ j : Fin g, ‖x‖ * ‖q‖ * ‖x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, norm_mul]
            gcongr
            · exact norm_le_pi_norm x i
            · exact hentry i j
            · exact norm_le_pi_norm x j))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlinear : ‖∑ i, x i * q.2 i‖ ≤ (g : ℝ) * ‖x‖ * ‖q‖ := by
    calc
      _ ≤ ∑ i : Fin g, ‖x‖ * ‖q‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm x i) ((norm_le_pi_norm q.2 i).trans (norm_snd_le q))
            (norm_nonneg _) (norm_nonneg _))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [levelThreeThetaExponent_apply, norm_mul]
  calc
    _ ≤ 3 * Real.pi * ((g : ℝ) * g * ‖x‖ ^ 2 * ‖q‖ + 2 * ((g : ℝ) * ‖x‖ * ‖q‖)) := by
      have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hthree : ‖(3 : ℂ)‖ = 3 := by norm_num
      have hscalar : ‖(3 : ℂ) * Real.pi * Complex.I‖ = 3 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, hthree, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [hscalar]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
      rw [norm_mul, htwo]
      exact add_le_add hquad (mul_le_mul_of_nonneg_left hlinear (by norm_num))
    _ = _ := by ring

private theorem exponent_real_part {g : ℕ} (x : Fin g → ℝ)
    (Ω : Fin g → Fin g → ℂ) (z : Fin g → ℂ) :
    (levelThreeThetaExponent (fun i ↦ (x i : ℂ)) (Ω, z)).re =
      -(3 * Real.pi) *
        ((∑ i, ∑ j, x i * (Ω i j).im * x j) + 2 * ∑ i, x i * (z i).im) := by
  rw [levelThreeThetaExponent_apply, ← Complex.ofReal_ofNat (n := 3),
    ← Complex.ofReal_mul, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]
  simp only [Complex.add_im, Complex.im_sum, Complex.im_ofReal_mul, Complex.im_mul_ofReal,
    ← Complex.ofReal_ofNat (n := 2), neg_mul, mul_neg]

/-- Gaussian summability of the majorant for the theta Taylor coefficients.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem levelThreeTheta_exponentialMajorant_aux {g : ℕ} (d : Fin g → ℕ)
    (a : ∀ i, Fin (3 * d i))
    (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (hΩ : ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ j, x i * (Ω i j).im * x j) :
    let exponent (n : Fin g → ℤ) :=
      levelThreeThetaExponent (fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ)))
    ∃ r : ℝ, 0 < r ∧ Summable (fun n ↦
      ‖Complex.exp (exponent n ((fun i j ↦ Ω i j), z))‖ * Real.exp (r * ‖exponent n‖)) := by
  let shift : Fin g → ℝ := fun i ↦ (a i).val / (3 * (d i : ℝ))
  let u (n : Fin g → ℤ) : Fin g → ℝ := fun i ↦ n i
  let q (x : Fin g → ℝ) : ℝ := ∑ i, ∑ j, x i * (Ω i j).im * x j
  have hscale (t : ℝ) (x : Fin g → ℝ) : q (t • x) = t ^ 2 * q x := by
    simp only [q, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨c, hc, hq⟩ := b52_quadratic_lower_bound q (by dsimp only [q]; fun_prop) hscale hΩ
  let A : ℝ := 3 * Real.pi
  let r : ℝ := c / (2 * ((g : ℝ) * g + 1))
  let B : ℝ := A * (2 * (g : ℝ) * ‖z‖ + r * (2 * g))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hrq : r * ((g : ℝ) * g) ≤ c / 2 := by
    dsimp only [r]
    have hden : 0 < 2 * ((g : ℝ) * g + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  refine ⟨r, hr, ?_⟩
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin g)))
  let index (n : Fin g → ℤ) : L := ⟨u n, by
    apply ((Pi.basisFun ℝ (Fin g)).mem_span_iff_repr_mem ℤ _).2
    intro i
    exact ⟨n i, by rw [Pi.basisFun_repr]; rfl⟩⟩
  have hindex : Function.Injective index := by
    intro m n h
    funext i
    exact Int.cast_injective (congrFun (congrArg Subtype.val h) i : (m i : ℝ) = (n i : ℝ))
  have hdecay : 0 < A * c / 4 := by positivity
  have hsum := ((b52_summable_lattice_gaussian L hdecay B).comp_injective hindex).mul_left
    (Real.exp (A * c / 2 * ‖shift‖ ^ 2 + B * ‖shift‖))
  apply hsum.of_norm_bounded
  intro n
  let x : Fin g → ℝ := u n + shift
  let v : Fin g → ℂ := fun i ↦ (x i : ℂ)
  have hv : ‖v‖ = ‖x‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
      rw [show v i = (x i : ℂ) from rfl, Complex.norm_real]
      exact norm_le_pi_norm x i
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
      rw [← Complex.norm_real, show (x i : ℂ) = v i from rfl]
      exact norm_le_pi_norm v i
  have heq : (fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))) = v := by
    funext i
    simp only [v, x, u, shift, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change ‖‖Complex.exp (levelThreeThetaExponent _ (Ω, z))‖ *
      Real.exp (r * ‖levelThreeThetaExponent _‖)‖ ≤
    Real.exp (A * c / 2 * ‖shift‖ ^ 2 + B * ‖shift‖) *
      Real.exp (-(A * c / 4) * ‖u n‖ ^ 2 + B * ‖u n‖)
  rw [heq, Complex.norm_exp, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  have hre : (levelThreeThetaExponent v (Ω, z)).re =
      -A * (q x + 2 * ∑ i, x i * (z i).im) := exponent_real_part x Ω z
  rw [hre]
  have hnorm := exponent_norm_bound v
  rw [hv] at hnorm
  have hlin : -(∑ i, x i * (z i).im) ≤ (g : ℝ) * ‖x‖ * ‖z‖ := by
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ i : Fin g, ‖x‖ * ‖z‖ := Finset.sum_le_sum fun i _ ↦ by
        calc
          _ ≤ ‖x i * (z i).im‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
          _ ≤ _ := by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm x i)
              ((Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i))
              (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hupper : ‖x‖ ≤ ‖u n‖ + ‖shift‖ := norm_add_le _ _
  have hlower : ‖u n‖ ≤ ‖x‖ + ‖shift‖ := by
    have he : u n = x - shift := (add_sub_cancel_right (u n) shift).symm
    calc
      ‖u n‖ = ‖x - shift‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  have hsquare : ‖u n‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖shift‖ ^ 2 := by
    have hm := mul_self_le_mul_self (norm_nonneg (u n)) hlower
    nlinarith [sq_nonneg (‖x‖ - ‖shift‖)]
  change -A * (q x + 2 * ∑ i, x i * (z i).im) + r * ‖levelThreeThetaExponent v‖ ≤
    A * c / 2 * ‖shift‖ ^ 2 + B * ‖shift‖ + (-(A * c / 4) * ‖u n‖ ^ 2 + B * ‖u n‖)
  calc
    _ ≤ -(A * c / 2) * ‖x‖ ^ 2 + B * ‖x‖ := by
      have h1 := mul_le_mul_of_nonneg_left (hq x) hA.le
      have h2 := mul_le_mul_of_nonneg_left hlin hA.le
      have h3 := mul_le_mul_of_nonneg_left hnorm hr.le
      have h4 := mul_le_mul_of_nonneg_right hrq (mul_nonneg hA.le (sq_nonneg ‖x‖))
      change r * ‖levelThreeThetaExponent v‖ ≤ r * (A * _) at h3
      dsimp only [B]
      linarith only [h1, h2, h3, h4]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hsquare hdecay.le
      have h2 := mul_le_mul_of_nonneg_left hupper hB
      linarith only [h1, h2]

#print axioms levelThreeTheta_exponentialMajorant_aux

/-- Scalar analyticity of the explicit theta series on the positive period domain.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., Ch. 3. -/
theorem levelThreeTheta_analyticAt_aux {g : ℕ} (d : Fin g → ℕ)
    (a : ∀ i, Fin (3 * d i))
    (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (hΩ : ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ j, x i * (Ω i j).im * x j) :
    AnalyticAt ℂ
      (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) ↦ b2_levelThreeTheta d p.1 p.2 a)
      (Ω, z) := by
  obtain ⟨r, hr, hmajor⟩ := levelThreeTheta_exponentialMajorant_aux d a Ω z hΩ
  have han := analyticAt_tsum_exp_linear_aux
    (fun (n : Fin g → ℤ) ↦
      levelThreeThetaExponent (fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))))
    ((fun i j ↦ Ω i j), z) r hr hmajor
  simpa only [b2_levelThreeTheta, levelThreeThetaExponent_apply] using han

end RelativeTorusThetaProofs

theorem b2_levelThreeTheta_holomorphic_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) :
    ∃ (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
      (θ : U × (Fin g → ℂ) → CoordinateSpace N),
      (∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) ∧
      ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, CoordinateSpace N) ω θ := by
  classical
  let A := ∀ i, Fin (3 * P.degree i)
  letI : Nonempty A :=
    ⟨fun i ↦ ⟨0, Nat.mul_pos (by decide) (P.degree_pos i)⟩⟩
  let N := Fintype.card A - 1
  have hcard : Fintype.card A = N + 1 := by
    have hpos := Fintype.card_pos (α := A)
    dsimp only [N]
    omega
  let idx : Fin (N + 1) ≃ A := (Fintype.equivFinOfCardEq hcard).symm
  let θ : U × (Fin g → ℂ) → CoordinateSpace N :=
    fun p i ↦ b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)
  refine ⟨N, idx, θ, fun _ _ ↦ rfl, contMDiff_pi_module_iff.mpr ?_⟩
  have hω : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin g → Fin g → ℂ) ω
      (fun (b : U) (i j : Fin g) ↦ P.omega b i j) :=
    contMDiff_pi_module_iff.mpr fun i ↦
      contMDiff_pi_module_iff.mpr fun j ↦ P.omega_holomorphic i j
  have hparam : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ))
      𝓘(ℂ, (Fin g → Fin g → ℂ) × (Fin g → ℂ)) ω
      (fun p : U × (Fin g → ℂ) ↦ ((fun i j : Fin g ↦ P.omega p.1 i j), p.2)) :=
    (hω.comp contMDiff_fst).prodMk_space contMDiff_snd
  intro i p
  have hscalar := RelativeTorusThetaProofs.levelThreeTheta_analyticAt_aux
    P.degree (idx i) (P.omega p.1) p.2 (P.positive p.1)
  have hscalar' : ContMDiffAt 𝓘(ℂ, (Fin g → Fin g → ℂ) × (Fin g → ℂ)) 𝓘(ℂ, ℂ) ω
      (fun q : (Fin g → Fin g → ℂ) × (Fin g → ℂ) ↦
        b2_levelThreeTheta P.degree q.1 q.2 (idx i))
      ((fun j k : Fin g ↦ P.omega p.1 j k), p.2) :=
    hscalar.contDiffAt.contMDiffAt
  exact hscalar'.comp p (hparam p)

private theorem levelThreeTheta_integerPeriod {g : ℕ} (d : Fin g → ℕ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (a : ∀ i, Fin (3 * d i)) (m : Fin g → ℤ) :
    b2_levelThreeTheta d Ω (fun i ↦ z i + (d i : ℂ) * (m i : ℂ)) a =
      b2_levelThreeTheta d Ω z a := by
  unfold b2_levelThreeTheta
  congr 1
  funext n
  let x : Fin g → ℂ := fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))
  let k : Fin g → ℤ := fun i ↦ (3 * (d i : ℤ) * n i + ((a i).val : ℤ)) * m i
  change Complex.exp (3 * Real.pi * Complex.I *
      ((∑ i, ∑ j, x i * Ω i j * x j) +
        2 * ∑ i, x i * (z i + (d i : ℂ) * (m i : ℂ)))) =
    Complex.exp (3 * Real.pi * Complex.I *
      ((∑ i, ∑ j, x i * Ω i j * x j) + 2 * ∑ i, x i * z i))
  have hk : (∑ i, (k i : ℂ)) = 3 * ∑ i, x i * ((d i : ℂ) * (m i : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hd : d i ≠ 0 := by
      intro h
      exact (Nat.not_lt_zero _ (by simpa only [h, Nat.mul_zero] using (a i).isLt))
    have hdc : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    dsimp only [k, x]
    push_cast
    field_simp
    <;> ring
  have hexp : Complex.exp ((∑ i, (k i : ℂ)) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [← Int.cast_sum, Complex.exp_int_mul_two_pi_mul_I]
  have hshift : (∑ i, x i * (z i + (d i : ℂ) * (m i : ℂ))) =
      (∑ i, x i * z i) + ∑ i, x i * ((d i : ℂ) * (m i : ℂ)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hshift, mul_add 2, show 3 * (Real.pi : ℂ) * Complex.I *
      ((∑ i, ∑ j, x i * Ω i j * x j) +
        (2 * (∑ i, x i * z i) + 2 * (∑ i, x i * ((d i : ℂ) * (m i : ℂ))))) =
      3 * Real.pi * Complex.I *
        ((∑ i, ∑ j, x i * Ω i j * x j) + 2 * ∑ i, x i * z i) +
          (∑ i, (k i : ℂ)) * (2 * Real.pi * Complex.I) by rw [hk]; ring,
    Complex.exp_add, hexp, mul_one]

private theorem levelThreeTheta_complexPeriod {g : ℕ} (d : Fin g → ℕ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) (hΩ : ∀ i j, Ω i j = Ω j i)
    (z : Fin g → ℂ) (a : ∀ i, Fin (3 * d i)) (m : Fin g → ℤ) :
    b2_levelThreeTheta d Ω (fun i ↦ z i + ∑ j, Ω i j * (m j : ℂ)) a =
      Complex.exp (-3 * Real.pi * Complex.I *
        ((∑ i, ∑ j, (m i : ℂ) * Ω i j * (m j : ℂ)) +
          2 * ∑ i, (m i : ℂ) * z i)) * b2_levelThreeTheta d Ω z a := by
  let pairing (x y : Fin g → ℂ) : ℂ := ∑ i, ∑ j, x i * Ω i j * y j
  let eval (x : Fin g → ℂ) : ℂ := ∑ i, x i * z i
  let v : Fin g → ℂ := fun i ↦ m i
  let x (n : Fin g → ℤ) : Fin g → ℂ :=
    fun i ↦ (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight m
  have hswap (u : Fin g → ℂ) : pairing v u = pairing u v := by
    unfold pairing
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hΩ j i]
    ring
  have hquad (u : Fin g → ℂ) :
      pairing (u + v) (u + v) =
        pairing u u + pairing v u + (pairing u v + pairing v v) := by
    simp only [pairing, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  have heval (u : Fin g → ℂ) : eval (u + v) = eval u + eval v := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hlinear (u : Fin g → ℂ) :
      (∑ i, u i * (z i + ∑ j, Ω i j * v j)) = eval u + pairing u v := by
    simp only [eval, pairing, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  unfold b2_levelThreeTheta
  rw [← tsum_mul_left]
  let f (n : Fin g → ℤ) :=
    Complex.exp (-3 * Real.pi * Complex.I * (pairing v v + 2 * eval v)) *
      Complex.exp (3 * Real.pi * Complex.I * (pairing (x n) (x n) + 2 * eval (x n)))
  change (∑' n, Complex.exp (3 * Real.pi * Complex.I *
      (pairing (x n) (x n) + 2 * ∑ i, x n i * (z i + ∑ j, Ω i j * v j)))) =
    ∑' n, f n
  rw [← e.tsum_eq f]
  congr 1
  funext n
  have hx : x (e n) = x n + v := by
    funext i
    change ((n i + m i : ℤ) : ℂ) + _ = x n i + v i
    simp only [Int.cast_add, x, v]
    ring
  change Complex.exp (3 * Real.pi * Complex.I *
      (pairing (x n) (x n) + 2 * ∑ i, x n i * (z i + ∑ j, Ω i j * v j))) =
    Complex.exp (-3 * Real.pi * Complex.I * (pairing v v + 2 * eval v)) *
      Complex.exp (3 * Real.pi * Complex.I * (pairing (x (e n)) (x (e n)) + 2 * eval (x (e n))))
  rw [← Complex.exp_add, hlinear (x n), hx, hquad (x n), hswap (x n), heval (x n)]
  congr 1
  ring

/-- Degree two, residue one. Evaluate the frequency and constant term of the
zero summand, and the transformation of the nonzero theta value at the origin. -/
example :
    let d : Fin 1 → ℕ := fun _ ↦ 2
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ Complex.I
    let a : ∀ i, Fin (3 * d i) := fun _ ↦ 1
    let x (n : Fin 1 → ℤ) (i : Fin 1) := (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))
    let θ (z : Fin 1 → ℂ) := b2_levelThreeTheta d Ω z a
    3 * x 0 0 = 1 / 2 ∧
      Complex.exp (RelativeTorusThetaProofs.levelThreeThetaExponent (x 0) ((fun i j ↦ Ω i j), 0)) =
        Complex.exp (-Real.pi / 12) ∧
      IsNormalizedThetaSection d Ω θ ∧
      0 < (θ 0).re ∧ θ (fun _ ↦ Complex.I) / θ 0 = Complex.exp (3 * Real.pi) := by
  let d : Fin 1 → ℕ := fun _ ↦ 2
  let Ω : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ Complex.I
  let a : ∀ i, Fin (3 * d i) := fun _ ↦ 1
  let x (n : Fin 1 → ℤ) (i : Fin 1) := (n i : ℂ) + ((a i).val : ℂ) / (3 * (d i : ℂ))
  let θ (z : Fin 1 → ℂ) := b2_levelThreeTheta d Ω z a
  change 3 * x 0 0 = 1 / 2 ∧
    Complex.exp (RelativeTorusThetaProofs.levelThreeThetaExponent (x 0) ((fun i j ↦ Ω i j), 0)) =
      Complex.exp (-Real.pi / 12) ∧
    IsNormalizedThetaSection d Ω θ ∧
      0 < (θ 0).re ∧ θ (fun _ ↦ Complex.I) / θ 0 = Complex.exp (3 * Real.pi)
  let f (n : Fin 1 → ℤ) := Real.exp (-3 * Real.pi * ((n 0 : ℝ) + 1 / 6)^2)
  have hterm (n) :
      Complex.exp (RelativeTorusThetaProofs.levelThreeThetaExponent (x n) ((fun i j ↦ Ω i j), 0)) = (f n : ℂ) := by
    rw [show (f n : ℂ) =
      Complex.exp ((-3 * Real.pi * ((n 0 : ℝ) + 1 / 6)^2 : ℝ) : ℂ) from Complex.ofReal_exp _,
      RelativeTorusThetaProofs.levelThreeThetaExponent_apply]
    congr 1
    have hx : x n 0 = (n 0 : ℂ) + 1 / 6 := by norm_num [x, d, a]
    simp only [Fin.sum_univ_one, Pi.zero_apply, mul_zero, add_zero, Ω, hx,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination 3 * (Real.pi : ℂ) * ((n 0 : ℂ) + 1 / 6)^2 * Complex.I_sq
  have hΩ (v : Fin 1 → ℝ) (hv : v ≠ 0) :
      0 < ∑ i, ∑ j, v i * (Ω i j).im * v j := by
    simp only [Fin.sum_univ_one, Ω, Complex.I_im, mul_one]
    have hv₀ : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ (congrArg v (Subsingleton.elim i 0)).trans h)
    exact mul_self_pos.mpr hv₀
  obtain ⟨r, hr, hs⟩ := RelativeTorusThetaProofs.levelThreeTheta_exponentialMajorant_aux d a Ω 0 hΩ
  have hsf : Summable f := by
    apply hs.of_norm_bounded
    intro n
    change ‖f n‖ ≤
      ‖Complex.exp (RelativeTorusThetaProofs.levelThreeThetaExponent (x n) ((fun i j ↦ Ω i j), 0))‖ *
        Real.exp (r * ‖RelativeTorusThetaProofs.levelThreeThetaExponent (x n)‖)
    rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f n from Real.exp_nonneg _)]
    exact le_mul_of_one_le_right (Real.exp_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg hr.le (norm_nonneg _)))
  have hθ : 0 < (θ 0).re := by
    have hsum : θ 0 = ((∑' n, f n) : ℝ) := by
      rw [Complex.ofReal_tsum]
      unfold θ b2_levelThreeTheta
      apply tsum_congr
      intro n
      rw [← hterm n, RelativeTorusThetaProofs.levelThreeThetaExponent_apply] <;> rfl
    rw [hsum, Complex.ofReal_re]
    exact hsf.tsum_pos (fun n ↦ Real.exp_nonneg _) 0 (Real.exp_pos _)
  have hθne : θ 0 ≠ 0 := fun h ↦ hθ.ne' (by rw [h, Complex.zero_re])
  refine ⟨by norm_num [x, d, a], ?_, ?_, hθ, ?_⟩
  · rw [hterm 0, Complex.ofReal_exp]
    congr 1
    norm_num [f]
    <;> ring
  · refine ⟨fun z ↦ ?_, fun m z ↦ levelThreeTheta_integerPeriod d Ω z a m,
      fun m z ↦ levelThreeTheta_complexPeriod d Ω (fun _ _ ↦ rfl) z a m⟩
    have h := RelativeTorusThetaProofs.levelThreeTheta_analyticAt_aux d a Ω z hΩ
    exact (h.comp ((analyticAt_const (v := fun i j : Fin 1 ↦ Ω i j)).prod analyticAt_id)).differentiableAt
  · have h := levelThreeTheta_complexPeriod d Ω (fun _ _ ↦ rfl) 0 a (fun _ ↦ 1)
    simp only [Fin.sum_univ_one, Int.cast_one, Pi.zero_apply, mul_zero, mul_one, one_mul,
      add_zero, zero_add, Ω] at h
    have hfactor : -3 * (Real.pi : ℂ) * Complex.I * Complex.I = 3 * Real.pi := by
      linear_combination -3 * (Real.pi : ℂ) * Complex.I_sq
    rw [hfactor] at h
    change θ (fun _ ↦ Complex.I) / θ 0 = _
    have h' : θ (fun _ ↦ Complex.I) = Complex.exp (3 * Real.pi) * θ 0 := by
      simpa only [θ, Fin.sum_univ_one, Int.cast_one, Pi.zero_apply, zero_add, mul_one, Ω] using h
    rw [h', mul_div_cancel_right₀ _ hθne]

private theorem theta_proportional_of_cover_eq
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i))
    (b : U) (z w : Fin g → ℂ)
    (h : b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, z)) :
    ∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z) := by
  let qw : b2_fiberTorus L F b := QuotientAddGroup.mk ((P.coord b).symm w)
  let qz : b2_fiberTorus L F b := QuotientAddGroup.mk ((P.coord b).symm z)
  change (Sigma.mk (↑b : B) qw : Σ x : B, b2_fiberTorus L F x) =
    Sigma.mk (↑b : B) qz at h
  have hmk : qw = qz := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  change (QuotientAddGroup.mk ((P.coord b).symm w) : b2_fiberTorus L F b) =
    QuotientAddGroup.mk ((P.coord b).symm z) at hmk
  obtain ⟨l, hl⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hmk
  let m := ((P.marking b).symm l).1
  let n := ((P.marking b).symm l).2
  have hl' : P.marking b (m, n) = l := by
    apply (P.marking b).symm.injective
    exact (P.marking b).symm_apply_apply (m, n)
  have hdiff (i : Fin g) : w i - z i =
      (P.degree i : ℂ) * (m i : ℂ) + ∑ j, P.omega b i j * (n j : ℂ) := by
    have hcoord := congrFun (congrArg (P.coord b) hl) i
    rw [← hl', P.periods, map_sub, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, Pi.sub_apply] at hcoord
    exact hcoord.symm
  let z' : Fin g → ℂ := fun i ↦ z i + ∑ j, P.omega b i j * (n j : ℂ)
  have hw : w = fun i ↦ z' i + (P.degree i : ℂ) * (m i : ℂ) := by
    funext i
    change w i = z i + (∑ j, P.omega b i j * (n j : ℂ)) + (P.degree i : ℂ) * (m i : ℂ)
    calc
      w i = (w i - z i) + z i := (sub_add_cancel _ _).symm
      _ = _ := by rw [hdiff i]; ring
  let c := Complex.exp (-3 * Real.pi * Complex.I *
    ((∑ i, ∑ j, (n i : ℂ) * P.omega b i j * (n j : ℂ)) + 2 * ∑ i, (n i : ℂ) * z i))
  refine ⟨Units.mk0 c (Complex.exp_ne_zero _), ?_⟩
  funext i
  rw [hEval (b, w) i, hw, levelThreeTheta_integerPeriod]
  change b2_levelThreeTheta P.degree (P.omega b) z' (idx i) =
    c * θ (b, z) i
  rw [hEval (b, z) i]
  exact levelThreeTheta_complexPeriod P.degree (P.omega b) (P.symmetric b) z (idx i) n

#print axioms theta_proportional_of_cover_eq

private theorem theta_cube_section_expansion
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i))
    (b : U) :
    let e := (P.coord b).symm.trans (b2_coord ((L.cFiber b) ⧸ F b))
    ∃ (hw : b2_IsWeightOne (L.fiber b) (F b))
      (_ : b2_IsRiemannForm (L.fiber b) (F b) (Q b))
      (t : Fin g → ℂ) (μ : (Fin g → ℂ) → ℂ),
      Differentiable ℂ μ ∧ (∀ z, μ z ≠ 0) ∧
      ∀ s : b5_sections (L.fiber b) (F b) hw (Q b) 3,
        ∃ coeff : Fin (N + 1) → ℂ,
          ∀ z, s.val (e (z + t)) = μ z * ∑ j, coeff j * θ (b, z) j := by
  obtain ⟨hw, hq⟩ := RelativeTorusThetaSections.normalized_periods_riemann_form L F Q P b
  obtain ⟨t, μ, hdμ, hμ, hNorm⟩ :=
    RelativeTorusThetaSections.appell_humbert_normalized L F Q P b hw hq
  refine ⟨hw, hq, t, μ, hdμ, hμ, ?_⟩
  intro s
  obtain ⟨coeff, hc⟩ := RelativeTorusThetaSections.normalized_theta_fourier_span
    P.degree P.degree_pos (P.omega b) (P.symmetric b) (P.positive b) _ (hNorm s)
  refine ⟨coeff ∘ idx, fun z ↦ ?_⟩
  have hSum : (∑ j, (coeff ∘ idx) j * θ (b, z) j) =
      ∑ a, coeff a * b2_levelThreeTheta P.degree (P.omega b) z a := by
    exact Fintype.sum_equiv idx _ _ fun j ↦ by rw [Function.comp_apply, hEval]
  rw [hSum, ← hc z]
  rw [mul_comm (μ z), div_mul_cancel₀ _ (hμ z)]

theorem RelativeTorusThetaProofs.level_three_theta_nonvanishing_aux
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    ∀ p, θ p ≠ 0 := by
  rintro ⟨b, z⟩ hzero
  obtain ⟨hw, hq, t, μ, _, _, hExpand⟩ := theta_cube_section_expansion P N idx θ hEval b
  let e := (P.coord b).symm.trans (b2_coord ((L.cFiber b) ⧸ F b))
  obtain ⟨s, hs⟩ := b5_Lcube_basepointFree (L.fiber b) (F b) hw (Q b) hq (e (z + t))
  obtain ⟨coeff, hcoeff⟩ := hExpand s
  apply hs
  rw [hcoeff z, hzero]
  simp

theorem RelativeTorusThetaProofs.level_three_theta_separates_points_aux
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    ∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) →
      b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, z) := by
  intro b z w hProp
  obtain ⟨c, hc⟩ := hProp
  obtain ⟨hw, hq, t, μ, _, hμ, hExpand⟩ := theta_cube_section_expansion P N idx θ hEval b
  let e := (P.coord b).symm.trans (b2_coord ((L.cFiber b) ⧸ F b))
  by_contra hne
  have hlat : ¬ ∃ l, e (w + t) = e (z + t) + b5_lattice (L.fiber b) (F b) l := by
    rintro ⟨l, hl⟩
    apply hne
    change (Sigma.mk (↑b : B) (QuotientAddGroup.mk ((P.coord b).symm w)) :
      Σ x : B, b2_fiberTorus L F x) =
      Sigma.mk (↑b : B) (QuotientAddGroup.mk ((P.coord b).symm z))
    apply congrArg (Sigma.mk (↑b : B))
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨l, (b2_coord _).injective ?_⟩
    change b5_lattice (L.fiber b) (F b) l =
      (b2_coord _) ((P.coord b).symm w - (P.coord b).symm z)
    rw [map_sub]
    change b5_lattice (L.fiber b) (F b) l = e w - e z
    simp only [map_add] at hl
    calc
      b5_lattice (L.fiber b) (F b) l =
          (e z + e t + b5_lattice (L.fiber b) (F b) l) - (e z + e t) :=
        (add_sub_cancel_left _ _).symm
      _ = e w - e z := by rw [← hl]; abel
  obtain ⟨s₁, s₂, hs⟩ :=
    b5_Lcube_separatesPoints (L.fiber b) (F b) hw (Q b) hq (e (z + t)) (e (w + t)) hlat
  have scale (s : b5_sections (L.fiber b) (F b) hw (Q b) 3) :
      s.val (e (w + t)) = ((c : ℂ) * μ w / μ z) * s.val (e (z + t)) := by
    obtain ⟨coeff, hcoeff⟩ := hExpand s
    rw [hcoeff z, hcoeff w, hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsums : (∑ i, coeff i * ((c : ℂ) * θ (b, z) i)) =
        (c : ℂ) * ∑ i, coeff i * θ (b, z) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsums]
    field_simp [hμ z]
    <;> ring
  apply hs
  rw [scale s₂, scale s₁]
  ring

theorem RelativeTorusThetaProofs.level_three_theta_separates_tangents_aux
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    ∀ b z i, θ (b, z) i ≠ 0 →
      Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
        (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z) := by
  intro b z i hi
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  obtain ⟨hw, hq, t, μ, hdμ, hμ, hExpand⟩ := theta_cube_section_expansion P N idx θ hEval b
  let e := (P.coord b).symm.trans (b2_coord ((L.cFiber b) ⧸ F b))
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hev : e v ≠ 0 := fun h ↦ hv0 (e.injective (h.trans (map_zero e).symm))
  obtain ⟨s, hs, hsd⟩ :=
    b5_Lcube_separatesTangents (L.fiber b) (F b) hw (Q b) hq (e (z + t)) (e v) hev
  obtain ⟨coeff, hcoeff⟩ := hExpand s
  let R (w : Fin g → ℂ) : CoordinateSpace N := fun j ↦ θ (b, w) j / θ (b, w) i
  let C : CoordinateSpace N →L[ℂ] ℂ :=
    ∑ j, coeff j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) ↦ ℂ) j
  have hC (q : CoordinateSpace N) : C q = ∑ j, coeff j * q j := by
    simp only [C, sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
  have hθ (j : Fin (N + 1)) : DifferentiableAt ℂ (fun w ↦ θ (b, w) j) z := by
    simp only [hEval]
    exact (RelativeTorusThetaProofs.levelThreeTheta_analyticAt_aux
      P.degree (idx j) (P.omega b) z (P.positive b)).differentiableAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℂ)
        (fun k l : Fin g ↦ P.omega b k l) z).differentiableAt
  have hR : DifferentiableAt ℂ R z := by
    apply differentiableAt_pi.mpr
    intro j
    change DifferentiableAt ℂ (fun w ↦ θ (b, w) j / θ (b, w) i) z
    simpa only [div_eq_mul_inv] using (hθ j).fun_mul ((hθ i).fun_inv hi)
  have hT : HasFDerivAt (fun w ↦ e (w + t)) A z := by
    change HasFDerivAt (fun w ↦ A (w + t)) A z
    simp only [map_add]
    exact A.hasFDerivAt.add_const (A t)
  have hS := s.property.1.differentiableAt.hasFDerivAt.comp z hT
  have hCS := C.hasFDerivAt.comp z hR.hasFDerivAt
  have hU : (fun w ↦ s.val (e (w + t))) =ᶠ[𝓝 z]
      (fun w ↦ (μ w * θ (b, w) i) * C (R w)) := by
    filter_upwards [(hθ i).continuousAt.eventually_ne hi] with w hn
    rw [hcoeff w, hC, mul_assoc]
    apply congrArg (fun a : ℂ ↦ μ w * a)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change coeff j * θ (b, w) j = θ (b, w) i * (coeff j * (θ (b, w) j / θ (b, w) i))
      field_simp [hn]
      <;> ring
  have hCS0 : C (R z) = 0 := by
    have hp := hU.eq_of_nhds
    rw [hs] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero (hμ z) hi)
  have hD := (((hdμ z).hasFDerivAt.mul (hθ i).hasFDerivAt).mul hCS).congr_of_eventuallyEq hU
  have hLin := DFunLike.congr_fun (hS.fderiv.symm.trans hD.fderiv) v
  exact hsd (by simpa [A, hCS0, R, hv] using hLin)

theorem b2_levelThreeTheta_fibreGeometry_aux
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U)
    (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
    (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hEval : ∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) :
    (∀ p, θ p ≠ 0) ∧
    (∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) ↔
      b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, z)) ∧
    ∀ b z i, θ (b, z) i ≠ 0 →
      Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
        (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z) := by
  refine ⟨RelativeTorusThetaProofs.level_three_theta_nonvanishing_aux P N idx θ hEval, ?_,
    RelativeTorusThetaProofs.level_three_theta_separates_tangents_aux P N idx θ hEval⟩
  intro b z w
  exact ⟨RelativeTorusThetaProofs.level_three_theta_separates_points_aux P N idx θ hEval b z w,
    theta_proportional_of_cover_eq P N idx θ hEval b z w⟩

theorem b2_levelThreeTheta_family_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b)} {U : TopologicalSpace.Opens B}
    (P : b2_NormalizedThetaPeriods (E := E) L F Q g U) :
    ∃ (N : ℕ) (idx : Fin (N + 1) ≃ (∀ i, Fin (3 * P.degree i)))
      (θ : U × (Fin g → ℂ) → CoordinateSpace N),
      (∀ p i, θ p i = b2_levelThreeTheta P.degree (P.omega p.1) p.2 (idx i)) ∧
      ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, CoordinateSpace N) ω θ ∧
      (∀ p, θ p ≠ 0) ∧
      (∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) ↔
        b2_thetaCover L F U P.coord (b, w) = b2_thetaCover L F U P.coord (b, z)) ∧
      ∀ b z i, θ (b, z) i ≠ 0 →
        Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
          (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z) := by
  obtain ⟨N, idx, θ, hEval, hHol⟩ := b2_levelThreeTheta_holomorphic_aux P
  obtain ⟨hNZ, hLines, hImm⟩ := b2_levelThreeTheta_fibreGeometry_aux P N idx θ hEval
  exact ⟨N, idx, θ, hEval, hHol, hNZ, hLines, hImm⟩

private theorem thetaProjectiveDescent
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {U : TopologicalSpace.Opens B}
    (coord : ∀ b : U, ((L.cFiber b) ⧸ F b) ≃ₗ[ℂ] (Fin g → ℂ))
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b))
    (hLift : ∀ p : U × (Fin g → ℂ),
      ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
        p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U coord) e.source)
    (N : ℕ) (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hCont : Continuous θ)
    (hNZ : ∀ p, θ p ≠ 0)
    (hLines : ∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) ↔
      b2_thetaCover L F U coord (b, w) = b2_thetaCover L F U coord (b, z)) :
    let T := ↥(U.comap ⟨b2_proj L F, (b2_proj_isProperMap (E := E) L F hw).continuous⟩)
    ∃ j : T → Projectivization ℂ (CoordinateSpace N),
      Continuous j ∧
      (∀ ⦃x y : T⦄, b2_proj L F x.1 = b2_proj L F y.1 → j x = j y → x = y) ∧
      ∀ p : U × (Fin g → ℂ),
        j ⟨b2_thetaCover L F U coord p, p.1.property⟩ = Projectivization.mk ℂ (θ p) (hNZ p) := by
  classical
  let T := ↥(U.comap ⟨b2_proj L F, (b2_proj_isProperMap (E := E) L F hw).continuous⟩)
  let cover : U × (Fin g → ℂ) → T :=
    fun p ↦ ⟨b2_thetaCover L F U coord p, p.1.property⟩
  let line : U × (Fin g → ℂ) → Projectivization ℂ (CoordinateSpace N) :=
    fun p ↦ Projectivization.mk ℂ (θ p) (hNZ p)
  have hsurj : Function.Surjective cover := by
    rintro ⟨⟨b, t⟩, hb⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨(⟨b, hb⟩, coord ⟨b, hb⟩ v), Subtype.ext ?_⟩
    exact congrArg (fun w : (L.cFiber b) ⧸ F b ↦
      (⟨b, QuotientAddGroup.mk w⟩ : b2_totalSpace L F))
      ((coord ⟨b, hb⟩).symm_apply_apply v)
  have hline : ∀ p q : U × (Fin g → ℂ), p.1 = q.1 →
      (line p = line q ↔ cover p = cover q) := by
    rintro ⟨b, w⟩ ⟨b', z⟩ hb
    change b = b' at hb
    subst b'
    constructor
    · intro he
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (hNZ (b, w)) (hNZ (b, z))).mp he
      have hc0 : c ≠ 0 := by
        intro hc0
        apply hNZ (b, w)
        rw [← hc, hc0, zero_smul]
      exact Subtype.ext ((hLines b z w).mp ⟨Units.mk0 c hc0, hc.symm⟩)
    · intro he
      obtain ⟨c, hc⟩ := (hLines b z w).mpr (congrArg Subtype.val he)
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ (hNZ (b, w)) (hNZ (b, z))).mpr
        ⟨(c : ℂ), hc.symm⟩
  let lift : T → U × (Fin g → ℂ) := fun x ↦ (hsurj x).choose
  have hlift (x : T) : cover (lift x) = x := (hsurj x).choose_spec
  have hbase {p q : U × (Fin g → ℂ)}
      (he : b2_proj L F (cover p).1 = b2_proj L F (cover q).1) : p.1 = q.1 :=
    Subtype.ext he
  let j : T → Projectivization ℂ (CoordinateSpace N) := line ∘ lift
  have hj (p) : j (cover p) = line p :=
    (hline _ _ (hbase (congrArg (fun x : T ↦ b2_proj L F x.1) (hlift (cover p))))).mpr
      (hlift (cover p))
  have hlineCont : Continuous line :=
    continuous_quot_mk.comp (hCont.subtype_mk hNZ)
  refine ⟨j, continuous_iff_continuousAt.mpr ?_, ?_, hj⟩
  · intro x
    obtain ⟨e, hp, he⟩ := hLift (lift x)
    have hx : e (lift x) = x.1 := (he hp).trans (congrArg Subtype.val (hlift x))
    have hxt : x.1 ∈ e.target := hx ▸ e.map_source hp
    let V : Set T := Subtype.val ⁻¹' e.target
    have hV : V ∈ 𝓝 x :=
      (e.open_target.preimage continuous_subtype_val).mem_nhds hxt
    have hc : ContinuousWithinAt (fun y : T ↦ line (e.symm y.1)) V x :=
      (hlineCont.comp_continuousOn (e.continuousOn_symm.comp
        continuous_subtype_val.continuousOn (fun _ hy ↦ hy))).continuousWithinAt hxt
    apply (hc.continuousAt hV).congr
    filter_upwards [hV] with y hy
    have hcy : cover (e.symm y.1) = y := Subtype.ext
      ((he (e.map_target hy)).symm.trans (e.right_inv hy))
    exact (hj (e.symm y.1)).symm.trans (congrArg j hcy)
  · intro x y hb he
    have hxy : b2_proj L F (cover (lift x)).1 = b2_proj L F (cover (lift y)).1 := by
      rw [hlift, hlift]
      exact hb
    exact (hlift x).symm.trans (((hline _ _ (hbase hxy)).mp he).trans (hlift y))

theorem b2_theta_coordinateDescent_aux
    [IsManifold 𝓘(ℂ, E) ω B]
    {g : ℕ} {L : b2_LatticeLocalSystem B} {F : ∀ b, Submodule ℂ (L.cFiber b)}
    {U : TopologicalSpace.Opens B}
    (coord : ∀ b : U, ((L.cFiber b) ⧸ F b) ≃ₗ[ℂ] (Fin g → ℂ))
    [ChartedSpace (E × (Fin g → ℂ)) (b2_totalSpace L F)]
    [IsManifold 𝓘(ℂ, E × (Fin g → ℂ)) ω (b2_totalSpace L F)]
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b))
    (hLift : ∀ p : U × (Fin g → ℂ),
      ∃ e : OpenPartialHomeomorph (U × (Fin g → ℂ)) (b2_totalSpace L F),
        p ∈ e.source ∧ Set.EqOn e (b2_thetaCover L F U coord) e.source ∧
        ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, E × (Fin g → ℂ)) ω e e.source ∧
        ContMDiffOn 𝓘(ℂ, E × (Fin g → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) ω e.symm e.target)
    (N : ℕ) (θ : U × (Fin g → ℂ) → CoordinateSpace N)
    (hHol : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, CoordinateSpace N) ω θ)
    (hNZ : ∀ p, θ p ≠ 0)
    (hLines : ∀ b z w, (∃ c : ℂˣ, θ (b, w) = (c : ℂ) • θ (b, z)) ↔
      b2_thetaCover L F U coord (b, w) = b2_thetaCover L F U coord (b, z))
    (hImm : ∀ b z i, θ (b, z) i ≠ 0 →
      Function.Injective (fderiv ℂ (fun w : Fin g → ℂ ↦
        (fun j ↦ θ (b, w) j / θ (b, w) i : CoordinateSpace N)) z)) :
    ∃ j : ↥(U.comap ⟨b2_proj L F, (b2_proj_isProperMap (E := E) L F hw).continuous⟩) →
        Projectivization ℂ (CoordinateSpace N),
      b2_ThetaLocalCoordinates (E := E) (g := g) L F hw U N j ∧
      ∀ p : U × (Fin g → ℂ),
        j ⟨b2_thetaCover L F U coord p, p.1.property⟩ = Projectivization.mk ℂ (θ p) (hNZ p) := by
  classical
  obtain ⟨j, hj, hinj, heval⟩ :=
    thetaProjectiveDescent (E := E) coord hw (fun p ↦ by
      obtain ⟨e, hp, he, _, _⟩ := hLift p
      exact ⟨e, hp, he⟩) N θ hHol.continuous hNZ hLines
  refine ⟨j, ⟨hj, hinj, ?_⟩, heval⟩
  rintro ⟨⟨b, t⟩, hb⟩
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
  let q : U × (Fin g → ℂ) := (⟨b, hb⟩, coord ⟨b, hb⟩ v)
  obtain ⟨e, hq, he, hForward, hInverse⟩ := hLift q
  have heq : e q = ⟨b, QuotientAddGroup.mk v⟩ :=
    (he hq).trans (congrArg (fun w : (L.cFiber b) ⧸ F b ↦
      (⟨b, QuotientAddGroup.mk w⟩ : b2_totalSpace L F))
      ((coord ⟨b, hb⟩).symm_apply_apply v))
  obtain ⟨i, hi⟩ : ∃ i, θ q i ≠ 0 := by
    by_contra! h
    exact hNZ q (funext h)
  let ev : CoordinateSpace N →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let W : Set (U × (Fin g → ℂ)) := {p | θ p i ≠ 0}
  have hW : IsOpen W :=
    isOpen_ne_fun (ev.continuous.comp hHol.continuous) continuous_const
  let V : TopologicalSpace.Opens (b2_totalSpace L F) :=
    ⟨e.target ∩ e.symm ⁻¹' W, e.symm.isOpen_inter_preimage hW⟩
  have hbase (x : V) : b2_proj L F x.1 = (e.symm x.1).1 := by
    exact (congrArg (b2_proj L F)
      ((he (e.map_target x.property.1)).symm.trans (e.right_inv x.property.1))).symm
  let hV (x : V) : b2_proj L F x.1 ∈ U := (hbase x).symm ▸ (e.symm x.1).1.property
  let r : U × (Fin g → ℂ) → CoordinateSpace N :=
    fun p ↦ (θ p i)⁻¹ • θ p
  refine ⟨V, ?_, hV, i, r ∘ e.symm, ?_, ?_, ?_⟩
  · have hmem : e q ∈ V :=
      ⟨e.map_source hq, by
        change θ (e.symm (e q)) i ≠ 0
        rw [e.left_inv hq]
        exact hi⟩
    exact (congrArg (fun y : b2_totalSpace L F ↦ y ∈ V) heq).mp hmem
  · intro x
    exact inv_mul_cancel₀ x.property.2
  · intro x
    have hx : b2_thetaCover L F U coord (e.symm x.1) = x.1 :=
      (he (e.map_target x.property.1)).symm.trans (e.right_inv x.property.1)
    have hn : r (e.symm x.1) ≠ 0 :=
      smul_ne_zero (inv_ne_zero x.property.2) (hNZ _)
    refine ⟨hn, ?_⟩
    have hjx := heval (e.symm x.1)
    rw [show (⟨b2_thetaCover L F U coord (e.symm x.1), (e.symm x.1).1.property⟩ :
      ↥(U.comap ⟨b2_proj L F, (b2_proj_isProperMap (E := E) L F hw).continuous⟩)) =
      ⟨x.1, hV x⟩ from Subtype.ext hx] at hjx
    rw [hjx]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hn (hNZ _)).mpr ⟨_, rfl⟩
  · let k : U × (Fin g → ℂ) → B × CoordinateSpace N := fun p ↦ (p.1, r p)
    let K := 𝓘(ℂ, E).prod 𝓘(ℂ, Fin g → ℂ)
    let J := 𝓘(ℂ, E).prod 𝓘(ℂ, CoordinateSpace N)
    let I := 𝓘(ℂ, E × (Fin g → ℂ))
    have hc : ContMDiff K 𝓘(ℂ, E) ω (fun p : U × (Fin g → ℂ) ↦ (p.1 : B)) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have hr (p : U × (Fin g → ℂ)) (hp : p ∈ W) :
        ContMDiffAt K 𝓘(ℂ, CoordinateSpace N) ω r p := by
      have hinv : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Inv.inv (θ p i) :=
        (contDiffAt_inv ℂ (show θ p i ≠ 0 from hp) (n := ω)).contMDiffAt
      have hmul : ContDiff ℂ ω (fun a : ℂ × CoordinateSpace N ↦ a.1 • a.2) :=
        contDiff_fst.smul contDiff_snd
      have hscalar : ContMDiffAt K 𝓘(ℂ, ℂ) ω (fun a ↦ (θ a i)⁻¹) p :=
        hinv.comp p (ev.contDiff.contMDiff.comp hHol).contMDiffAt
      exact hmul.contMDiff.contMDiffAt.comp p (hscalar.prodMk_space hHol.contMDiffAt)
    have hk (p : U × (Fin g → ℂ)) (hp : p ∈ W) : ContMDiffAt K J ω k p :=
      hc.contMDiffAt.prodMk (hr p hp)
    let f : b2_totalSpace L F → B × CoordinateSpace N :=
      fun x ↦ (b2_proj L F x, r (e.symm x))
    have hf (x : V) : (k ∘ e.symm) =ᶠ[𝓝 x.1] f := by
      filter_upwards [V.isOpen.mem_nhds x.property] with y hy
      exact Prod.ext (hbase ⟨y, hy⟩).symm rfl
    have hs (x : V) : ContMDiffAt I K ω e.symm x.1 :=
      hInverse.contMDiffAt (e.open_target.mem_nhds x.property.1)
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · exact (((hk _ hx.2).comp x (hs ⟨x, hx⟩)).congr_of_eventuallyEq
        (hf ⟨x, hx⟩).symm).contMDiffWithinAt
    · have neω : (ω : WithTop ℕ∞) ≠ 0 := by simp
      have hkd := (hk _ x.property.2).mdifferentiableAt neω
      have hsd := (hs x).mdifferentiableAt neω
      have hfd : MDifferentiableAt I J f x.1 :=
        (hkd.comp x.1 hsd).congr_of_eventuallyEq (hf x).symm
      change Function.Injective (mfderivWithin I J f V x.1)
      have hfderiv : mfderiv I J (k ∘ e.symm) x.1 = mfderiv I J f x.1 :=
        (hf x).mfderiv_eq
      rw [mfderivWithin_eq_mfderiv (V.isOpen.uniqueMDiffOn x.1 x.property) hfd,
        ← hfderiv, mfderiv_comp x.1 hkd hsd]
      have hsInj : Function.Injective (mfderiv I K e.symm x.1) := by
        have hFor := (hForward.contMDiffAt
          (e.open_source.mem_nhds (e.map_target x.property.1))).mdifferentiableAt neω
        have heId : (e ∘ e.symm) =ᶠ[𝓝 x.1] id := by
          filter_upwards [e.open_target.mem_nhds x.property.1] with y hy
          exact e.right_inv hy
        have hcomp := mfderiv_comp_apply x.1 hFor hsd
        rw [heId.mfderiv_eq, mfderiv_id] at hcomp
        exact (show Function.LeftInverse (mfderiv K I e (e.symm x.1))
          (mfderiv I K e.symm x.1) from fun u ↦ (hcomp u).symm).injective
      apply Function.Injective.comp _ hsInj
      let p := e.symm x.1
      have hval : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → B) p.1 =
          ContinuousLinearMap.id ℂ E := by
        have hv := (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ω) p.1).mdifferentiableAt neω
        have hchart := (contMDiffAt_extChartAt (I := 𝓘(ℂ, E)) (n := ω)
          (x := (p.1 : B))).mdifferentiableAt neω
        have h := mfderiv_comp p.1 hchart hv
        change mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.1) p.1 = _ at h
        rw [mfderiv_extChartAt_self, mfderiv_extChartAt_self] at h
        exact h.symm
      have hfirst : mfderiv K 𝓘(ℂ, E) (fun y : U × (Fin g → ℂ) ↦ (y.1 : B)) p =
          ContinuousLinearMap.fst ℂ E (Fin g → ℂ) := by
        rw [show (fun y : U × (Fin g → ℂ) ↦ (y.1 : B)) = Subtype.val ∘ Prod.fst from rfl,
          mfderiv_comp p ((contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ω) p.1).mdifferentiableAt neω)
            mdifferentiableAt_fst, hval, mfderiv_fst]
        ext u
        rfl
      have hk' := mfderiv_prodMk (hc.contMDiffAt.mdifferentiableAt neω)
        ((hr p x.property.2).mdifferentiableAt neω)
      change Function.Injective (mfderiv K J k p)
      rw [show mfderiv K J k p = _ from hk', hfirst]
      intro u w huw
      have hw₁ : u.1 = w.1 :=
        congrArg (fun a : E × CoordinateSpace N ↦ a.1) huw
      have hw₂ := congrArg (fun a : E × CoordinateSpace N ↦ a.2) huw
      let A := mfderiv K 𝓘(ℂ, CoordinateSpace N) r p
      change A u = A w at hw₂
      have hvertical : ∀ d : Fin g → ℂ, A (0, d) =
          fderiv ℂ (fun z : Fin g → ℂ ↦ (fun j ↦ θ (p.1, z) j / θ (p.1, z) i :
            CoordinateSpace N)) p.2 d := by
        intro d
        let slice : (Fin g → ℂ) → U × (Fin g → ℂ) := fun z ↦ (p.1, z)
        have hSlice : MDifferentiableAt 𝓘(ℂ, Fin g → ℂ) K slice p.2 :=
          mdifferentiableAt_const.prodMk mdifferentiableAt_id
        have hd := mfderiv_comp_apply p.2 ((hr p x.property.2).mdifferentiableAt neω) hSlice d
        have hright : mfderiv 𝓘(ℂ, Fin g → ℂ) K slice p.2 d = (0, d) := by
          exact DFunLike.congr_fun (mfderiv_prod_right (x₀ := p.1) (y₀ := p.2)) d
        rw [hright] at hd
        have heqFun : (r ∘ slice) =
            (fun z : Fin g → ℂ ↦ (fun j ↦ θ (p.1, z) j / θ (p.1, z) i :
              CoordinateSpace N)) := by
          funext z j
          exact (div_eq_inv_mul _ _).symm
        change mfderiv 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, CoordinateSpace N) (r ∘ slice) p.2 d =
          A (0, d) at hd
        rw [mfderiv_eq_fderiv, heqFun] at hd
        exact hd.symm
      have hdiff : A (0, u.2 - w.2) = 0 := by
        rw [show (0, u.2 - w.2) = u - w from Prod.ext
          (show 0 = u.1 - w.1 by rw [hw₁, sub_self]) rfl, map_sub, hw₂, sub_self]
      let D := fderiv ℂ (fun z : Fin g → ℂ ↦ (fun j ↦ θ (p.1, z) j / θ (p.1, z) i :
        CoordinateSpace N)) p.2
      have hzero : D (u.2 - w.2) = D 0 := by
        exact ((hvertical (u.2 - w.2)).symm.trans hdiff).trans (map_zero D).symm
      have hz := (hImm p.1 p.2 i x.property.2) hzero
      exact Prod.ext hw₁ (sub_eq_zero.mp hz)

#print axioms RelativeTorusThetaProofs.levelThreeTheta_analyticAt_aux
#print axioms b2_levelThreeTheta_holomorphic_aux
#print axioms b2_theta_coordinateDescent_aux
#print axioms RelativeTorusThetaProofs.local_flat_normalized_periods_aux
#print axioms RelativeTorusThetaProofs.normalized_period_cover_charts_aux
#print axioms RelativeTorusThetaProofs.level_three_theta_nonvanishing_aux
#print axioms RelativeTorusThetaProofs.level_three_theta_separates_points_aux
#print axioms RelativeTorusThetaProofs.level_three_theta_separates_tangents_aux

end HodgeLean.Foundations.Program
