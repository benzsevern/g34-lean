module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoCurve
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoSmooth

@[expose] public section

/-!
# Comparison of the Griffiths--Schmid norm with a fixed norm

The form `q(N, A) = Re tr(N⁻¹ Aᴴ N A)` is jointly continuous near an invertible `N₀`. If it is
positive definite in `A` at `N₀`, then by compactness of the unit sphere it dominates `λ ‖A‖²`
uniformly for `N` near `N₀`.
-/

noncomputable section

open Module Set Filter Topology
open scoped TensorProduct Matrix

namespace HodgeLean.Foundations.Program

/-- The Hilbert--Schmidt form `Re tr(N⁻¹ Aᴴ N A)` of a square array `A` for a Gram matrix `N`. -/
def PeriodDomainGeometryGeo_hsForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℂ) (A : ι → ι → ℂ) : ℝ :=
  (Matrix.trace (N⁻¹ * (Matrix.of A)ᴴ * N * Matrix.of A)).re

theorem PeriodDomainGeometryGeo_hsForm_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℂ) (r : ℝ) (A : ι → ι → ℂ) :
    PeriodDomainGeometryGeo_hsForm N ((r : ℂ) • A) = r ^ 2 * PeriodDomainGeometryGeo_hsForm N A := by
  have h1 : Matrix.of ((r : ℂ) • A) = (r : ℂ) • Matrix.of A := rfl
  simp only [PeriodDomainGeometryGeo_hsForm, h1, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_smul,
    smul_eq_mul]
  rw [show (r : ℂ) * r = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]

theorem PeriodDomainGeometryGeo_continuousAt_hsForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N₀ : Matrix ι ι ℂ} (hN₀ : N₀.det ≠ 0) (A₀ : ι → ι → ℂ) :
    ContinuousAt (fun z : Matrix ι ι ℂ × (ι → ι → ℂ) ↦ PeriodDomainGeometryGeo_hsForm z.1 z.2)
      (N₀, A₀) := by
  have hinv : ContinuousAt (fun z : Matrix ι ι ℂ × (ι → ι → ℂ) ↦ z.1⁻¹) (N₀, A₀) := by
    have h := continuousAt_matrix_inv N₀
      (NormedRing.inverse_continuousAt (Units.mk0 N₀.det hN₀))
    exact h.comp continuousAt_fst
  set g : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) → ℝ := fun w ↦
    (Matrix.trace (w.1 * (Matrix.of w.2.2)ᴴ * w.2.1 * Matrix.of w.2.2)).re
  have hg : Continuous g := by
    have hA : Continuous (fun w : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) ↦
        (Matrix.of w.2.2 : Matrix ι ι ℂ)) := continuous_snd.comp continuous_snd
    have hM : Continuous (fun w : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) ↦ w.1) :=
      continuous_fst
    have hN : Continuous (fun w : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) ↦ w.2.1) :=
      continuous_fst.comp continuous_snd
    have h1 : Continuous (fun w : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) ↦
        (Matrix.of w.2.2 : Matrix ι ι ℂ)ᴴ) := hA.matrix_conjTranspose
    have h2 : Continuous (fun w : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) ↦
        w.1 * (Matrix.of w.2.2 : Matrix ι ι ℂ)ᴴ) := hM.matrix_mul h1
    have h3 : Continuous (fun w : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) ↦
        w.1 * (Matrix.of w.2.2 : Matrix ι ι ℂ)ᴴ * w.2.1) := h2.matrix_mul hN
    have h4 : Continuous (fun w : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ι → ℂ) ↦
        w.1 * (Matrix.of w.2.2 : Matrix ι ι ℂ)ᴴ * w.2.1 * Matrix.of w.2.2) := h3.matrix_mul hA
    exact Complex.continuous_re.comp h4.matrix_trace
  have hpair : ContinuousAt (fun z : Matrix ι ι ℂ × (ι → ι → ℂ) ↦ (z.1⁻¹, z.1, z.2))
      (N₀, A₀) :=
    hinv.prodMk (continuousAt_fst.prodMk continuousAt_snd)
  have h := hg.continuousAt.comp hpair
  refine h.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  rfl

/-- **Uniform lower bound.** If `q(N₀, ·)` is positive definite, then `q(N, A) ≥ λ ‖A‖²` for all
`N` near `N₀`. -/
theorem PeriodDomainGeometryGeo_hsForm_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N₀ : Matrix ι ι ℂ} (hN₀ : N₀.det ≠ 0)
    (hpos : ∀ A : ι → ι → ℂ, A ≠ 0 → 0 < PeriodDomainGeometryGeo_hsForm N₀ A) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ N in 𝓝 N₀, ∀ A : ι → ι → ℂ,
      l * ‖A‖ ^ 2 ≤ PeriodDomainGeometryGeo_hsForm N A := by
  set S := Metric.sphere (0 : ι → ι → ℂ) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  by_cases hne : S.Nonempty
  swap
  · -- the space of arrays is zero
    refine ⟨1, one_pos, Filter.Eventually.of_forall fun N A ↦ ?_⟩
    have hA : A = 0 := by
      by_contra hA
      exact hne ⟨‖A‖⁻¹ • A, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]⟩
    subst hA
    simp [PeriodDomainGeometryGeo_hsForm]
  have hcont : ContinuousOn (PeriodDomainGeometryGeo_hsForm N₀) S :=
    fun A _ ↦ ((PeriodDomainGeometryGeo_continuousAt_hsForm hN₀ A).comp
      (Continuous.prodMk_right N₀).continuousAt).continuousWithinAt
  obtain ⟨A₀, hA₀S, hmin⟩ := hS.exists_isMinOn hne hcont
  have hA₀ : A₀ ≠ 0 := by
    intro h
    rw [h] at hA₀S
    simp [S] at hA₀S
  set m := PeriodDomainGeometryGeo_hsForm N₀ A₀
  have hm : 0 < m := hpos A₀ hA₀
  refine ⟨m / 2, half_pos hm, ?_⟩
  have hev : ∀ᶠ N in 𝓝 N₀, ∀ A ∈ S, m / 2 ≤ PeriodDomainGeometryGeo_hsForm N A := by
    refine hS.eventually_forall_of_forall_eventually fun A hA ↦ ?_
    have h := PeriodDomainGeometryGeo_continuousAt_hsForm hN₀ A
    have hmA : m ≤ PeriodDomainGeometryGeo_hsForm N₀ A := hmin hA
    exact h.eventually (eventually_ge_nhds (by linarith))
  filter_upwards [hev] with N hN A
  by_cases hA : A = 0
  · subst hA
    simp [PeriodDomainGeometryGeo_hsForm]
  have hnA : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hu : (‖A‖⁻¹ : ℝ) • A ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnA.ne']
  have h1 := hN _ hu
  have h2 : A = ((‖A‖ : ℝ) : ℂ) • (((‖A‖⁻¹ : ℝ) : ℂ) • A) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnA.ne', Complex.ofReal_one, one_smul]
  have h3 : ((‖A‖⁻¹ : ℝ) : ℂ) • A = (‖A‖⁻¹ : ℝ) • A := (Complex.coe_smul _ _)
  rw [h2, PeriodDomainGeometryGeo_hsForm_smul, h3]
  have : ‖((‖A‖ : ℝ) : ℂ) • ((‖A‖⁻¹ : ℝ) • A)‖ = ‖A‖ := by
    rw [norm_smul, Complex.norm_real, norm_norm, norm_smul, norm_inv, norm_norm,
      mul_inv_cancel_left₀ hnA.ne']
  rw [this]
  nlinarith [sq_nonneg ‖A‖]

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

theorem PeriodDomainGeometryGeo_gsNormSq_eq (G : d1b_Flag V) (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    d1b_gsNormSq n Q G X =
      PeriodDomainGeometryGeo_hsForm (d1b_gram n Q G)ᵀ (d1b_endCoord V X) := rfl

variable (Q) in
/-- The Gram matrix assembled from an operator standing for the Weil operator. -/
def PeriodDomainGeometryGeo_gramMat (T : EV →L[ℂ] EV) :
    Matrix (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) ℂ :=
  Matrix.of fun i j ↦ PeriodDomainGeometryGeo_gramL Q i j T

theorem PeriodDomainGeometryGeo_continuous_gramMat :
    Continuous (fun T : EV →L[ℂ] EV ↦ PeriodDomainGeometryGeo_gramMat Q T) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact LinearMap.continuous_of_finiteDimensional (PeriodDomainGeometryGeo_gramL Q i j)

/-- The assembled Weil operator is continuous at a point of the period domain. -/
theorem PeriodDomainGeometryGeo_continuousAt_weilE {G₀ : d1b_Flag V}
    (hD₀ : G₀ ∈ d1_PeriodDomain n Q f) (a c : ℤ) :
    ContinuousAt (PeriodDomainGeometryGeo_weilE n Q a c) G₀ := by
  have hobl : ∀ p, ContinuousAt (fun G : d1b_Flag V ↦ PeriodDomainGeometryGeo_obl Q G p) G₀ := by
    intro p
    obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_hodgeOp hD₀ p
    have hP : Continuous fun G : d1b_Flag V ↦ d1b_proj (G p) :=
      PeriodDomainGeometryGeo_continuous_proj p
    have hH : Continuous fun G : d1b_Flag V ↦
        PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p)) :=
      (PeriodDomainGeometryGeo_continuous_hodgeOp Q).comp hP
    have hI : ContinuousAt (fun G : d1b_Flag V ↦
        Ring.inverse (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p)))) G₀ := by
      have h1 : ContinuousAt Ring.inverse
          (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G₀ p))) := by
        rw [← hu]; exact PeriodDomainGeometryGeo_continuousAt_inverse u
      exact ContinuousAt.comp (g := Ring.inverse) h1 hH.continuousAt
    exact (hI.mul hP.continuousAt).mul continuousAt_const
  show ContinuousAt (fun G : d1b_Flag V ↦ ∑ p ∈ Finset.Icc a c, Iexp (2 * p - n) •
    (PeriodDomainGeometryGeo_obl Q G p - PeriodDomainGeometryGeo_obl Q G (p + 1))) G₀
  exact tendsto_finsetSum _ fun p _ ↦
    (Filter.Tendsto.sub (hobl p) (hobl (p + 1))).const_smul _

/-- **The Griffiths--Schmid norm dominates a fixed norm near a point.** -/
theorem PeriodDomainGeometryGeo_gsNormSq_lower {G₀ : d1b_Flag V}
    (hD₀ : G₀ ∈ d1_PeriodDomain n Q f)
    (hgs : ∀ X : Module.End ℂ (ℂ ⊗[ℚ] V), X ≠ 0 → 0 < d1b_gsNormSq n Q G₀ X) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ (G : d1b_Flag V) in 𝓝 G₀, G ∈ d1_PeriodDomain n Q f →
      ∀ X : Module.End ℂ (ℂ ⊗[ℚ] V), l * ‖d1b_endCoord V X‖ ^ 2 ≤ d1b_gsNormSq n Q G X := by
  have h₀ := PeriodDomainGeometryGeo_mem_compactDual hD₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc⟩ := h₀.1.separated
  have hwin : ∀ G ∈ d1_PeriodDomain n Q f, G a = ⊤ ∧ G c = ⊥ := fun G hG ↦
    ⟨PeriodDomainGeometryGeo_eq_top_of_le h₀ (PeriodDomainGeometryGeo_mem_compactDual hG) ha
      le_rfl, PeriodDomainGeometryGeo_eq_bot_of_le h₀ (PeriodDomainGeometryGeo_mem_compactDual hG)
      hc le_rfl⟩
  have hgramG : ∀ G ∈ d1_PeriodDomain n Q f, d1b_gram n Q G =
      PeriodDomainGeometryGeo_gramMat Q (PeriodDomainGeometryGeo_weilE n Q a c G) := by
    intro G hG
    ext i j
    exact PeriodDomainGeometryGeo_gram_eq hG (hwin G hG).1 (hwin G hG).2 i j
  set N₀ := (d1b_gram n Q G₀)ᵀ
  have hdet : N₀.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact PeriodDomainGeometryGeo_det_gram_ne_zero hD₀
  have hpos : ∀ A, A ≠ 0 → 0 < PeriodDomainGeometryGeo_hsForm N₀ A := by
    intro A hA
    have h := hgs ((d1b_endCoord V).symm A) (by simpa using hA)
    rwa [PeriodDomainGeometryGeo_gsNormSq_eq, LinearEquiv.apply_symm_apply] at h
  obtain ⟨l, hl, hev⟩ := PeriodDomainGeometryGeo_hsForm_lower hdet hpos
  refine ⟨l, hl, ?_⟩
  have hN : ContinuousAt (fun G : d1b_Flag V ↦
      (PeriodDomainGeometryGeo_gramMat Q (PeriodDomainGeometryGeo_weilE n Q a c G))ᵀ) G₀ :=
    (continuous_id.matrix_transpose.continuousAt).comp
      ((PeriodDomainGeometryGeo_continuous_gramMat).continuousAt.comp
        (PeriodDomainGeometryGeo_continuousAt_weilE hD₀ a c))
  have hN₀ : (PeriodDomainGeometryGeo_gramMat Q (PeriodDomainGeometryGeo_weilE n Q a c G₀))ᵀ =
      N₀ := by rw [← hgramG G₀ hD₀]
  have hev' := hN.eventually (hN₀ ▸ hev)
  filter_upwards [hev'] with G hG hGD X
  have h := hG (d1b_endCoord V X)
  rw [← hgramG G hGD] at h
  exact h

end HodgeLean.Foundations.Program
