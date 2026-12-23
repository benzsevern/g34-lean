module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoComp

@[expose] public section

/-!
# Step projections along the cells

For a nilpotent `X` with matrix `Y`, the orthogonal projection onto `exp(X) W` is
`F(P_W, Y) = T (T + T† - 1)⁻¹` with `T = θ(exp X) P_W θ(exp(-X))`. The map `F` is smooth near
`(P₀, 0)` for an orthogonal projection `P₀`, so the derivative of `Y ↦ F(P, Y)` at `0` is bounded
uniformly for `P` near `P₀`.
-/

noncomputable section

open Module Set Filter Topology
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

variable (V) in
/-- The exponential of a matrix, as an operator on Euclidean coordinates.
Source: Humphreys, *Introduction to Lie Algebras and Representation Theory*, §2.3. -/
def PeriodDomainGeometryGeo_expOp (Y : MatV) : EV →L[ℂ] EV :=
  PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm Y))

example : PeriodDomainGeometryGeo_expOp V 0 = 1 := by
  simp [PeriodDomainGeometryGeo_expOp, PeriodDomainGeometryGeo_expNil_zero]

variable (V) in
/-- The projection onto `exp(Y) W` as a formula in `P_W` and `Y`.
Source: Kato, *Perturbation Theory for Linear Operators*, §I.6.8. -/
def PeriodDomainGeometryGeo_projF (z : (EV →L[ℂ] EV) × MatV) : EV →L[ℂ] EV :=
  (PeriodDomainGeometryGeo_expOp V z.2 * z.1 * PeriodDomainGeometryGeo_expOp V (-z.2)) *
    Ring.inverse (PeriodDomainGeometryGeo_idemOp
      (PeriodDomainGeometryGeo_expOp V z.2 * z.1 * PeriodDomainGeometryGeo_expOp V (-z.2)))

example (P : EV →L[ℂ] EV) : EV →L[ℂ] EV := PeriodDomainGeometryGeo_projF V (P, 0)

theorem PeriodDomainGeometryGeo_proj_map_expNil (W : Submodule ℂ (ℂ ⊗[ℚ] V)) {Y : MatV}
    (hY : IsNilpotent ((d1b_endCoord V).symm Y)) :
    d1b_proj (W.map (e1_expNil ((d1b_endCoord V).symm Y))) =
      PeriodDomainGeometryGeo_projF V (d1b_proj W, Y) := by
  rw [PeriodDomainGeometryGeo_proj_map (PeriodDomainGeometryGeo_expNil_neg_mul hY)
    (PeriodDomainGeometryGeo_expNil_mul_neg hY) W]
  simp only [PeriodDomainGeometryGeo_projF, PeriodDomainGeometryGeo_expOp, map_neg]

theorem PeriodDomainGeometryGeo_contDiff_expOp :
    ContDiff ℝ 1 (PeriodDomainGeometryGeo_expOp V) := by
  have hlin : (fun Y : MatV ↦ PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y)) =
      ⇑(LinearMap.toContinuousLinearMap ((PeriodDomainGeometryGeo_theta V).toLinearMap ∘ₗ
        (d1b_endCoord V).symm.toLinearMap)) := rfl
  have : CompleteSpace (EV →L[ℂ] EV) := FiniteDimensional.complete ℂ _
  have h : ∀ Y₀ : MatV, AnalyticAt ℂ (PeriodDomainGeometryGeo_expOp V) Y₀ := by
    intro Y₀
    refine PeriodDomainGeometryGeo_analyticAt_theta_expNil ?_
    rw [hlin]
    exact ContinuousLinearMap.analyticAt _ _
  exact contDiff_iff_contDiffAt.mpr fun Y₀ ↦
    ((h Y₀).contDiffAt.restrict_scalars ℝ).of_le le_top

theorem PeriodDomainGeometryGeo_contDiffAt_projF {P₀ : EV →L[ℂ] EV} (hP₀ : P₀ * P₀ = P₀) :
    ContDiffAt ℝ 1 (PeriodDomainGeometryGeo_projF V) (P₀, 0) := by
  have he : ContDiff ℝ 1 (fun z : (EV →L[ℂ] EV) × MatV ↦ PeriodDomainGeometryGeo_expOp V z.2) :=
    PeriodDomainGeometryGeo_contDiff_expOp.comp contDiff_snd
  have he' : ContDiff ℝ 1
      (fun z : (EV →L[ℂ] EV) × MatV ↦ PeriodDomainGeometryGeo_expOp V (-z.2)) :=
    PeriodDomainGeometryGeo_contDiff_expOp.comp contDiff_snd.neg
  have hT : ContDiffAt ℝ 1 (fun z : (EV →L[ℂ] EV) × MatV ↦
      PeriodDomainGeometryGeo_expOp V z.2 * z.1 * PeriodDomainGeometryGeo_expOp V (-z.2))
      (P₀, 0) :=
    PeriodDomainGeometryGeo_contDiffAt_comp
      (PeriodDomainGeometryGeo_contDiffAt_comp he.contDiffAt contDiff_fst.contDiffAt)
      he'.contDiffAt
  have hT0 : PeriodDomainGeometryGeo_expOp V (0 : MatV) * P₀ *
      PeriodDomainGeometryGeo_expOp V (-(0 : MatV)) = P₀ := by
    simp [PeriodDomainGeometryGeo_expOp, PeriodDomainGeometryGeo_expNil_zero]
  have hI : ContDiffAt ℝ 1 (fun z : (EV →L[ℂ] EV) × MatV ↦ PeriodDomainGeometryGeo_idemOp
      (PeriodDomainGeometryGeo_expOp V z.2 * z.1 * PeriodDomainGeometryGeo_expOp V (-z.2)))
      (P₀, 0) := by
    unfold PeriodDomainGeometryGeo_idemOp
    simp only [ContinuousLinearMap.star_eq_adjoint]
    exact (hT.add (PeriodDomainGeometryGeo_contDiffAt_adjoint hT)).sub contDiffAt_const
  have hu : IsUnit (PeriodDomainGeometryGeo_idemOp
      (PeriodDomainGeometryGeo_expOp V (0 : MatV) * P₀ *
        PeriodDomainGeometryGeo_expOp V (-(0 : MatV)))) := by
    rw [hT0]; exact PeriodDomainGeometryGeo_isUnit_idemOp hP₀
  exact PeriodDomainGeometryGeo_contDiffAt_comp hT
    (PeriodDomainGeometryGeo_contDiffAt_inverse hI hu)

/-- **Uniform derivative bound.** Near an orthogonal projection `P₀`, the maps
`Y ↦ F(P, Y)` have derivatives at `0` of bounded norm. -/
theorem PeriodDomainGeometryGeo_projF_deriv_bound {P₀ : EV →L[ℂ] EV} (hP₀ : P₀ * P₀ = P₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ P in 𝓝 P₀, ∃ L : MatV →L[ℝ] (EV →L[ℂ] EV),
      HasFDerivAt (fun Y ↦ PeriodDomainGeometryGeo_projF V (P, Y)) L 0 ∧ ‖L‖ ≤ M := by
  have h := PeriodDomainGeometryGeo_contDiffAt_projF (V := V) hP₀
  obtain ⟨F', ⟨u, hu, hF'⟩, hF'c⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mp h
  have hc : ContinuousAt F' (P₀, 0) := hF'c.continuousAt
  refine ⟨‖F' (P₀, 0)‖ + 1, by positivity, ?_⟩
  have hpair : ContinuousAt (fun P : EV →L[ℂ] EV ↦ (P, (0 : MatV))) P₀ :=
    continuousAt_id.prodMk continuousAt_const
  have h1 : ∀ᶠ P in 𝓝 P₀, (P, (0 : MatV)) ∈ u := hpair.eventually_mem hu
  have h2 : ∀ᶠ P in 𝓝 P₀, ‖F' (P, 0)‖ < ‖F' (P₀, 0)‖ + 1 :=
    (ContinuousAt.comp (f := fun P : EV →L[ℂ] EV ↦ (P, (0 : MatV))) hc hpair).norm.eventually (eventually_lt_nhds (lt_add_one _))
  filter_upwards [h1, h2] with P hPu hPn
  refine ⟨(F' (P, 0)).comp (ContinuousLinearMap.inr ℝ (EV →L[ℂ] EV) MatV), ?_, ?_⟩
  · have hin : HasFDerivAt (fun Y : MatV ↦ (P, Y))
        (ContinuousLinearMap.inr ℝ (EV →L[ℂ] EV) MatV) 0 :=
      hasFDerivAt_prodMk_right P 0
    exact (hF' _ hPu).comp (0 : MatV) hin
  · calc ‖(F' (P, 0)).comp (ContinuousLinearMap.inr ℝ (EV →L[ℂ] EV) MatV)‖
        ≤ ‖F' (P, 0)‖ * ‖ContinuousLinearMap.inr ℝ (EV →L[ℂ] EV) MatV‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖F' (P, 0)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_inr_le_one _ _ _
      _ ≤ ‖F' (P₀, 0)‖ + 1 := by rw [mul_one]; exact hPn.le

variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

/-- The chain rule along admissible curves for a function of flags which, on the cell through
`γ t`, agrees with a function of the chart coordinates differentiable at `0`. -/
theorem PeriodDomainGeometryGeo_hasDerivWithinAt_curve' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (Θ : d1b_Flag V → E) (Ψ : MatV → E)
    (hΨ : ∀ Y ∈ d1b_nilCoord Q (d1b_conj (γ t)), Θ (d1b_cell (γ t) Y) = Ψ Y)
    {L : MatV →L[ℝ] E} (hL : HasFDerivAt Ψ L 0) :
    HasDerivWithinAt (fun s ↦ Θ (γ s))
      (L (derivWithin (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s) : MatV))
        (Icc 0 1) t)) (Icc 0 1) t := by
  obtain ⟨hev, h0⟩ := PeriodDomainGeometryGeo_curve_chart hγ ht
  set Y : ℝ → MatV := fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s) : MatV)
  have hY : HasDerivWithinAt Y (derivWithin Y (Icc 0 1) t) (Icc 0 1) t :=
    ((hγ.2.2 t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hL' : HasFDerivAt Ψ L (Y t) := by
    rw [show Y t = 0 from h0]
    exact hL
  have hcomp := hL'.comp_hasDerivWithinAt t hY
  have hmem : ∀ s, Y s ∈ d1b_nilCoord Q (d1b_conj (γ t)) := fun s ↦
    (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s)).2
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with s hs
    simp only [Function.comp_apply]
    rw [← hΨ _ (hmem s), hs]
  · simp only [Function.comp_apply]
    rw [← hΨ _ (hmem t), hev.self_of_nhdsWithin ht]

/-- **Local comparison of the step projections with the speed**, given positivity of the
Griffiths--Schmid norm at the centre. -/
theorem PeriodDomainGeometryGeo_hasDerivWithinAt_proj_of {G₀ : d1b_Flag V}
    (hG₀ : G₀ ∈ d1_PeriodDomain n Q f)
    (hgs : ∀ X : Module.End ℂ (ℂ ⊗[ℚ] V), X ≠ 0 → 0 < d1b_gsNormSq n Q G₀ X) :
    ∃ U ∈ 𝓝 G₀, ∃ M : ℝ, 0 < M ∧ ∀ γ : ℝ → d1b_Flag V, d1b_IsAdmissible n Q f γ →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U → ∀ p : ℤ, ∃ D : EV →L[ℂ] EV,
        HasDerivWithinAt (fun s ↦ d1b_proj (γ s p)) D (Icc 0 1) t ∧
          ‖D‖ ≤ M * d1b_curveSpeed n Q γ t := by
  have h₀ := PeriodDomainGeometryGeo_mem_compactDual hG₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc⟩ := h₀.1.separated
  obtain ⟨l, hl, hlow⟩ := PeriodDomainGeometryGeo_gsNormSq_lower hG₀ hgs
  have hb : ∀ p : ℤ, ∃ M : ℝ, 0 < M ∧ ∀ᶠ P in 𝓝 (d1b_proj (G₀ p)),
      ∃ L : MatV →L[ℝ] (EV →L[ℂ] EV),
        HasFDerivAt (fun Y ↦ PeriodDomainGeometryGeo_projF V (P, Y)) L 0 ∧ ‖L‖ ≤ M :=
    fun p ↦ PeriodDomainGeometryGeo_projF_deriv_bound
      (Submodule.isIdempotentElem_starProjection _).eq
  choose M hM hev using hb
  set U : Set (d1b_Flag V) := {G | (G ∈ d1_PeriodDomain n Q f →
      ∀ X : Module.End ℂ (ℂ ⊗[ℚ] V), l * ‖d1b_endCoord V X‖ ^ 2 ≤ d1b_gsNormSq n Q G X) ∧
    ∀ p ∈ Finset.Icc a c, ∃ L : MatV →L[ℝ] (EV →L[ℂ] EV),
      HasFDerivAt (fun Y ↦ PeriodDomainGeometryGeo_projF V (d1b_proj (G p), Y)) L 0 ∧
        ‖L‖ ≤ M p}
  have hU : U ∈ 𝓝 G₀ := by
    refine hlow.and ?_
    rw [Filter.eventually_all_finset]
    intro p _
    exact (PeriodDomainGeometryGeo_continuous_proj p).continuousAt.eventually (hev p)
  set Mx := ∑ p ∈ Finset.Icc a c, M p + 1
  have hMx : ∀ p ∈ Finset.Icc a c, M p ≤ Mx := fun p hp ↦ by
    have := Finset.single_le_sum (fun q _ ↦ (hM q).le) hp
    simp only [Mx]; linarith
  have hMx0 : 0 < Mx := by
    have := Finset.sum_nonneg fun q (_ : q ∈ Finset.Icc a c) ↦ (hM q).le
    simp only [Mx]; linarith
  refine ⟨U, hU, Mx / Real.sqrt l, div_pos hMx0 (Real.sqrt_pos.mpr hl), ?_⟩
  intro γ hγ t ht htU p
  have hDt := hγ.1 t ht
  have hspeed : 0 ≤ d1b_curveSpeed n Q γ t := Real.sqrt_nonneg _
  by_cases hp : p ∈ Finset.Icc a c
  · obtain ⟨L, hL, hLM⟩ := htU.2 p hp
    obtain ⟨hC, -⟩ := PeriodDomainGeometryGeo_conj_mem hDt
    have hΨ : ∀ Y ∈ d1b_nilCoord Q (d1b_conj (γ t)),
        d1b_proj (d1b_cell (γ t) Y p) = PeriodDomainGeometryGeo_projF V (d1b_proj (γ t p), Y) := by
      rintro Y ⟨X, hX, rfl⟩
      have hnil : IsNilpotent ((d1b_endCoord V).symm (d1b_endCoord V X)) := by
        rw [LinearEquiv.symm_apply_apply]
        exact PeriodDomainGeometryGeo_isNilpotent_of_raises _ hC.1 X hX.2
      exact PeriodDomainGeometryGeo_proj_map_expNil (γ t p) hnil
    have hder := PeriodDomainGeometryGeo_hasDerivWithinAt_curve' hγ ht
      (fun G ↦ d1b_proj (G p)) _ hΨ hL
    refine ⟨_, hder, ?_⟩
    set Y' := derivWithin (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s) : MatV))
      (Icc 0 1) t
    have hlow' := htU.1 hDt ((d1b_endCoord V).symm Y')
    rw [LinearEquiv.apply_symm_apply] at hlow'
    have hsp : d1b_curveSpeed n Q γ t =
        Real.sqrt (d1b_gsNormSq n Q (γ t) ((d1b_endCoord V).symm Y')) := rfl
    have hY' : Real.sqrt l * ‖Y'‖ ≤ d1b_curveSpeed n Q γ t := by
      rw [hsp, ← Real.sqrt_sq (norm_nonneg Y'), ← Real.sqrt_mul hl.le]
      exact Real.sqrt_le_sqrt hlow'
    have hsl := Real.sqrt_pos.mpr hl
    calc ‖L Y'‖ ≤ ‖L‖ * ‖Y'‖ := L.le_opNorm Y'
      _ ≤ Mx * ‖Y'‖ := by gcongr; exact hLM.trans (hMx p hp)
      _ = Mx / Real.sqrt l * (Real.sqrt l * ‖Y'‖) := by field_simp
      _ ≤ Mx / Real.sqrt l * d1b_curveSpeed n Q γ t := by gcongr
  · refine ⟨0, ?_, by simp only [norm_zero]; positivity⟩
    have hconst : ∀ s ∈ Icc (0 : ℝ) 1, d1b_proj (γ s p) = d1b_proj (G₀ p) := by
      intro s hs
      have hs' := PeriodDomainGeometryGeo_mem_compactDual (hγ.1 s hs)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · rw [PeriodDomainGeometryGeo_eq_top_of_le h₀ hs' ha hp.le,
          PeriodDomainGeometryGeo_eq_top_of_le h₀ h₀ ha hp.le]
      · rw [PeriodDomainGeometryGeo_eq_bot_of_le h₀ hs' hc hp.le,
          PeriodDomainGeometryGeo_eq_bot_of_le h₀ h₀ hc hp.le]
    exact (hasDerivWithinAt_const t (Icc 0 1) (d1b_proj (G₀ p))).congr hconst (hconst t ht)

end HodgeLean.Foundations.Program
