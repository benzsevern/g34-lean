module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoBorel
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoCont
public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstNorm

@[expose] public section

/-!
# The Hodge norm along curves

Along an admissible curve `γ` the Hodge norm of a fixed vector satisfies
`|d/dt K_{γ t}(x)| ≤ C ‖γ'(t)‖ K_{γ t}(x)` with a constant `C` depending only on the period
domain, and the speed `‖γ'‖` is integrable (`PeriodDomainGeometryGeoCont`). Integrating `d/dt log K_{γ t}(x) ≤ C ‖γ'(t)‖` gives
`K_{γ 1}(x) ≤ exp(C L(γ)) K_{γ 0}(x)`, and taking the infimum over curves,
`K_{G₂}(x) ≤ exp(C r) K_{G₁}(x)` whenever `d(G₁, G₂) ≤ r`.
-/

noncomputable section

open Module Set Filter Topology MeasureTheory
open scoped TensorProduct ENNReal

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

/-- The speed of an admissible curve is integrable, being continuous on `[0, 1]`
(`PeriodDomainGeometryGeo_continuousOn_curveSpeed`). -/
theorem PeriodDomainGeometryGeo_integrableOn_curveSpeed {γ : ℝ → d1b_Flag V}
    (hγ : d1b_IsAdmissible n Q f γ) : IntegrableOn (d1b_curveSpeed n Q γ) (Icc 0 1) :=
  PeriodDomainGeometryGeo_integrableOn_curveSpeed' hγ

/-- **The logarithmic derivative of the Hodge norm is bounded by the speed.** In the chart at
`γ t` the curve is `exp(Y(s)) γ t`, and `d/ds K_{exp(Y(s)) γ t}(x)` at `s = t` is a real bilinear
expression in `Y'(t)` and `x`; by `G_ℝ`-invariance of the Hodge norm and of the
Griffiths--Schmid metric and transitivity of `G_ℝ` on `D`, its ratio to `‖Y'(t)‖ K_{γ t}(x)` is
bounded by its value at one base point, a finite-dimensional bound.
Source: Schmid, Invent. Math. 22 (1973), Lemma 4.5; Borel, J. Differential Geom. 6 (1972), §3. -/
theorem PeriodDomainGeometryGeo_hasDerivWithinAt_hodgeNormSq :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ → d1b_Flag V, d1b_IsAdmissible n Q f γ → ∀ x : ℂ ⊗[ℚ] V,
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ,
        HasDerivWithinAt (fun s ↦ d1b_hodgeNormSq n Q (γ s) x) d (Icc 0 1) t ∧
          |d| ≤ C * d1b_curveSpeed n Q γ t * d1b_hodgeNormSq n Q (γ t) x := by
  obtain ⟨C, hC, hbound⟩ := PeriodDomainGeometryAst_realLift_bound n Q f
  refine ⟨C, hC, fun γ hγ x t ht ↦ ⟨_,
    PeriodDomainGeometryAst_hodgeNormSq_deriv hγ x ht, ?_⟩⟩
  exact hbound (γ t) (hγ.1 t ht) (PeriodDomainGeometryAst_velocity Q γ t)
    (PeriodDomainGeometryAst_velocity_mem hγ ht) x

theorem PeriodDomainGeometryGeo_curveSpeed_nonneg (γ : ℝ → d1b_Flag V) (t : ℝ) :
    0 ≤ d1b_curveSpeed n Q γ t :=
  Real.sqrt_nonneg _

/-- Along one admissible curve, `K_{γ 1}(x) ≤ exp(C L(γ)) K_{γ 0}(x)`. -/
theorem PeriodDomainGeometryGeo_hodgeNormSq_le_exp_length {C : ℝ}
    (hC : ∀ γ : ℝ → d1b_Flag V, d1b_IsAdmissible n Q f γ → ∀ x : ℂ ⊗[ℚ] V,
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ,
        HasDerivWithinAt (fun s ↦ d1b_hodgeNormSq n Q (γ s) x) d (Icc 0 1) t ∧
          |d| ≤ C * d1b_curveSpeed n Q γ t * d1b_hodgeNormSq n Q (γ t) x)
    {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ) (x : ℂ ⊗[ℚ] V) :
    d1b_hodgeNormSq n Q (γ 1) x ≤
      Real.exp (C * ∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ t) * d1b_hodgeNormSq n Q (γ 0) x := by
  by_cases hx : x = 0
  · subst hx
    simp [d1b_hodgeNormSq, d1b_hodgeForm]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < d1b_hodgeNormSq n Q (γ t) x := fun t ht ↦
    PeriodDomainGeometryGeo_hodgeNormSq_pos n Q f (hγ.1 t ht) hx
  choose! d hd hdb using hC γ hγ x
  set K : ℝ → ℝ := fun s ↦ d1b_hodgeNormSq n Q (γ s) x with hK
  have hcont : ContinuousOn (fun s ↦ Real.log (K s)) (Icc 0 1) := by
    refine ContinuousOn.log (fun t ht ↦ (hd t ht).continuousWithinAt) fun t ht ↦ (hpos t ht).ne'
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Real.log (K s)) (d t / K t) (Ioi t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have h1 : HasDerivAt K (d t) t := (hd t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (h1.log (hpos t ht').ne').hasDerivWithinAt
  have hint : IntegrableOn (fun t ↦ C * d1b_curveSpeed n Q γ t) (Icc 0 1) :=
    (PeriodDomainGeometryGeo_integrableOn_curveSpeed n Q f hγ).const_mul C
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1, d t / K t ≤ C * d1b_curveSpeed n Q γ t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [div_le_iff₀ (hpos t ht')]
    exact (le_abs_self _).trans (hdb t ht')
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hcont hderiv
    hint hle
  rw [intervalIntegral.integral_const_mul] at h
  have h0 := hpos 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := hpos 1 (right_mem_Icc.mpr zero_le_one)
  have h2 : Real.log (K 1) ≤ C * (∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ t) + Real.log (K 0) := by
    linarith
  calc K 1 = Real.exp (Real.log (K 1)) := (Real.exp_log h1).symm
    _ ≤ Real.exp (C * (∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ t) + Real.log (K 0)) :=
        Real.exp_le_exp.mpr h2
    _ = _ := by rw [Real.exp_add, Real.exp_log h0]

/-- `K_{G₂}(x) ≤ exp(C r) K_{G₁}(x)` whenever `d(G₁, G₂) ≤ r`, from the derivative bound and the
integrability of the speed. -/
theorem PeriodDomainGeometryGeo_hodgeNormSq_le_exp_dist :
    ∃ C : ℝ, 0 < C ∧ ∀ G₁ G₂ : d1b_Flag V, G₁ ∈ d1_PeriodDomain n Q f →
      G₂ ∈ d1_PeriodDomain n Q f → ∀ r : ℝ, 0 ≤ r →
      d1b_dist n Q f G₁ G₂ ≤ ENNReal.ofReal r → ∀ x : ℂ ⊗[ℚ] V,
        d1b_hodgeNormSq n Q G₂ x ≤ Real.exp (C * r) * d1b_hodgeNormSq n Q G₁ x := by
  obtain ⟨C, hC0, hC⟩ := PeriodDomainGeometryGeo_hasDerivWithinAt_hodgeNormSq n Q f
  refine ⟨C, hC0, fun G₁ G₂ hG₁ hG₂ r hr hdist x ↦ ?_⟩
  have hK1 := PeriodDomainGeometryGeo_hodgeNormSq_nonneg hG₁ x
  -- for every `ε > 0` the bound holds with `r + ε`
  have hε : ∀ ε : ℝ, 0 < ε →
      d1b_hodgeNormSq n Q G₂ x ≤ Real.exp (C * (r + ε)) * d1b_hodgeNormSq n Q G₁ x := by
    intro ε hε
    have hlt : d1b_dist n Q f G₁ G₂ < ENNReal.ofReal (r + ε) :=
      hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    simp only [d1b_dist, iInf_lt_iff] at hlt
    obtain ⟨γ, ⟨hγ, h0, h1⟩, hL⟩ := hlt
    have hL' : (∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ t) < r + ε :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hL
    have h := PeriodDomainGeometryGeo_hodgeNormSq_le_exp_length n Q f hC hγ x
    rw [h0, h1] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hK1)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL'.le hC0.le)
  have hlim : Tendsto (fun ε : ℝ ↦ Real.exp (C * (r + ε)) * d1b_hodgeNormSq n Q G₁ x)
      (𝓝[>] 0) (𝓝 (Real.exp (C * r) * d1b_hodgeNormSq n Q G₁ x)) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.exp (C * (r + ε)) * d1b_hodgeNormSq n Q G₁ x) := by
      fun_prop
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε' ↦ hε ε hε')

end HodgeLean.Foundations.Program
