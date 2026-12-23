module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBorPeriod
public import HodgeLean.Foundations.Program.PeriodDomainGeometryDefs

@[expose] public section

/-!
# The fixed-fibre period map

Polarized filtrations transport along rational isometries between different spaces, and the
fixed-fibre period map `d1b_vhsPeriodMap` agrees with E1's lifted period map on `ℍ`.
-/

noncomputable section

open Module Set Manifold
open scoped TensorProduct UpperHalfPlane ContDiff

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Transfer

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']

/-- A rational isomorphism commutes with the complex conjugations on stepwise images. -/
theorem PeriodDomainGeometryGeo_map_sigma (e : V ≃ₗ[ℚ] V') (P : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    (P.map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap).map (sigmaQ V') =
      (P.map (sigmaQ V)).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨sigmaQ V y, ⟨y, hy, rfl⟩, e1bor_baseChange_sigma e.toLinearMap y⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (e1bor_baseChange_sigma e.toLinearMap y).symm⟩

/-- A polarized filtration transports along a rational isometry. -/
theorem PeriodDomainGeometryGeo_polarized_map (e : V ≃ₗ[ℚ] V')
    {Q : LinearMap.BilinForm ℚ V} {Q' : LinearMap.BilinForm ℚ V'}
    (he : ∀ x y, Q' (e x) (e y) = Q x y) {n : ℤ} {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hG : d1_IsPolarizedFiltration n Q G) :
    d1_IsPolarizedFiltration n Q'
      (fun p ↦ (G p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap) := by
  set g := LinearEquiv.baseChange ℚ ℂ _ _ e
  have hiso : ∀ x y, Q'.baseChange ℂ (g x) (g y) = Q.baseChange ℂ x y :=
    e1bor_baseChange_isometry e.toLinearMap he
  have hsig : ∀ x, g (sigmaQ V x) = sigmaQ V' (g x) := e1bor_baseChange_sigma e.toLinearMap
  have hpiece (pq : ℤ × ℤ) :
      d1_hodgePiece n (fun p ↦ (G p).map g.toLinearMap) pq =
        (d1_hodgePiece n G pq).map g.toLinearMap := by
    unfold d1_hodgePiece
    split_ifs
    · rw [PeriodDomainGeometryGeo_map_sigma, Submodule.map_inf _ g.injective]
    · rw [Submodule.map_bot]
  obtain ⟨⟨hanti, ⟨a, ha⟩, ⟨c, hc⟩, hcompl⟩, hnd, hsymm, hR1, hR2⟩ := hG
  refine ⟨⟨fun _ _ hpq ↦ Submodule.map_mono (hanti hpq), ⟨a, ?_⟩, ⟨c, ?_⟩, fun p ↦ ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · simp only [ha, Submodule.map_top, LinearEquiv.range]
  · simp only [hc, Submodule.map_bot]
  · change IsCompl ((G p).map g.toLinearMap)
      (((G (n - p + 1)).map g.toLinearMap).map (sigmaQ V'))
    rw [PeriodDomainGeometryGeo_map_sigma]
    exact Submodule.isCompl_map g (hcompl p)
  · have hQ' : Q' = LinearMap.BilinForm.congr e Q := by
      ext x y
      rw [LinearMap.BilinForm.congr_apply, ← he, e.apply_symm_apply, e.apply_symm_apply]
    rw [hQ']
    exact (LinearMap.BilinForm.nondegenerate_congr_iff e).mpr hnd
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he, he]
    exact hsymm x y
  · rintro p _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hiso x y).trans (hR1 p x hx y hy)
  · intro p q hpq x hx hx0
    rw [hpiece] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    have hx0' : x ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    have hi := hiso x (sigmaQ V x)
    rw [hsig x] at hi
    change 0 < (Iexp (p - q) * Q'.baseChange ℂ (g x) (sigmaQ V' (g x))).re
    rw [hi]
    exact hR2 p q hpq x hx hx0'

end Transfer

section VHS

variable (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

/-- On `ℍ`, the fixed-fibre period map is E1's lifted period map. -/
theorem PeriodDomainGeometryGeo_vhsPeriodMap_coe (z : ℍ) :
    d1b_vhsPeriodMap W z₀ (z : ℂ) = e1_periodMap W z₀ z := by
  unfold d1b_vhsPeriodMap
  exact dite_eq_left_of_eq_true (eq_true (show 0 < (z : ℂ).im from z.im_pos))

theorem PeriodDomainGeometryGeo_vhsPeriodMap_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    d1b_vhsPeriodMap W z₀ z = e1_periodMap W z₀ (UpperHalfPlane.ofComplex z) := by
  rw [← PeriodDomainGeometryGeo_vhsPeriodMap_coe, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

end VHS

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program

section VHS2

variable (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

/-- The dimension of each step of the lifted period map is locally constant on `ℍ`. -/
theorem PeriodDomainGeometryGeo_isLocallyConstant_finrank (p : ℤ) :
    IsLocallyConstant (fun z : ℍ ↦ finrank ℂ (e1_periodMap W z₀ z p)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z₁
  obtain ⟨U, hU, h₁, -, r, σ, -, hspan⟩ :=
    e1bor_periodMap_holomorphicFamily W z₀ p z₁ (mem_univ _)
  filter_upwards [hU.mem_nhds h₁] with z hz
  have e1 : e1_periodMap W z₀ z p = _ := (hspan z hz).2.symm
  have e2 : e1_periodMap W z₀ z₁ p = _ := (hspan z₁ h₁).2.symm
  rw [e1, e2, finrank_span_eq_card (hspan z hz).1,
    finrank_span_eq_card (hspan z₁ h₁).1]

/-- Each step of the lifted period map has the dimension of the reference Hodge filtration. -/
theorem PeriodDomainGeometryGeo_finrank_periodMap (z : ℍ) (p : ℤ) :
    finrank ℂ (e1_periodMap W z₀ z p) = d1_hodgeNumbers W (e1_cover z₀) p := by
  rw [(PeriodDomainGeometryGeo_isLocallyConstant_finrank W z₀ p).apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ z) (mem_univ z₀), e1_periodMap, LinearEquiv.finrank_map_eq]
  rfl

theorem PeriodDomainGeometryGeo_vhsPeriodMap_holomorphic (p : ℤ) :
    d1_IsHolomorphicFamilyOn ℂ (fun z ↦ d1b_vhsPeriodMap W z₀ z p) {z | 0 < z.im} := by
  intro b₁ hb₁
  obtain ⟨U, hU, h₁, -, r, σ, hσ, hspan⟩ := e1bor_periodMap_holomorphicFamily W z₀ p
    (UpperHalfPlane.ofComplex b₁) (mem_univ _)
  refine ⟨((↑) : ℍ → ℂ) '' U, UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU,
    ⟨_, h₁, by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb₁]⟩, ?_, r,
    fun i ↦ σ i ∘ UpperHalfPlane.ofComplex, fun i ↦ ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.im_pos
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin (finrank ℂ (W.L.cFiber (e1_cover z₀))) → ℂ) ω
        (d1_coord _ ∘ σ i) (UpperHalfPlane.ofComplex (w : ℂ)) := by
      rw [UpperHalfPlane.ofComplex_apply]
      exact (hσ i).contMDiffAt (hU.mem_nhds hw)
    exact (h1.comp _ (UpperHalfPlane.contMDiffAt_ofComplex w.im_pos)).contMDiffWithinAt
  · rintro _ ⟨w, hw, rfl⟩
    have := hspan w hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
    rw [this.2, PeriodDomainGeometryGeo_vhsPeriodMap_coe]
    exact ⟨this.1, rfl⟩

end VHS2

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program

section CoverChart

open Complex Function.Periodic Metric Real

/-- The local logarithm inverting `z ↦ e^{2πiz}` near `b`.
Source: Ahlfors, *Complex Analysis*, ch. 3, §4.3 (branches of the logarithm). -/
def PeriodDomainGeometryGeo_logChart (b y : ℂ) : ℂ :=
  b + Complex.log (y * (qParam 1 b)⁻¹) / (2 * π * I)

example : ℂ := PeriodDomainGeometryGeo_logChart 0 1

theorem PeriodDomainGeometryGeo_qParam_mul_inv (b z : ℂ) :
    qParam 1 z * (qParam 1 b)⁻¹ = exp (2 * π * I * (z - b)) := by
  simp only [qParam, ofReal_one, div_one]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  ring_nf

theorem PeriodDomainGeometryGeo_im_bound {b z : ℂ} (h : ‖z - b‖ < 1 / 2) :
    -π < (2 * π * I * (z - b)).im ∧ (2 * π * I * (z - b)).im < π := by
  have hre : |(z - b).re| < 1 / 2 := lt_of_le_of_lt (abs_re_le_norm _) h
  have him : (2 * π * I * (z - b)).im = 2 * π * (z - b).re := by
    simp [mul_comm, mul_left_comm]
  rw [him]
  have hπ := Real.pi_pos
  rw [abs_lt] at hre
  constructor <;> nlinarith

theorem PeriodDomainGeometryGeo_logChart_qParam {b z : ℂ} (h : ‖z - b‖ < 1 / 2) :
    PeriodDomainGeometryGeo_logChart b (qParam 1 z) = z := by
  obtain ⟨h1, h2⟩ := PeriodDomainGeometryGeo_im_bound h
  rw [PeriodDomainGeometryGeo_logChart, PeriodDomainGeometryGeo_qParam_mul_inv,
    log_exp h1 h2.le]
  have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring

theorem PeriodDomainGeometryGeo_mem_slitPlane {b z : ℂ} (h : ‖z - b‖ < 1 / 2) :
    qParam 1 z * (qParam 1 b)⁻¹ ∈ slitPlane := by
  obtain ⟨h1, h2⟩ := PeriodDomainGeometryGeo_im_bound h
  rw [PeriodDomainGeometryGeo_qParam_mul_inv, exp_mem_slitPlane, ne_eq,
    (toIocMod_eq_self Real.two_pi_pos).mpr ⟨h1, by linarith⟩]
  exact h2.ne

theorem PeriodDomainGeometryGeo_qParam_logChart (b : ℂ) {y : ℂ} (hy : y ≠ 0) :
    qParam 1 (PeriodDomainGeometryGeo_logChart b y) = y := by
  have hq : qParam 1 b ≠ 0 := qParam_ne_zero _
  have hc : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : qParam 1 (PeriodDomainGeometryGeo_logChart b y) =
      qParam 1 b * exp (Complex.log (y * (qParam 1 b)⁻¹)) := by
    simp only [qParam, ofReal_one, div_one, PeriodDomainGeometryGeo_logChart]
    rw [← Complex.exp_add]
    congr 1
    field_simp
  rw [this, exp_log (mul_ne_zero hy (inv_ne_zero hq))]
  field_simp

theorem PeriodDomainGeometryGeo_analyticAt_logChart (b : ℂ) {y : ℂ}
    (h : y * (qParam 1 b)⁻¹ ∈ slitPlane) : AnalyticAt ℂ (PeriodDomainGeometryGeo_logChart b) y := by
  have h1 : AnalyticAt ℂ (fun w ↦ w * (qParam 1 b)⁻¹) y := analyticAt_id.mul analyticAt_const
  have h2 : AnalyticAt ℂ (fun w ↦ Complex.log (w * (qParam 1 b)⁻¹)) y :=
    AnalyticAt.comp (g := Complex.log) (f := fun w ↦ w * (qParam 1 b)⁻¹) (x := y)
      (analyticAt_clog h) h1
  have hc : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact analyticAt_const.add (h2.div analyticAt_const hc)

theorem PeriodDomainGeometryGeo_cover_ofComplex {z : ℂ} (hz : 0 < z.im) :
    ((e1_cover (UpperHalfPlane.ofComplex z) : e1_punctured) : ℂ) = qParam 1 z := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  rfl

/-- The chart of `Δ*` around `e^{2πib}` on which `PeriodDomainGeometryGeo_logChart b` inverts
the covering map, with values in the disc of radius `ε` around `b`.
Source: Hatcher, *Algebraic Topology*, §1.3 (evenly covered neighbourhoods). -/
def PeriodDomainGeometryGeo_chartSet (b : ℂ) (ε : ℝ) : Set e1_punctured :=
  {x | (x : ℂ) * (qParam 1 b)⁻¹ ∈ slitPlane ∧
    PeriodDomainGeometryGeo_logChart b x ∈ ball b ε}

example : Set e1_punctured := PeriodDomainGeometryGeo_chartSet 0 1

theorem PeriodDomainGeometryGeo_isOpen_chartSet (b : ℂ) (ε : ℝ) :
    IsOpen (PeriodDomainGeometryGeo_chartSet b ε) := by
  have hS : IsOpen ((fun y : ℂ ↦ y * (qParam 1 b)⁻¹) ⁻¹' slitPlane ∩
      PeriodDomainGeometryGeo_logChart b ⁻¹' ball b ε) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ ?_ isOpen_ball
    · intro y hy
      exact (PeriodDomainGeometryGeo_analyticAt_logChart b hy).continuousAt.continuousWithinAt
    · exact isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
  exact hS.preimage continuous_subtype_val

variable {b : ℂ} {ε : ℝ}

theorem PeriodDomainGeometryGeo_mem_punctured {z : ℂ} (hz : 0 < z.im) :
    qParam 1 z ∈ e1_punctured :=
  e1_qParam_mem ⟨z, hz⟩

theorem PeriodDomainGeometryGeo_mem_chartSet (hε : ε ≤ 1 / 2) {z : ℂ} (hz : 0 < z.im)
    (hzb : z ∈ ball b ε) :
    (⟨qParam 1 z, PeriodDomainGeometryGeo_mem_punctured hz⟩ : e1_punctured) ∈
      PeriodDomainGeometryGeo_chartSet b ε := by
  have h : ‖z - b‖ < 1 / 2 := lt_of_lt_of_le (mem_ball_iff_norm.mp hzb) hε
  refine ⟨PeriodDomainGeometryGeo_mem_slitPlane h, ?_⟩
  show PeriodDomainGeometryGeo_logChart b (qParam 1 z) ∈ ball b ε
  rw [PeriodDomainGeometryGeo_logChart_qParam h]
  exact hzb

theorem PeriodDomainGeometryGeo_qParam_logChart_chart {x : e1_punctured} :
    qParam 1 (PeriodDomainGeometryGeo_logChart b x) = x :=
  PeriodDomainGeometryGeo_qParam_logChart b (norm_pos_iff.mp x.2.1)

/-- The chart set is homeomorphic to the disc.
Source: Hatcher, *Algebraic Topology*, §1.3 (evenly covered neighbourhoods). -/
def PeriodDomainGeometryGeo_chartHomeomorph (hε : ε ≤ 1 / 2) (hup : ∀ z ∈ ball b ε, 0 < z.im) :
    ball b ε ≃ₜ PeriodDomainGeometryGeo_chartSet b ε where
  toFun z := ⟨⟨qParam 1 z, PeriodDomainGeometryGeo_mem_punctured (hup z z.2)⟩,
    PeriodDomainGeometryGeo_mem_chartSet hε (hup z z.2) z.2⟩
  invFun x := ⟨PeriodDomainGeometryGeo_logChart b x, x.2.2⟩
  left_inv z := Subtype.ext
    (PeriodDomainGeometryGeo_logChart_qParam (lt_of_lt_of_le (mem_ball_iff_norm.mp z.2) hε))
  right_inv x := Subtype.ext (Subtype.ext PeriodDomainGeometryGeo_qParam_logChart_chart)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold qParam
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hc : Continuous fun x : PeriodDomainGeometryGeo_chartSet b ε ↦ ((x : e1_punctured) : ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ContinuousAt.comp (g := PeriodDomainGeometryGeo_logChart b)
      (f := fun x : PeriodDomainGeometryGeo_chartSet b ε ↦ ((x : e1_punctured) : ℂ))
      (PeriodDomainGeometryGeo_analyticAt_logChart b x.2.1).continuousAt hc.continuousAt

example {b : ℂ} {ε : ℝ} (hε : ε ≤ 1 / 2) (hup : ∀ z ∈ ball b ε, 0 < z.im) :
    ball b ε ≃ₜ PeriodDomainGeometryGeo_chartSet b ε := PeriodDomainGeometryGeo_chartHomeomorph hε hup

theorem PeriodDomainGeometryGeo_isSimplyConnected_chartSet (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hup : ∀ z ∈ ball b ε, 0 < z.im) :
    IsSimplyConnected (PeriodDomainGeometryGeo_chartSet b ε) := by
  have : ContractibleSpace (ball b ε) := contractibleSpace_ball hε0
  exact (PeriodDomainGeometryGeo_chartHomeomorph hε hup).toHomotopyEquiv.simplyConnectedSpace_iff.mp
    inferInstance

end CoverChart

section Horizontal

open Complex Function.Periodic Metric Topology

variable (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

theorem PeriodDomainGeometryGeo_transport_refl {b : e1_punctured} (x : W.L.fiber b) :
    W.L.transport (Path.Homotopic.Quotient.mk (Path.refl b)) x = x := by
  change (W.L.functor.map (CategoryTheory.CategoryStruct.id (FundamentalGroupoid.mk b))) x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem PeriodDomainGeometryGeo_flatTransport_self (U : Set e1_punctured)
    (hU : IsSimplyConnected U) (b : U) (x : W.L.cFiber b) :
    W.L.flatTransport U hU b b x = x := by
  have hc : d1_LocalSystem.classIn U hU b b = Path.Homotopic.Quotient.mk (Path.refl (b : e1_punctured)) := by
    have := hU.simplyConnectedSpace
    unfold d1_LocalSystem.classIn
    apply Quotient.sound
    exact (SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath b b)
      (Path.refl b)).map ⟨Subtype.val, continuous_subtype_val⟩
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    simp only [d1_LocalSystem.flatTransport, LinearEquiv.baseChange_tmul, hc,
      PeriodDomainGeometryGeo_transport_refl]
  | add x y hx hy => rw [map_add, hx, hy]

theorem PeriodDomainGeometryGeo_flatTransport_self_symm (U : Set e1_punctured)
    (hU : IsSimplyConnected U) (b : U) (x : W.L.cFiber b) :
    (W.L.flatTransport U hU b b).symm x = x := by
  have := PeriodDomainGeometryGeo_flatTransport_self W U hU b ((W.L.flatTransport U hU b b).symm x)
  rwa [LinearEquiv.apply_symm_apply, eq_comm] at this

/-- The chain rule for flat derivatives through a linear isomorphism. -/
theorem PeriodDomainGeometryGeo_flatDeriv_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {H H' : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    [AddCommGroup H'] [Module ℂ H'] [Module.Finite ℂ H'] (A : H' ≃ₗ[ℂ] H) (σ : ℂ → H)
    (F : M → H') (E : ℂ → M) (b : ℂ) (hev : σ =ᶠ[𝓝 b] (A ∘ F ∘ E))
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin (finrank ℂ H') → ℂ) (d1_coord H' ∘ F) (E b))
    (hE : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E b) (v : ℂ) :
    d1_flatDeriv ℂ σ b v = A (d1_flatDeriv ℂ F (E b) (mfderiv 𝓘(ℂ) 𝓘(ℂ) E b v)) := by
  set Lc : (Fin (finrank ℂ H') → ℂ) →L[ℂ] (Fin (finrank ℂ H) → ℂ) :=
    LinearMap.toContinuousLinearMap
      ((d1_coord H).toLinearMap ∘ₗ A.toLinearMap ∘ₗ (d1_coord H').symm.toLinearMap)
  have hev' : (d1_coord H ∘ σ) =ᶠ[𝓝 b] (Lc ∘ ((d1_coord H' ∘ F) ∘ E)) := by
    filter_upwards [hev] with z hz
    simp only [Function.comp_apply, hz, Lc, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hFE := hF.comp b hE
  unfold d1_flatDeriv
  rw [hev'.mfderiv_eq, mfderiv_comp b Lc.mdifferentiableAt hFE, Lc.mfderiv_eq,
    mfderiv_comp b hF hE]
  change (d1_coord H).symm (Lc (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (finrank ℂ H') → ℂ) (d1_coord H' ∘ F) (E b)
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) E b v))) = _
  simp only [Lc, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (d1_coord H).symm_apply_apply _

/-- The covering map read from `ℂ`.
Source: Hatcher, *Algebraic Topology*, §1.3 (the universal cover of the punctured disc). -/
def PeriodDomainGeometryGeo_coverC (z : ℂ) : e1_punctured := e1_cover (UpperHalfPlane.ofComplex z)

example : e1_punctured := PeriodDomainGeometryGeo_coverC Complex.I

theorem PeriodDomainGeometryGeo_coverC_eq {z : ℂ} (hz : 0 < z.im) :
    PeriodDomainGeometryGeo_coverC z = ⟨qParam 1 z, PeriodDomainGeometryGeo_mem_punctured hz⟩ :=
  Subtype.ext (PeriodDomainGeometryGeo_cover_ofComplex hz)

theorem PeriodDomainGeometryGeo_mdifferentiableAt_coverC {z : ℂ} (hz : 0 < z.im) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) PeriodDomainGeometryGeo_coverC z :=
  ((e1bor_contMDiff_cover.contMDiffAt).comp z
    (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hz)).mdifferentiableAt (by simp)

/-- **Griffiths transversality for the fixed-fibre period map.** -/
theorem PeriodDomainGeometryGeo_vhsPeriodMap_horizontal :
    d1_IsHorizontalOn ℂ (d1b_vhsPeriodMap W z₀) {z | 0 < z.im} := by
  intro W' hW' hWU p σ hσ hσF b hb v
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hW' b hb
  set ε := min ε₁ (1 / 2) with hεdef
  have hε0 : 0 < ε := lt_min hε₁ (by norm_num)
  have hε : ε ≤ 1 / 2 := min_le_right _ _
  have hballW : ball b ε ⊆ W' := (ball_subset_ball (min_le_left _ _)).trans hball₁
  have hup : ∀ z ∈ ball b ε, 0 < z.im := fun z hz ↦ hWU (hballW hz)
  have hbim : 0 < b.im := hWU hb
  set U := PeriodDomainGeometryGeo_chartSet b ε
  have hU : IsSimplyConnected U := PeriodDomainGeometryGeo_isSimplyConnected_chartSet hε0 hε hup
  have hUo : IsOpen U := PeriodDomainGeometryGeo_isOpen_chartSet b ε
  have hmemU : ∀ z ∈ ball b ε, PeriodDomainGeometryGeo_coverC z ∈ U := fun z hz ↦ by
    rw [PeriodDomainGeometryGeo_coverC_eq (hup z hz)]
    exact PeriodDomainGeometryGeo_mem_chartSet hε (hup z hz) hz
  have hlog : ∀ z ∈ ball b ε,
      PeriodDomainGeometryGeo_logChart b (PeriodDomainGeometryGeo_coverC z) = z := fun z hz ↦ by
    rw [PeriodDomainGeometryGeo_coverC_eq (hup z hz)]
    exact PeriodDomainGeometryGeo_logChart_qParam
      (lt_of_lt_of_le (mem_ball_iff_norm.mp hz) hε)
  set w := UpperHalfPlane.ofComplex b
  have hb₁ : e1_cover w ∈ U := hmemU b (mem_ball_self hε0)
  set b₁ : U := ⟨e1_cover w, hb₁⟩
  set A := LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport W z₀ w)
  classical
  let s : ∀ x : e1_punctured, W.L.cFiber x := fun x ↦
    if hx : x ∈ U then (W.L.flatTransport U hU ⟨x, hx⟩ b₁).symm
      (A.symm (σ (PeriodDomainGeometryGeo_logChart b x))) else 0
  have hflat : ∀ x (hx : x ∈ U), W.L.flatCoord U hU b₁ s x =
      A.symm (σ (PeriodDomainGeometryGeo_logChart b x)) := by
    intro x hx
    simp only [d1_LocalSystem.flatCoord, s, hx, ↓reduceDIte, LinearEquiv.apply_symm_apply]
  -- coordinates
  set cH := d1_coord (W.L.cFiber (e1_cover z₀))
  set cH' := d1_coord (W.L.cFiber (e1_cover w))
  set Lc : (Fin (finrank ℂ (W.L.cFiber (e1_cover w))) → ℂ) →L[ℂ]
      (Fin (finrank ℂ (W.L.cFiber (e1_cover z₀))) → ℂ) :=
    LinearMap.toContinuousLinearMap (cH.toLinearMap ∘ₗ A.toLinearMap ∘ₗ cH'.symm.toLinearMap)
  set Lc' : (Fin (finrank ℂ (W.L.cFiber (e1_cover z₀))) → ℂ) →L[ℂ]
      (Fin (finrank ℂ (W.L.cFiber (e1_cover w))) → ℂ) :=
    LinearMap.toContinuousLinearMap (cH'.toLinearMap ∘ₗ A.symm.toLinearMap ∘ₗ cH.symm.toLinearMap)
  -- holomorphy of the section
  have hσat : ∀ z ∈ ball b ε, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin (finrank ℂ (W.L.cFiber (e1_cover z₀))) → ℂ)
      ω (cH ∘ σ) z := fun z hz ↦ (hσ z (hballW hz)).contMDiffAt (hW'.mem_nhds (hballW hz))
  have hhol : W.L.IsHolomorphicSectionOn ℂ U hU b₁ s := by
    show ContMDiffOn _ _ _ (cH' ∘ W.L.flatCoord U hU b₁ s) U
    intro x hx
    have hxz : PeriodDomainGeometryGeo_logChart b x ∈ ball b ε := hx.2
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun y : e1_punctured ↦ PeriodDomainGeometryGeo_logChart b y) x :=
      ((PeriodDomainGeometryGeo_analyticAt_logChart b hx.1).contDiffAt.contMDiffAt).comp x
        contMDiff_subtype_val.contMDiffAt
    have h2 := (Lc'.contMDiff.contMDiffAt.comp _ (hσat _ hxz)).comp x h1
    refine (h2.contMDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hx)] with y hy
      simp only [Function.comp_apply, hflat y hy, Lc', LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    · simp only [Function.comp_apply, hflat x hx, Lc', LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  -- the section lies in `F^p`
  have hmem : ∀ x : U, s x ∈ W.F p x := by
    rintro ⟨x, hx⟩
    have hz := hx.2
    generalize hzdef : PeriodDomainGeometryGeo_logChart b x = z at hz
    have hxe : x = PeriodDomainGeometryGeo_coverC z := by
      apply Subtype.ext
      show (x : ℂ) = ((e1_cover (UpperHalfPlane.ofComplex z) : e1_punctured) : ℂ)
      rw [PeriodDomainGeometryGeo_cover_ofComplex (hup z hz), ← hzdef]
      exact PeriodDomainGeometryGeo_qParam_logChart_chart.symm
    subst hxe
    have hσz := hσF z (hballW hz)
    rw [PeriodDomainGeometryGeo_vhsPeriodMap_of_im_pos W z₀ (hup z hz)] at hσz
    obtain ⟨y, hy, hσy⟩ := hσz
    -- a path from `z` to `b` over `U`
    let γ : Path (UpperHalfPlane.ofComplex z) w :=
      { toFun := fun t ↦ ⟨z + (t : ℝ) * (b - z), hup _ (by
          have := (convex_ball b ε).add_smul_sub_mem hz (mem_ball_self hε0) t.2
          simpa [smul_eq_mul] using this)⟩
        continuous_toFun := by
          refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_
          simp only [Function.comp_def]
          fun_prop
        source' := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hup z hz)]
          apply UpperHalfPlane.ext
          simp
        target' := by
          apply UpperHalfPlane.ext
          simp [w, UpperHalfPlane.ofComplex_apply_of_im_pos hbim] }
    have hγ : ∀ t, e1_cover (γ t) ∈ U := by
      intro t
      have hmem' : z + (t : ℝ) * (b - z) ∈ ball b ε := by
        have := (convex_ball b ε).add_smul_sub_mem hz (mem_ball_self hε0) t.2
        simpa [smul_eq_mul] using this
      have h := hmemU _ hmem'
      unfold PeriodDomainGeometryGeo_coverC at h
      rwa [UpperHalfPlane.ofComplex_apply_of_im_pos (hup _ hmem')] at h
    have key := e1bor_baseChange_liftTransport_eq W z₀ U hU (hmemU z hz) hb₁ γ hγ y
    simp only [s, show PeriodDomainGeometryGeo_coverC z ∈ U from hmemU z hz, ↓reduceDIte]
    rw [hzdef, ← hσy]
    change (W.L.flatTransport U hU ⟨_, hmemU z hz⟩ b₁).symm (A.symm
      (LinearEquiv.baseChange ℚ ℂ _ _ (e1_liftTransport W z₀ (UpperHalfPlane.ofComplex z)) y)) ∈ _
    rw [key, LinearEquiv.symm_apply_apply]
    have h' := LinearEquiv.symm_apply_apply
      (W.L.flatTransport U hU ⟨PeriodDomainGeometryGeo_coverC z, hmemU z hz⟩ b₁) y
    exact (congrArg (· ∈ W.F p (PeriodDomainGeometryGeo_coverC z)) h').mpr hy
  -- transversality at `b₁`
  set E := PeriodDomainGeometryGeo_coverC
  have hEb : E b = e1_cover w := rfl
  have htr := W.transversal U hU hUo b₁ p s hhol hmem b₁ (mfderiv 𝓘(ℂ) 𝓘(ℂ) E b v)
  simp only [d1_LocalSystem.connection] at htr
  rw [PeriodDomainGeometryGeo_flatTransport_self_symm] at htr
  -- chain rule
  have hFdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin (finrank ℂ (W.L.cFiber (e1_cover w))) → ℂ)
      (cH' ∘ W.L.flatCoord U hU b₁ s) (E b) :=
    ((hhol (E b) hb₁).contMDiffAt (hUo.mem_nhds hb₁)).mdifferentiableAt (by simp)
  have hEdiff := PeriodDomainGeometryGeo_mdifferentiableAt_coverC hbim
  have hev : σ =ᶠ[𝓝 b] (A ∘ W.L.flatCoord U hU b₁ s ∘ E) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε0)] with z hz
    simp only [Function.comp_apply, hflat _ (hmemU z hz), hlog z hz,
      LinearEquiv.apply_symm_apply]
  have hderiv := PeriodDomainGeometryGeo_flatDeriv_comp A σ (W.L.flatCoord U hU b₁ s) E b hev
    hFdiff hEdiff v
  rw [hderiv, PeriodDomainGeometryGeo_vhsPeriodMap_of_im_pos W z₀ hbim]
  exact ⟨_, htr, rfl⟩

end Horizontal

end HodgeLean.Foundations.Program
