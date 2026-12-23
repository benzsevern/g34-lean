module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHol

@[expose] public section

/-!
# Horizontal maps into the period domain

Holomorphic families are continuous, and a holomorphic map is horizontal in D1's sense exactly
when its tangent vectors, read in the charts centred at the image points, lie in `𝔤^{-1,1}`. In
the chart at `Φ(z₀)` a section of `Φ(z)^p` is `exp(X(z)) t(z)` with `t(z)` in the central step,
and its derivative at `z₀` is `X'(z₀) t(z₀) + t'(z₀)`.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

/-- **Holomorphic families are continuous.** -/
theorem PeriodDomainGeometryGeo_continuousOn_of_holomorphic (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) : ContinuousOn Φ U := by
  intro z₁ hz₁
  refine ContinuousAt.continuousWithinAt ?_
  rw [(Topology.IsInducing.induced (d1b_flagEmbedding V)).continuousAt_iff]
  refine continuousAt_pi.mpr fun p ↦ ?_
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Φ z₁ p)
  obtain ⟨E, hEd, -, hEidem⟩ := PeriodDomainGeometryGeo_oblique_frame Φ hz₁ (hΦ p) hK
  have hidem₁ := hEidem.self_of_nhds
  obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_idemOp hidem₁.1
  have hc : ContinuousAt (fun z ↦ E z * Ring.inverse (PeriodDomainGeometryGeo_idemOp (E z))) z₁ :=
    hEd.self_of_nhds.continuousAt.mul ((PeriodDomainGeometryGeo_continuousAt_inverse u).comp_of_eq
      (PeriodDomainGeometryGeo_continuous_idemOp.continuousAt.comp hEd.self_of_nhds.continuousAt)
      hu.symm)
  refine hc.congr ?_
  filter_upwards [hEidem] with z hz
  show E z * Ring.inverse (PeriodDomainGeometryGeo_idemOp (E z)) = d1b_proj (Φ z p)
  rw [← PeriodDomainGeometryGeo_starProjection_range hz.1, d1b_proj]
  simp only [hz.2]

/-- The flat derivative of a map `ℂ → ℂ ⊗ V`, in Euclidean coordinates. -/
theorem PeriodDomainGeometryGeo_flatDeriv_eq (σ : ℂ → ℂ ⊗[ℚ] V) (b v : ℂ)
    (hσ : DifferentiableAt ℂ (d1_coord (ℂ ⊗[ℚ] V) ∘ σ) b) :
    d1_flatDeriv ℂ σ b v = v • (d1b_euclid V).symm (deriv (fun w ↦ d1b_euclid V (σ w)) b) := by
  set W := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ)).symm.toLinearMap)
  have he : (fun w ↦ d1b_euclid V (σ w)) = W ∘ (d1_coord (ℂ ⊗[ℚ] V) ∘ σ) := rfl
  have hd : deriv (fun w ↦ d1b_euclid V (σ w)) b = W (deriv (d1_coord (ℂ ⊗[ℚ] V) ∘ σ) b) := by
    rw [he]
    exact (W.hasFDerivAt.comp_hasDerivAt b hσ.hasDerivAt).deriv
  unfold d1_flatDeriv
  rw [mfderiv_eq_fderiv]
  change (d1_coord (ℂ ⊗[ℚ] V)).symm (fderiv ℂ (d1_coord (ℂ ⊗[ℚ] V) ∘ σ) b v) = _
  rw [fderiv_eq_smul_deriv, hd, map_smul]
  rfl

/-- Derivatives of maps with values in a subspace near a point lie in the subspace. -/
theorem PeriodDomainGeometryGeo_deriv_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) {u : ℂ → E} {b : ℂ}
    (hu : ∀ᶠ w in 𝓝 b, u w ∈ S) : deriv u b ∈ S := by
  by_cases hd : DifferentiableAt ℂ u b
  · obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
    set π : E →L[ℂ] E := LinearMap.toContinuousLinearMap (T.projection S hT.symm)
    have h0 : (fun w ↦ π (u w)) =ᶠ[𝓝 b] fun _ ↦ 0 := by
      filter_upwards [hu] with w hw
      exact Submodule.projection_apply_of_mem_right _ hw
    have h1 : deriv (fun w ↦ π (u w)) b = π (deriv u b) :=
      (π.hasFDerivAt.comp_hasDerivAt b hd.hasDerivAt).deriv
    rw [h0.deriv_eq, deriv_const] at h1
    exact (Submodule.projection_apply_eq_zero_iff hT.symm).mp h1.symm
  · rw [deriv_zero_of_not_differentiableAt hd]
    exact S.zero_mem

/-- The derivative at `z₀` of `z ↦ exp(X(z))` with `X(z₀) = 0` is `X'(z₀)`. -/
theorem PeriodDomainGeometryGeo_hasDerivAt_theta_expNil {F : ℂ → MatV} {b : ℂ}
    (hF : DifferentiableAt ℂ F b) (hF0 : F b = 0)
    (hnil : ∀ w, IsNilpotent ((d1b_endCoord V).symm (F w))) :
    HasDerivAt (fun w ↦ PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (F w))))
      (PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (deriv F b))) b := by
  have hθE : ∀ Y : MatV, (LinearMap.toContinuousLinearMap
      ((PeriodDomainGeometryGeo_theta V).toLinearMap ∘ₗ (d1b_endCoord V).symm.toLinearMap) :
        MatV →L[ℂ] (EV →L[ℂ] EV)) Y = PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y) :=
    fun _ ↦ rfl
  have hP : HasDerivAt (fun w ↦ PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (F w)))
      (PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (deriv F b))) b := by
    have := (LinearMap.toContinuousLinearMap
      ((PeriodDomainGeometryGeo_theta V).toLinearMap ∘ₗ
        (d1b_endCoord V).symm.toLinearMap)).hasFDerivAt.comp_hasDerivAt b hF.hasDerivAt
    simpa only [Function.comp_def, hθE] using this
  set P : ℂ → (EV →L[ℂ] EV) := fun w ↦ PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (F w))
  set R : ℂ → (EV →L[ℂ] EV) := fun w ↦ ∑ i ∈ Finset.range (finrank ℂ (ℂ ⊗[ℚ] V)), ((i + 1).factorial : ℂ)⁻¹ • P w ^ i
  have hRd : DifferentiableAt ℂ R b :=
    DifferentiableAt.fun_sum fun i _ ↦
      DifferentiableAt.const_smul (c := (((i + 1).factorial : ℂ)⁻¹)) (hP.differentiableAt.pow i)
  have hexp : ∀ w, PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (F w))) =
      1 + P w * R w := by
    intro w
    rw [PeriodDomainGeometryGeo_expNil_eq_one_add_mul (hnil w), map_add, map_one, map_mul, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_pow]
  have hP0 : P b = 0 := by
    show PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (F b)) = 0
    rw [hF0, map_zero, map_zero]
  rcases Nat.eq_zero_or_pos (finrank ℂ (ℂ ⊗[ℚ] V)) with hd0 | hdpos
  · have : Subsingleton (EV →L[ℂ] EV) := by
      have : Subsingleton EV := by
        have : IsEmpty (Fin (finrank ℂ (ℂ ⊗[ℚ] V))) := by rw [hd0]; infer_instance
        infer_instance
      infer_instance
    have h0 : ∀ T : EV →L[ℂ] EV, T = 0 := fun T ↦ Subsingleton.elim _ _
    rw [h0 (PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (deriv F b)))]
    have : (fun w ↦ PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (F w)))) =
        fun _ ↦ 0 := funext fun _ ↦ h0 _
    rw [this]
    exact hasDerivAt_const b 0
  have hR0 : R b = 1 := by
    show ∑ i ∈ Finset.range (finrank ℂ (ℂ ⊗[ℚ] V)), ((i + 1).factorial : ℂ)⁻¹ • P b ^ i = 1
    rw [hP0, Finset.sum_eq_single 0 (fun i _ hi ↦ by rw [zero_pow hi, smul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr hdpos) h)]
    simp
  have h := (hasDerivAt_const b (1 : EV →L[ℂ] EV)).add (hP.mul hRd.hasDerivAt)
  rw [hP0, hR0, mul_one, zero_mul, add_zero, zero_add] at h
  have hfun : (fun w ↦ PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (F w)))) =
      (fun w ↦ (1 : EV →L[ℂ] EV)) + P * R := funext hexp
  rw [hfun]
  exact h

/-- The local data of the chart centred at a point of a holomorphic map. -/
theorem PeriodDomainGeometryGeo_chart_local (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {z : ℂ} (hz : z ∈ U) :
    ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧
      (∀ w ∈ O, DifferentiableAt ℂ
        (fun w ↦ (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ w) : MatV)) w) ∧
      (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ z) : MatV) = 0 ∧
      (∀ w ∈ O, d1b_cell (Φ z) (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ w) : MatV) = Φ w) ∧
      ∀ w, IsNilpotent ((d1b_endCoord V).symm
        (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ w) : MatV)) := by
  have hc := PeriodDomainGeometryGeo_continuousOn_of_holomorphic Φ hΦ
  have hDc : ∀ w ∈ U, Φ w ∈ d1b_CompactDual n Q f := fun w hw ↦
    PeriodDomainGeometryGeo_mem_compactDual (hD w hw)
  set G₀ := Φ z
  have h₀ := hDc z hz
  obtain ⟨hC, ho⟩ := PeriodDomainGeometryGeo_conj_mem (hD z hz)
  set C := d1b_conj G₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc'⟩ := h₀.1.separated
  have hcL : G₀ (a + (c - a).toNat) = ⊥ := eq_bot_iff.mpr (hc' ▸ h₀.1.antitone (by omega))
  set N := {w | w ∈ U ∧ d1b_IsOpposite n (Φ w) C}
  have hN : IsOpen N := PeriodDomainGeometryGeo_isOpen_opp_preimage Φ hU hc hDc h₀ C
  have hev := PeriodDomainGeometryGeo_chart_eventually_of_holomorphic Φ hU hc hD hΦ hz
  obtain ⟨t, ht, htopen, hzt⟩ := mem_nhds_iff.mp hev
  refine ⟨t ∩ N, htopen.inter hN, ⟨hzt, hz, ho⟩, fun w hw ↦ hw.2.1, fun w hw ↦ ht hw.1, ?_,
    fun w hw ↦ ?_, fun w ↦ ?_⟩
  · have h2 := PeriodDomainGeometryGeo_chartInv_eq hC h₀ ho ha hcL ⟨G₀, h₀, ho⟩
    show ((d1b_chartInv Q G₀ C G₀ : d1b_nilCoord Q C) : MatV) = 0
    rw [show d1b_chartInv Q G₀ C G₀ = _ from h2,
      PeriodDomainGeometryGeo_chart_center hC h₀ ho ha hcL]
    rfl
  · have hS : Φ w ∈ PeriodDomainGeometryGeo_oppSet n Q f C := ⟨hDc w hw.2.1, hw.2.2⟩
    have h2 := PeriodDomainGeometryGeo_chartInv_eq hC h₀ ho ha hcL ⟨Φ w, hS⟩
    have h3 := PeriodDomainGeometryGeo_cell_chart hC h₀ ho ha hcL ⟨Φ w, hS⟩
    show d1b_cell G₀ ((d1b_chartInv Q G₀ C (Φ w) : d1b_nilCoord Q C) : MatV) = Φ w
    rw [show d1b_chartInv Q G₀ C (Φ w) = _ from h2]
    exact h3
  · obtain ⟨X, hX, hXY⟩ := (d1b_chartInv Q G₀ C (Φ w)).property
    have : (d1b_endCoord V).symm ((d1b_chartInv Q G₀ C (Φ w) : d1b_nilCoord Q C) : MatV) = X := by
      rw [← hXY]; simp
    rw [this]
    exact PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX.2

/-- **Horizontality through tangent vectors.** -/
theorem PeriodDomainGeometryGeo_horizontal_iff_tangent (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) U ↔
      ∀ z ∈ U, d1b_tangent Q Φ z ∈ d1b_horizontal Q (Φ z) (d1b_conj (Φ z)) := by
  constructor
  · intro hhor z hz
    obtain ⟨O, hO, hzO, hOU, hFd, hF0, hcell, hnil⟩ :=
      PeriodDomainGeometryGeo_chart_local Φ hU hΦ hD hz
    set F : ℂ → MatV := fun w ↦ (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ w) : MatV)
    set T := d1b_tangent Q Φ z
    have hT : T = (d1b_endCoord V).symm (deriv F z) := rfl
    refine ⟨?_, fun p x hx ↦ ?_⟩
    · -- the tangent lies in the nilradical
      have hmem : deriv F z ∈ d1b_nilCoord Q (d1b_conj (Φ z)) :=
        PeriodDomainGeometryGeo_deriv_mem _ (Filter.Eventually.of_forall fun w ↦
          (d1b_chartInv Q (Φ z) (d1b_conj (Φ z)) (Φ w)).property)
      obtain ⟨X, hX, hXY⟩ := hmem
      rw [hT, ← hXY]
      simpa using hX
    · -- the section `w ↦ exp(X(w)) x`
      have han : AnalyticOnNhd ℂ F O :=
        DifferentiableOn.analyticOnNhd (f := F) (fun w hw ↦ (hFd w hw).differentiableWithinAt) hO
      set σ : ℂ → ℂ ⊗[ℚ] V := fun w ↦ e1_expNil ((d1b_endCoord V).symm (F w)) x
      have hσhol : d1_IsHolomorphicOn ℂ σ O := by
        show ContMDiffOn _ _ _ _ O
        rw [contMDiffOn_iff_contDiffOn]
        refine AnalyticOnNhd.contDiffOn_of_completeSpace fun w hw ↦ ?_
        exact (PeriodDomainGeometryGeo_analyticAt_expNil_apply x (F w)).comp (han w hw)
      have hσmem : ∀ w ∈ O, σ w ∈ Φ w p := by
        intro w hw
        rw [← hcell w hw]
        exact ⟨x, hx, rfl⟩
      have h := hhor O hO hOU p σ hσhol hσmem z hzO 1
      have hσd : DifferentiableAt ℂ (d1_coord (ℂ ⊗[ℚ] V) ∘ σ) z := by
        have := (hσhol.contMDiffAt (hO.mem_nhds hzO))
        rw [contMDiffAt_iff_contDiffAt] at this
        exact this.differentiableAt (by simp)
      rw [PeriodDomainGeometryGeo_flatDeriv_eq σ z 1 hσd, one_smul] at h
      have hderiv : HasDerivAt (fun w ↦ d1b_euclid V (σ w))
          (PeriodDomainGeometryGeo_theta V T (d1b_euclid V x)) z := by
        have h1 := (PeriodDomainGeometryGeo_hasDerivAt_theta_expNil (hFd z hzO) hF0 hnil).clm_apply
          (hasDerivAt_const z (d1b_euclid V x))
        rw [map_zero, add_zero] at h1
        have hfun : (fun w ↦ d1b_euclid V (σ w)) = fun w ↦ PeriodDomainGeometryGeo_theta V
            (e1_expNil ((d1b_endCoord V).symm (F w))) (d1b_euclid V x) := by
          funext w
          simp [σ, PeriodDomainGeometryGeo_theta_apply]
        rw [hfun]
        exact h1
      rw [hderiv.deriv, PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply] at h
      exact h
  · intro htan W hW hWU p σ hσ hσF b hbW v
    have hb : b ∈ U := hWU hbW
    obtain ⟨O, hO, hbO, hOU, hFd, hF0, hcell, hnil⟩ :=
      PeriodDomainGeometryGeo_chart_local Φ hU hΦ hD hb
    set F : ℂ → MatV := fun w ↦ (d1b_chartInv Q (Φ b) (d1b_conj (Φ b)) (Φ w) : MatV)
    set T := d1b_tangent Q Φ b
    have hT : T = (d1b_endCoord V).symm (deriv F b) := rfl
    have hσd : DifferentiableAt ℂ (d1_coord (ℂ ⊗[ℚ] V) ∘ σ) b := by
      have := (hσ.contMDiffAt (hW.mem_nhds hbW))
      rw [contMDiffAt_iff_contDiffAt] at this
      exact this.differentiableAt (by simp)
    have hσe : DifferentiableAt ℂ (fun w ↦ d1b_euclid V (σ w)) b := by
      have := (LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℂ
        (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ)).symm.toLinearMap)).differentiableAt.comp b hσd
      exact this
    rw [PeriodDomainGeometryGeo_flatDeriv_eq σ b v hσd]
    refine Submodule.smul_mem _ _ ?_
    suffices hsuff : deriv (fun w ↦ d1b_euclid V (σ w)) b ∈
        (Φ b (p - 1)).map (d1b_euclid V).toLinearMap by
      obtain ⟨y, hy, hye⟩ := hsuff
      rw [← hye]
      simpa using hy
    -- `u = exp(-X) σ` stays in the central step
    set A : ℂ → (EV →L[ℂ] EV) := fun w ↦
      PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (F w)))
    set B : ℂ → (EV →L[ℂ] EV) := fun w ↦
      PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (-F w)))
    have hAB : ∀ w, A w * B w = 1 := fun w ↦ by
      simp only [A, B, map_neg]
      rw [← map_mul, PeriodDomainGeometryGeo_expNil_mul_neg (hnil w), map_one]
    have hBA : ∀ w, B w * A w = 1 := fun w ↦ by
      simp only [A, B, map_neg]
      rw [← map_mul, PeriodDomainGeometryGeo_expNil_neg_mul (hnil w), map_one]
    set u : ℂ → EV := fun w ↦ B w (d1b_euclid V (σ w))
    have hA : HasDerivAt A (PeriodDomainGeometryGeo_theta V T) b :=
      PeriodDomainGeometryGeo_hasDerivAt_theta_expNil (hFd b hbO) hF0 hnil
    have hnil' : ∀ w, IsNilpotent ((d1b_endCoord V).symm (-F w)) := fun w ↦ by
      rw [map_neg]; exact (hnil w).neg
    have hB : HasDerivAt B (PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm (deriv (fun w ↦ -F w) b))) b :=
      PeriodDomainGeometryGeo_hasDerivAt_theta_expNil (hFd b hbO).neg
        (by rw [show F b = 0 from hF0, neg_zero]) hnil'
    have hA0 : A b = 1 := by
      show PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (F b))) = 1
      rw [show F b = 0 from hF0, map_zero, PeriodDomainGeometryGeo_expNil_zero, map_one]
    have hB0 : B b = 1 := by
      show PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm (-F b))) = 1
      rw [show F b = 0 from hF0, neg_zero, map_zero, PeriodDomainGeometryGeo_expNil_zero, map_one]
    have hu : HasDerivAt u _ b := hB.clm_apply hσe.hasDerivAt
    have humem : deriv u b ∈ (Φ b p).map (d1b_euclid V).toLinearMap := by
      refine PeriodDomainGeometryGeo_deriv_mem _ ?_
      filter_upwards [(hW.inter hO).mem_nhds ⟨hbW, hbO⟩] with w hw
      have hσw := hσF w hw.1
      rw [← hcell w hw.2] at hσw
      obtain ⟨y, hy, hyσ⟩ := hσw
      refine ⟨y, hy, ?_⟩
      show d1b_euclid V y = B w (d1b_euclid V (σ w))
      rw [← hyσ]
      have : d1b_euclid V (e1_expNil ((d1b_endCoord V).symm (F w)) y) = A w (d1b_euclid V y) := by
        simp [A, PeriodDomainGeometryGeo_theta_apply]
      rw [this, ← ContinuousLinearMap.mul_apply, hBA, ContinuousLinearMap.one_apply]
    -- `σ = exp(X) u`
    have hσu : (fun w ↦ d1b_euclid V (σ w)) = fun w ↦ A w (u w) := by
      funext w
      simp only [u]
      rw [← ContinuousLinearMap.mul_apply, hAB, ContinuousLinearMap.one_apply]
    have hderiv := hA.clm_apply hu.differentiableAt.hasDerivAt
    rw [← hσu, hA0, ContinuousLinearMap.one_apply] at hderiv
    rw [hderiv.deriv]
    have hub : u b = d1b_euclid V (σ b) := by
      simp only [u, hB0, ContinuousLinearMap.one_apply]
    rw [hub]
    refine Submodule.add_mem _ ?_ ?_
    · have hσb : σ b ∈ Φ b p := hσF b hbW
      have := (htan b hb).2 p (σ b) hσb
      rw [PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply]
      exact ⟨_, this, rfl⟩
    · exact Submodule.map_mono ((hD b hb).1.hodge.antitone (by omega)) humem

end HodgeLean.Foundations.Program
