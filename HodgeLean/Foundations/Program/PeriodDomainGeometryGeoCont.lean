module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoLower

@[expose] public section

/-!
# Continuity of the speed of an admissible curve

Near `t₀` an admissible curve is `γ(s) = exp(Z(s)) γ(t₀)` with `Z` of class `C¹`. For `t` near
`t₀`, `k(s) = exp(-Y_t(s)) exp(Z(s)) exp(-Z(t))` fixes `γ(t)`, where `Y_t` are the chart coordinates
at `γ(t)`; differentiating at `s = t`, `W_t - Y_t'(t)` preserves every step of `γ(t)`, with
`W_t = (d/ds exp(Z(s)))|_{s=t} exp(-Z(t))`. Hence `Y_t'(t) = π_{γ(t)}(W_t)` is the strictly lower
Hodge part of `W_t`, which depends continuously on `t`; so does the speed, and it is integrable.
-/

noncomputable section

open Module Set Filter Topology Asymptotics
open scoped TensorProduct Matrix

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

variable (V) in
/-- Matrix coordinates to Euclidean operators, as a real continuous linear map.
Source: Bourbaki, *Algèbre*, ch. II, §10. -/
def PeriodDomainGeometryGeo_thetaL : MatV →L[ℝ] (EV →L[ℂ] EV) :=
  (LinearMap.toContinuousLinearMap ((PeriodDomainGeometryGeo_theta V).toLinearMap ∘ₗ
    (d1b_endCoord V).symm.toLinearMap)).restrictScalars ℝ

example : PeriodDomainGeometryGeo_thetaL V 0 = 0 := map_zero _

theorem PeriodDomainGeometryGeo_thetaL_apply (Y : MatV) :
    PeriodDomainGeometryGeo_thetaL V Y =
      PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y) := rfl

theorem PeriodDomainGeometryGeo_hasFDerivAt_pow_zero {j : ℕ} (hj : 1 < j) :
    HasFDerivAt (fun Y : MatV ↦ (PeriodDomainGeometryGeo_thetaL V Y) ^ j) (0 : MatV →L[ℝ] _) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, map_zero, zero_pow (by omega : j ≠ 0), sub_zero,
    ContinuousLinearMap.zero_apply]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id hj)
  refine IsBigO.of_bound (‖PeriodDomainGeometryGeo_thetaL V‖ ^ j)
    (Eventually.of_forall fun Y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
  calc ‖PeriodDomainGeometryGeo_thetaL V Y ^ j‖ ≤ ‖PeriodDomainGeometryGeo_thetaL V Y‖ ^ j :=
        norm_pow_le' _ (by omega)
    _ ≤ (‖PeriodDomainGeometryGeo_thetaL V‖ * ‖Y‖) ^ j := by
        gcongr; exact (PeriodDomainGeometryGeo_thetaL V).le_opNorm Y

/-- The derivative of `Y ↦ exp(Y)` at `0` is `Y ↦ Y` on nilpotent directions. -/
theorem PeriodDomainGeometryGeo_hasFDerivAt_expOp_zero :
    ∃ L : MatV →L[ℝ] (EV →L[ℂ] EV), HasFDerivAt (PeriodDomainGeometryGeo_expOp V) L 0 ∧
      ∀ Y : MatV, IsNilpotent ((d1b_endCoord V).symm Y) →
        L Y = PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y) := by
  set N := finrank ℂ (ℂ ⊗[ℚ] V)
  have hfun : PeriodDomainGeometryGeo_expOp V = fun Y : MatV ↦
      ∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹) • (PeriodDomainGeometryGeo_thetaL V Y) ^ j := by
    funext Y
    rw [PeriodDomainGeometryGeo_expOp, PeriodDomainGeometryGeo_theta_expNil]
    rfl
  have hterm : ∀ j : ℕ, HasFDerivAt (fun Y : MatV ↦ (PeriodDomainGeometryGeo_thetaL V Y) ^ j)
      (if j = 1 then PeriodDomainGeometryGeo_thetaL V else 0) 0 := by
    intro j
    rcases Nat.lt_trichotomy j 1 with hj | hj | hj
    · have : j = 0 := by omega
      subst this
      simpa using hasFDerivAt_const (1 : EV →L[ℂ] EV) (0 : MatV)
    · subst hj
      simpa using (PeriodDomainGeometryGeo_thetaL V).hasFDerivAt
    · rw [if_neg (by omega)]
      exact PeriodDomainGeometryGeo_hasFDerivAt_pow_zero hj
  have hsum := HasFDerivAt.fun_sum (u := Finset.range N) fun j _ ↦ (hterm j).const_smul
    ((j.factorial : ℂ)⁻¹)
  refine ⟨∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹) •
    (if j = 1 then PeriodDomainGeometryGeo_thetaL V else 0), by rw [hfun]; exact hsum,
    fun Y hY ↦ ?_⟩
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply]
  by_cases hN : 1 < N
  · rw [Finset.sum_eq_single 1]
    · simp [PeriodDomainGeometryGeo_thetaL_apply]
    · intro j _ hj
      rw [if_neg hj, ContinuousLinearMap.zero_apply]
      exact smul_zero ((j.factorial : ℂ)⁻¹)
    · intro h; exact absurd (Finset.mem_range.mpr hN) h
  · -- in dimension at most one a nilpotent endomorphism vanishes
    have hX : (d1b_endCoord V).symm Y = 0 := by
      obtain ⟨k, hk⟩ := hY
      have hpow : ((d1b_endCoord V).symm Y) ^ N = 0 := by
        have h := Module.End.ker_pow_le_ker_pow_finrank ((d1b_endCoord V).symm Y) k
        rw [hk, LinearMap.ker_zero] at h
        exact LinearMap.ker_eq_top.mp (top_unique h)
      rcases Nat.lt_or_ge N 1 with h0 | h1
      · have : Subsingleton (ℂ ⊗[ℚ] V) := (Module.finrank_zero_iff (R := ℂ)).mp (by omega)
        exact Subsingleton.elim _ _
      · rwa [show N = 1 by omega, pow_one] at hpow
    rw [hX, map_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have : j ≠ 1 := by simp at hj; omega
    rw [if_neg this, ContinuousLinearMap.zero_apply]
    exact smul_zero ((j.factorial : ℂ)⁻¹)

/-- Derivatives within `[0, 1]` of curves eventually in a subspace lie in the subspace. -/
theorem PeriodDomainGeometryGeo_derivWithin_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) {φ : ℝ → E} {φ' : E} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hφ : HasDerivWithinAt φ φ' (Icc 0 1) t)
    (hS : ∀ᶠ s in 𝓝[Icc 0 1] t, φ s ∈ S) : φ' ∈ S := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  set π : E →L[ℝ] E := LinearMap.toContinuousLinearMap (T.projection S hT.symm)
  have h1 : HasDerivWithinAt (fun s ↦ π (φ s)) (π φ') (Icc 0 1) t :=
    π.hasFDerivAt.comp_hasDerivWithinAt t hφ
  have h0 : (fun s ↦ π (φ s)) =ᶠ[𝓝[Icc 0 1] t] fun _ ↦ 0 := by
    filter_upwards [hS] with s hs
    exact Submodule.projection_apply_of_mem_right _ hs
  have h2 : HasDerivWithinAt (fun s ↦ π (φ s)) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ (0 : E)).congr_of_eventuallyEq h0 (h0.self_of_nhdsWithin ht)
  have := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2
  exact (Submodule.projection_apply_eq_zero_iff hT.symm).mp this

/-- The chart coordinates at `γ(t₀)` are `C¹` near `t₀`. -/
theorem PeriodDomainGeometryGeo_curve_C1 {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ Z' : ℝ → MatV, (∀ᶠ t in 𝓝[Icc 0 1] t₀, HasDerivWithinAt
      (fun s ↦ (d1b_chartInv Q (γ t₀) (d1b_conj (γ t₀)) (γ s) : MatV)) (Z' t) (Icc 0 1) t) ∧
      ContinuousWithinAt Z' (Icc 0 1) t₀ := by
  have h := hγ.2.2 t₀ ht₀
  have h' : ContDiffWithinAt ℝ ((0 : WithTop ℕ∞) + 1)
      (fun s ↦ (d1b_chartInv Q (γ t₀) (d1b_conj (γ t₀)) (γ s) : MatV)) (Icc 0 1) t₀ := by
    simpa using h
  obtain ⟨u, hu, -, -, f', hf', hf'c⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp)).mp h'
  rw [insert_eq_of_mem ht₀] at hu
  refine ⟨fun t ↦ f' t 1, ?_, ?_⟩
  · filter_upwards [hu] with t ht
    exact (hf' t ht).hasDerivWithinAt
  · exact ((ContinuousLinearMap.apply ℝ MatV (1 : ℝ)).continuous.continuousAt).comp_continuousWithinAt
      hf'c.continuousWithinAt

theorem PeriodDomainGeometryGeo_lowerE_add (a c : ℤ) (G : d1b_Flag V) (A B : EV →L[ℂ] EV) :
    PeriodDomainGeometryGeo_lowerE Q a c G (A + B) =
      PeriodDomainGeometryGeo_lowerE Q a c G A + PeriodDomainGeometryGeo_lowerE Q a c G B := by
  simp only [PeriodDomainGeometryGeo_lowerE, mul_add, add_mul, Finset.sum_add_distrib]

theorem PeriodDomainGeometryGeo_isNilpotent_chartInv {C : d1b_Flag V}
    (hC : C ∈ d1b_CompactDual n Q f) (Y : d1b_nilCoord Q C) :
    IsNilpotent ((d1b_endCoord V).symm (Y : MatV)) := by
  obtain ⟨X, hX, hXY⟩ := Y.property
  rw [← hXY, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX.2

theorem PeriodDomainGeometryGeo_expOp_mul_neg {z : MatV}
    (hz : IsNilpotent ((d1b_endCoord V).symm z)) :
    PeriodDomainGeometryGeo_expOp V z * PeriodDomainGeometryGeo_expOp V (-z) = 1 := by
  rw [PeriodDomainGeometryGeo_expOp, PeriodDomainGeometryGeo_expOp, map_neg, ← map_mul,
    PeriodDomainGeometryGeo_expNil_mul_neg hz, map_one]

variable (V) in
/-- The operator `W = (D exp)_z(z') exp(-z)`, the right logarithmic derivative of `exp`.
Source: Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, ch. II, §1. -/
def PeriodDomainGeometryGeo_Wop (z z' : MatV) : EV →L[ℂ] EV :=
  fderiv ℝ (PeriodDomainGeometryGeo_expOp V) z z' * PeriodDomainGeometryGeo_expOp V (-z)

example : PeriodDomainGeometryGeo_Wop V 0 0 = 0 := by simp [PeriodDomainGeometryGeo_Wop]

/-- **The chart derivative is the lower Hodge part of `W`.** If near `t` the curve is
`exp(Z(s)) G₀`, then the derivative at `t` of its chart coordinates at `γ t` is the strictly lower
Hodge part of `W(Z(t), Z'(t))`. -/
theorem PeriodDomainGeometryGeo_lowerE_Wop {γ : ℝ → d1b_Flag V}
    (hγ : d1b_IsAdmissible n Q f γ) {G₀ : d1b_Flag V} (hC₀ : d1b_conj G₀ ∈ d1b_CompactDual n Q f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {Z' : MatV}
    (hZ : HasDerivWithinAt (fun s ↦ (d1b_chartInv Q G₀ (d1b_conj G₀) (γ s) : MatV)) Z'
      (Icc 0 1) t)
    (hcell : ∀ᶠ s in 𝓝[Icc 0 1] t,
      γ s = d1b_cell G₀ (d1b_chartInv Q G₀ (d1b_conj G₀) (γ s) : MatV))
    {a c : ℤ} (ha : γ t a = ⊤) (hc : γ t c = ⊥) :
    PeriodDomainGeometryGeo_lowerE Q a c (γ t) (PeriodDomainGeometryGeo_Wop V
      (d1b_chartInv Q G₀ (d1b_conj G₀) (γ t) : MatV) Z') =
      PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm
        (derivWithin (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s) : MatV))
          (Icc 0 1) t)) := by
  set G := γ t with hGdef
  have hD := hγ.1 t ht
  obtain ⟨hC, -⟩ := PeriodDomainGeometryGeo_conj_mem hD
  obtain ⟨hev, h0⟩ := PeriodDomainGeometryGeo_curve_chart hγ ht
  set Z : ℝ → MatV := fun s ↦ (d1b_chartInv Q G₀ (d1b_conj G₀) (γ s) : MatV) with hZdef
  set Y : ℝ → MatV := fun s ↦ (d1b_chartInv Q G (d1b_conj G) (γ s) : MatV) with hYdef
  have hY : HasDerivWithinAt Y (derivWithin Y (Icc 0 1) t) (Icc 0 1) t :=
    ((hγ.2.2 t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  set Y' := derivWithin Y (Icc 0 1) t
  have hnilY : ∀ s, IsNilpotent ((d1b_endCoord V).symm (Y s)) := fun s ↦
    PeriodDomainGeometryGeo_isNilpotent_chartInv hC _
  have hnilZ : ∀ s, IsNilpotent ((d1b_endCoord V).symm (Z s)) := fun s ↦
    PeriodDomainGeometryGeo_isNilpotent_chartInv hC₀ _
  have hY'mem : Y' ∈ d1b_nilCoord Q (d1b_conj G) :=
    PeriodDomainGeometryGeo_derivWithin_mem ((d1b_nilCoord Q (d1b_conj G)).restrictScalars ℝ) ht hY
      (Eventually.of_forall fun s ↦ (d1b_chartInv Q G (d1b_conj G) (γ s)).2)
  have hnilY' : IsNilpotent ((d1b_endCoord V).symm Y') :=
    PeriodDomainGeometryGeo_isNilpotent_chartInv hC ⟨Y', hY'mem⟩
  obtain ⟨L, hL, hLn⟩ := PeriodDomainGeometryGeo_hasFDerivAt_expOp_zero (V := V)
  -- the two factors of `k(s) = exp(-Y(s)) (exp(Z(s)) exp(-Z(t)))`
  have hY0 : Y t = 0 := h0
  have hda : HasDerivWithinAt (fun s ↦ PeriodDomainGeometryGeo_expOp V (-(Y s))) (L (-Y'))
      (Icc 0 1) t := by
    have hL' : HasFDerivAt (PeriodDomainGeometryGeo_expOp V) L (-(Y t)) := by
      rw [hY0, neg_zero]; exact hL
    have h2 : HasDerivWithinAt (fun s ↦ -(Y s)) (-Y') (Icc 0 1) t := hY.neg
    exact HasFDerivAt.comp_hasDerivWithinAt (l := PeriodDomainGeometryGeo_expOp V)
      (f := fun s ↦ -(Y s)) t hL' h2
  have hdb : HasDerivWithinAt (fun s ↦ PeriodDomainGeometryGeo_expOp V (Z s) *
      PeriodDomainGeometryGeo_expOp V (-(Z t)))
      (PeriodDomainGeometryGeo_Wop V (Z t) Z') (Icc 0 1) t := by
    have he := ((PeriodDomainGeometryGeo_contDiff_expOp (V := V)).differentiable one_ne_zero
      (Z t)).hasFDerivAt
    exact (he.comp_hasDerivWithinAt t hZ).mul_const _
  have hk := hda.fun_mul hdb
  have hat : PeriodDomainGeometryGeo_expOp V (-(Y t)) = 1 := by
    rw [hY0, neg_zero]
    simp [PeriodDomainGeometryGeo_expOp, PeriodDomainGeometryGeo_expNil_zero]
  have hbt : PeriodDomainGeometryGeo_expOp V (Z t) * PeriodDomainGeometryGeo_expOp V (-(Z t)) = 1 :=
    PeriodDomainGeometryGeo_expOp_mul_neg (hnilZ t)
  rw [hat, hbt, mul_one, one_mul, map_neg, hLn Y' hnilY'] at hk
  -- `k(s)` preserves every step of `G`
  set B : Module.End ℂ (ℂ ⊗[ℚ] V) := (PeriodDomainGeometryGeo_theta V).symm
    (-PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y') +
      PeriodDomainGeometryGeo_Wop V (Z t) Z')
  have hmapk : ∀ᶠ s in 𝓝[Icc 0 1] t, ∀ p, (G p).map (e1_expNil (-(d1b_endCoord V).symm (Y s)) *
      (e1_expNil ((d1b_endCoord V).symm (Z s)) * e1_expNil (-(d1b_endCoord V).symm (Z t)))) =
        G p := by
    have hct : γ t = d1b_cell G₀ (Z t) := hcell.self_of_nhdsWithin ht
    filter_upwards [hev, hcell] with s hs1 hs2 p
    have e1 : (G p).map (e1_expNil (-(d1b_endCoord V).symm (Z t))) = G₀ p := by
      conv_lhs => rw [hGdef, hct]
      show ((G₀ p).map (e1_expNil ((d1b_endCoord V).symm (Z t)))).map _ = _
      rw [← Submodule.map_comp, ← Module.End.mul_eq_comp,
        PeriodDomainGeometryGeo_expNil_neg_mul (hnilZ t), Module.End.one_eq_id, Submodule.map_id]
    have e2 : (G₀ p).map (e1_expNil ((d1b_endCoord V).symm (Z s))) = γ s p := by
      rw [hs2]; rfl
    have e3 : (γ s p).map (e1_expNil (-(d1b_endCoord V).symm (Y s))) = G p := by
      conv_lhs => rw [← hs1]
      show ((G p).map (e1_expNil ((d1b_endCoord V).symm (Y s)))).map _ = _
      rw [← Submodule.map_comp, ← Module.End.mul_eq_comp,
        PeriodDomainGeometryGeo_expNil_neg_mul (hnilY s), Module.End.one_eq_id, Submodule.map_id]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, Submodule.map_comp, Submodule.map_comp,
      e1, e2, e3]
  have hB : ∀ p, ∀ z ∈ G p, B z ∈ G p := by
    intro p z hz
    set ev : (EV →L[ℂ] EV) →L[ℝ] EV :=
      (ContinuousLinearMap.apply ℂ EV (d1b_euclid V z)).restrictScalars ℝ
    have hd := ev.hasFDerivAt.comp_hasDerivWithinAt t hk
    have hmem := PeriodDomainGeometryGeo_derivWithin_mem
      (((G p).map (d1b_euclid V).toLinearMap).restrictScalars ℝ) ht hd (by
        filter_upwards [hmapk] with s hs
        have hz' := Submodule.mem_map_of_mem (f := e1_expNil (-(d1b_endCoord V).symm (Y s)) *
          (e1_expNil ((d1b_endCoord V).symm (Z s)) * e1_expNil (-(d1b_endCoord V).symm (Z t))))
          hz
        rw [hs p] at hz'
        refine ⟨_, hz', ?_⟩
        simp only [ev, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.apply_apply, PeriodDomainGeometryGeo_expOp, map_neg, ← map_mul,
          PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe])
    obtain ⟨w, hw, hwe⟩ := hmem
    have : d1b_euclid V (B z) = d1b_euclid V w := by
      rw [show d1b_euclid V w = _ from hwe]
      have h2 : PeriodDomainGeometryGeo_theta V B (d1b_euclid V z) = d1b_euclid V (B z) := by
        rw [PeriodDomainGeometryGeo_theta_apply, LinearEquiv.symm_apply_apply]
      rw [← h2]
      simp only [B, AlgEquiv.apply_symm_apply, ev, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.apply_apply]
    rw [(d1b_euclid V).injective this]
    exact hw
  have hWB : PeriodDomainGeometryGeo_Wop V (Z t) Z' =
      PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y') +
        PeriodDomainGeometryGeo_theta V B := by
    simp only [B, AlgEquiv.apply_symm_apply]
    abel
  rw [hWB, PeriodDomainGeometryGeo_lowerE_add,
    PeriodDomainGeometryGeo_lowerE_stab hD ha hc hB, add_zero]
  have hX : (d1b_endCoord V).symm Y' ∈ d1b_nil Q (d1b_conj G) := by
    obtain ⟨X, hX, hXY⟩ := hY'mem
    rw [← hXY, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hX
  exact PeriodDomainGeometryGeo_lowerE_nil hD ha hc hX

theorem PeriodDomainGeometryGeo_continuousWithinAt_hsForm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℝ → Matrix ι ι ℂ} {A : ℝ → ι → ι → ℂ} {s : Set ℝ} {t₀ : ℝ}
    (hN : ContinuousWithinAt N s t₀) (hA : ContinuousWithinAt A s t₀) (hdet : (N t₀).det ≠ 0) :
    ContinuousWithinAt (fun t ↦ PeriodDomainGeometryGeo_hsForm (N t) (A t)) s t₀ :=
  ContinuousAt.comp_continuousWithinAt (f := fun t ↦ (N t, A t))
    (g := fun z : Matrix ι ι ℂ × (ι → ι → ℂ) ↦ PeriodDomainGeometryGeo_hsForm z.1 z.2)
    (PeriodDomainGeometryGeo_continuousAt_hsForm hdet (A t₀)) (hN.prodMk hA)

theorem PeriodDomainGeometryGeo_continuousAt_obl {G₀ : d1b_Flag V}
    (hD₀ : G₀ ∈ d1_PeriodDomain n Q f) (p : ℤ) :
    ContinuousAt (fun G : d1b_Flag V ↦ PeriodDomainGeometryGeo_obl Q G p) G₀ := by
  obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_hodgeOp hD₀ p
  have hP : Continuous fun G : d1b_Flag V ↦ d1b_proj (G p) :=
    PeriodDomainGeometryGeo_continuous_proj p
  have hH : Continuous fun G : d1b_Flag V ↦
      PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p)) :=
    (PeriodDomainGeometryGeo_continuous_hodgeOp Q).comp hP
  have h1 : ContinuousAt Ring.inverse
      (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G₀ p))) := by
    rw [← hu]; exact PeriodDomainGeometryGeo_continuousAt_inverse u
  have hI : ContinuousAt (fun G : d1b_Flag V ↦
      Ring.inverse (PeriodDomainGeometryGeo_hodgeOp Q (d1b_proj (G p)))) G₀ :=
    ContinuousAt.comp (g := Ring.inverse) h1 hH.continuousAt
  exact (hI.mul hP.continuousAt).mul continuousAt_const

/-- **The speed of an admissible curve is continuous.** -/
theorem PeriodDomainGeometryGeo_continuousOn_curveSpeed {γ : ℝ → d1b_Flag V}
    (hγ : d1b_IsAdmissible n Q f γ) : ContinuousOn (d1b_curveSpeed n Q γ) (Icc 0 1) := by
  intro t₀ ht₀
  set G₀ := γ t₀
  have hD₀ := hγ.1 t₀ ht₀
  have h₀ := PeriodDomainGeometryGeo_mem_compactDual hD₀
  obtain ⟨hC₀, -⟩ := PeriodDomainGeometryGeo_conj_mem hD₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc⟩ := h₀.1.separated
  have hwin : ∀ t ∈ Icc (0 : ℝ) 1, γ t a = ⊤ ∧ γ t c = ⊥ := fun t ht ↦
    ⟨PeriodDomainGeometryGeo_eq_top_of_le h₀ (PeriodDomainGeometryGeo_mem_compactDual (hγ.1 t ht))
      ha le_rfl, PeriodDomainGeometryGeo_eq_bot_of_le h₀
      (PeriodDomainGeometryGeo_mem_compactDual (hγ.1 t ht)) hc le_rfl⟩
  obtain ⟨Z', hZ', hZ'c⟩ := PeriodDomainGeometryGeo_curve_C1 hγ ht₀
  set Z : ℝ → MatV := fun s ↦ (d1b_chartInv Q G₀ (d1b_conj G₀) (γ s) : MatV)
  have hcell0 : ∀ᶠ s in 𝓝[Icc 0 1] t₀, γ s = d1b_cell G₀ (Z s) :=
    (PeriodDomainGeometryGeo_curve_chart hγ ht₀).1.mono fun s hs ↦ hs.symm
  have hcell := eventually_eventually_nhdsWithin.mpr hcell0
  set W : ℝ → EV →L[ℂ] EV := fun t ↦ PeriodDomainGeometryGeo_Wop V (Z t) (Z' t)
  set F : ℝ → ℝ := fun t ↦ Real.sqrt (PeriodDomainGeometryGeo_hsForm
    (PeriodDomainGeometryGeo_gramMat Q (PeriodDomainGeometryGeo_weilE n Q a c (γ t)))ᵀ
    (d1b_endCoord V ((PeriodDomainGeometryGeo_theta V).symm
      (PeriodDomainGeometryGeo_lowerE Q a c (γ t) (W t)))))
  have heq : ∀ᶠ t in 𝓝[Icc 0 1] t₀, d1b_curveSpeed n Q γ t = F t := by
    filter_upwards [hZ', hcell, self_mem_nhdsWithin] with t hZt hct ht
    have hkey := PeriodDomainGeometryGeo_lowerE_Wop hγ hC₀ ht hZt hct (hwin t ht).1 (hwin t ht).2
    have hgram : d1b_gram n Q (γ t) =
        PeriodDomainGeometryGeo_gramMat Q (PeriodDomainGeometryGeo_weilE n Q a c (γ t)) := by
      ext i j
      exact PeriodDomainGeometryGeo_gram_eq (hγ.1 t ht) (hwin t ht).1 (hwin t ht).2 i j
    simp only [F, W]
    rw [hkey, AlgEquiv.symm_apply_apply, ← hgram]
    rfl
  -- continuity of the formula
  have hγc : ContinuousWithinAt γ (Icc 0 1) t₀ := hγ.2.1 t₀ ht₀
  have hZc : ContinuousWithinAt Z (Icc 0 1) t₀ :=
    (hZ'.self_of_nhdsWithin ht₀).continuousWithinAt
  have hWc : ContinuousWithinAt W (Icc 0 1) t₀ := by
    have hfd : Continuous (fderiv ℝ (PeriodDomainGeometryGeo_expOp V)) :=
      (PeriodDomainGeometryGeo_contDiff_expOp (V := V)).continuous_fderiv one_ne_zero
    have h1 : ContinuousWithinAt (fun t ↦ fderiv ℝ (PeriodDomainGeometryGeo_expOp V) (Z t) (Z' t))
        (Icc 0 1) t₀ :=
      (hfd.continuousAt.comp_continuousWithinAt hZc).clm_apply hZ'c
    have h2 : ContinuousWithinAt (fun t ↦ PeriodDomainGeometryGeo_expOp V (-(Z t)))
        (Icc 0 1) t₀ :=
      (PeriodDomainGeometryGeo_contDiff_expOp (V := V)).continuous.continuousAt.comp_continuousWithinAt
        hZc.neg
    exact h1.mul h2
  have hobl : ∀ p, ContinuousWithinAt (fun t ↦ PeriodDomainGeometryGeo_obl Q (γ t) p)
      (Icc 0 1) t₀ := fun p ↦
    (PeriodDomainGeometryGeo_continuousAt_obl hD₀ p).comp_continuousWithinAt hγc
  have hlow : ContinuousWithinAt (fun t ↦ PeriodDomainGeometryGeo_lowerE Q a c (γ t) (W t))
      (Icc 0 1) t₀ := by
    simp only [PeriodDomainGeometryGeo_lowerE]
    exact tendsto_finsetSum _ fun p _ ↦
      ((continuousWithinAt_const.sub (hobl p)).mul hWc).mul ((hobl p).sub (hobl (p + 1)))
  have hA : ContinuousWithinAt (fun t ↦ d1b_endCoord V ((PeriodDomainGeometryGeo_theta V).symm
      (PeriodDomainGeometryGeo_lowerE Q a c (γ t) (W t)))) (Icc 0 1) t₀ :=
    PeriodDomainGeometryGeo_continuous_endCoord_theta_symm.continuousAt.comp_continuousWithinAt hlow
  have hN : ContinuousWithinAt (fun t ↦ (PeriodDomainGeometryGeo_gramMat Q
      (PeriodDomainGeometryGeo_weilE n Q a c (γ t)))ᵀ) (Icc 0 1) t₀ :=
    (continuous_id.matrix_transpose.continuousAt.comp
      (PeriodDomainGeometryGeo_continuous_gramMat.continuousAt.comp
        (PeriodDomainGeometryGeo_continuousAt_weilE hD₀ a c))).comp_continuousWithinAt hγc
  have hgram₀ : d1b_gram n Q G₀ =
      PeriodDomainGeometryGeo_gramMat Q (PeriodDomainGeometryGeo_weilE n Q a c G₀) := by
    ext i j
    exact PeriodDomainGeometryGeo_gram_eq hD₀ ha hc i j
  have hdet : ((PeriodDomainGeometryGeo_gramMat Q
      (PeriodDomainGeometryGeo_weilE n Q a c G₀))ᵀ).det ≠ 0 := by
    rw [← hgram₀, Matrix.det_transpose]
    exact PeriodDomainGeometryGeo_det_gram_ne_zero hD₀
  have hq : ContinuousWithinAt (fun t ↦ PeriodDomainGeometryGeo_hsForm
      (PeriodDomainGeometryGeo_gramMat Q (PeriodDomainGeometryGeo_weilE n Q a c (γ t)))ᵀ
      (d1b_endCoord V ((PeriodDomainGeometryGeo_theta V).symm
        (PeriodDomainGeometryGeo_lowerE Q a c (γ t) (W t))))) (Icc 0 1) t₀ := by
    have h := PeriodDomainGeometryGeo_continuousAt_hsForm hdet (d1b_endCoord V
      ((PeriodDomainGeometryGeo_theta V).symm (PeriodDomainGeometryGeo_lowerE Q a c G₀ (W t₀))))
    exact PeriodDomainGeometryGeo_continuousWithinAt_hsForm hN hA hdet
  have hF : ContinuousWithinAt F (Icc 0 1) t₀ :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt hq
  exact hF.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht₀)

theorem PeriodDomainGeometryGeo_integrableOn_curveSpeed' {γ : ℝ → d1b_Flag V}
    (hγ : d1b_IsAdmissible n Q f γ) :
    MeasureTheory.IntegrableOn (d1b_curveSpeed n Q γ) (Icc 0 1) :=
  (PeriodDomainGeometryGeo_continuousOn_curveSpeed hγ).integrableOn_compact isCompact_Icc

end HodgeLean.Foundations.Program
