module

public import HodgeLean.Foundations.Program.LimitMixedHodgeTateWinding
public import HodgeLean.Foundations.Program.VariationHodgePeriod
public import HodgeLean.Foundations.Program.VariationHodgeConn

@[expose] public section

/-!
# The Tate variation of Hodge structure over the punctured disc

Track E1, stage E1-TATE. Over `Δ*` the Tate local system (`LimitMixedHodgeTate.localSystem`)
carries the weight-one Hodge filtration `F¹_t = ℂ·(-ℓ(t), 1)`, `ℓ(t) = log t / 2πi` the
principal branch, and the flat symplectic form `d1_sympForm`. In the flat frame over a
simply connected neighbourhood of `t₁` the line `F¹` is spanned by `(-λ(t), 1)`, `λ` a
holomorphic branch of `log t / 2πi`, so `F¹` is a holomorphic subbundle; transversality is
automatic in weight one with `F⁰` everything. The polarization is the Riemann form of the
elliptic curve with period `-1/ℓ(t)` (`d2_filtration_isPolarized`).

At `z₀ ∈ ℍ` the shear by the integer `ℓ(e^{2πiz₀}) - z₀` is a Tate frame
(`LimitMixedHodgeTate.isTateFrame`).
-/

noncomputable section

open CategoryTheory Complex Manifold Filter Topology
open scoped TensorProduct ContDiff UpperHalfPlane

namespace HodgeLean.Foundations.Program

namespace LimitMixedHodgeTate

/-- The winding number from any continuous logarithm along a path, with no normalization at
the source. -/
theorem winding_mul_eq {b b' : e1_punctured} (R : Path b b') (Γ : C(unitInterval, ℂ))
    (hΓ : ∀ t, exp (Γ t) = R t) :
    (winding (.mk R) : ℂ) * (2 * Real.pi * I : ℂ) =
      (Γ 1 - Complex.log b') - (Γ 0 - Complex.log b) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Γ 0 = Complex.log b + m * (2 * Real.pi * I : ℂ) :=
    exp_eq_exp_iff_exists_int.mp (by rw [hΓ 0, R.source, exp_log (coe_ne_zero b)])
  rw [lift_one R Γ hΓ m hm, hm]
  ring

/-- The principal branch of `log t / 2πi` on `Δ*`, a point of `ℍ`.
Source: Schmid, Invent. Math. 22 (1973), §4 (`t = e^{2πiz}`). -/
def ell (b : e1_punctured) : ℂ := Complex.log b / (2 * Real.pi * I : ℂ)

example (b : e1_punctured) : ell b * (2 * Real.pi * I) = Complex.log b := by
  rw [ell, div_mul_cancel₀ _ two_pi_I_ne_zero']

theorem ell_mul (b : e1_punctured) : ell b * (2 * Real.pi * I) = Complex.log b := by
  rw [ell, div_mul_cancel₀ _ two_pi_I_ne_zero']

theorem ell_im (b : e1_punctured) : (ell b).im = -Real.log ‖(b : ℂ)‖ / (2 * Real.pi) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [ell, Complex.div_im, Complex.log_re, Complex.normSq_apply]
  simp
  field_simp

theorem ell_im_pos (b : e1_punctured) : 0 < (ell b).im := by
  rw [ell_im]
  have h := mem_punctured b
  have : Real.log ‖(b : ℂ)‖ < 0 := Real.log_neg h.1 h.2
  have := Real.pi_pos
  apply div_pos <;> linarith

/-- The vector `(-τ, 1) = -τ e₁ + e₂` of `ℂ ⊗ ℚ²`.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V; Carlson--
Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1. -/
def vec (τ : ℂ) : ℂ ⊗[ℚ] (Fin 2 → ℚ) :=
  (-τ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) + (1 : ℂ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)

example : vec 0 = (1 : ℂ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) := by simp [vec]

theorem vec_eq_d2 (τ : ℂ) : vec τ = d2_vec 2 ![-τ, 1] := by
  rw [d2l_vec_two]; rfl

theorem vec_ne_zero (τ : ℂ) : vec τ ≠ 0 := by
  rw [vec_eq_d2, Ne, LinearEquiv.map_eq_zero_iff]
  intro h
  have := congrFun h 1
  simp at this

/-- The weight-one filtration `F⁰ = ℂ²`, `F¹ = ℂ·(-τ, 1)`, `F² = 0`.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1 (the period
domain of elliptic curves). -/
def filt (τ : ℂ) : ℤ → Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  fun p ↦ if p ≤ 0 then ⊤ else if p = 1 then ℂ ∙ vec τ else ⊥

example (τ : ℂ) : filt τ 1 = ℂ ∙ vec τ := by simp [filt]

theorem filt_one (τ : ℂ) : filt τ 1 = ℂ ∙ vec τ := by simp [filt]

theorem filt_of_le_zero (τ : ℂ) {p : ℤ} (hp : p ≤ 0) : filt τ p = ⊤ := by simp [filt, hp]

theorem filt_of_two_le (τ : ℂ) {p : ℤ} (hp : 2 ≤ p) : filt τ p = ⊥ := by
  have h1 : ¬ p ≤ 0 := by omega
  have h2 : p ≠ 1 := by omega
  simp [filt, h1, h2]

theorem hodgeOne_elliptic (σ : ℂ) :
    d2_hodgeOne (d2_ellipticPeriod σ) =
      ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) + σ ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) := by
  have key : ∀ φ : Module.Dual ℂ (Fin 1 → ℂ),
      d2_evalBilin (d2_ellipticPeriod σ) φ = φ (fun _ ↦ 1) •
        ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) + σ ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) := by
    intro φ
    have hφ : ∀ c : ℂ, φ (fun _ ↦ c) = c * φ (fun _ ↦ 1) := fun c ↦ by
      rw [← smul_eq_mul, ← map_smul]; congr 1; funext; simp
    show d2_vec (2 * 1) _ = _
    have : (fun k : Fin (2 * 1) ↦ φ (fun i ↦ d2_ellipticPeriod σ i k)) =
        ![φ (fun _ ↦ 1), σ * φ (fun _ ↦ 1)] := by
      funext k; fin_cases k
      · simp [d2_ellipticPeriod]
      · simp [d2_ellipticPeriod, ← hφ]
    rw [this, d2l_vec_two, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_comm σ]
    congr 2
    exact (mul_one _).symm
  ext x
  rw [d2_hodgeOne, LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨φ, rfl⟩; exact ⟨_, (key φ).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c • LinearMap.proj 0, ?_⟩
    rw [key]; simp

theorem filt_eq {τ : ℂ} (hτ : τ ≠ 0) : filt τ = d2_filtration (d2_ellipticPeriod (-τ⁻¹)) := by
  funext p
  simp only [filt, d2_filtration]
  split_ifs
  · rfl
  · rw [hodgeOne_elliptic]
    have : vec τ = (-τ) • ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) +
        (-τ⁻¹) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) := by
      rw [vec, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, mul_one, neg_mul_neg, mul_inv_cancel₀ hτ]
    rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (neg_ne_zero.mpr hτ))]
  · rfl

theorem filt_polarized {τ : ℂ} (hτ : 0 < τ.im) :
    d1_IsPolarizedFiltration 1 d1_sympForm (filt τ) := by
  have hne : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have him : 0 < (-τ⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hne)
  rw [filt_eq hne, ← d2_dualForm_stdRiemann]
  exact d2_filtration_isPolarized (d2_ellipticPeriod_isRiemannForm him)

theorem shear_single_zero (n : ℤ) : shear n (Pi.single 0 1) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [shear_apply]

theorem shear_single_one (n : ℤ) :
    shear n (Pi.single 1 1) = (n : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) + Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [shear_apply]

theorem shear_vec (n : ℤ) (τ : ℂ) : LinearMap.baseChange ℂ (shear n) (vec τ) = vec (τ - n) := by
  rw [vec, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, shear_single_zero,
    shear_single_one, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← add_assoc,
    ← TensorProduct.add_tmul, vec]
  congr 2
  rw [Algebra.smul_def, mul_one]
  simp; ring

theorem map_span_singleton {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M →ₗ[ℂ] N) (v : M) : (ℂ ∙ v).map f = ℂ ∙ f v := by
  rw [Submodule.map_span, Set.image_singleton]

theorem sympForm_shear (n : ℤ) (x y : Fin 2 → ℚ) :
    d1_sympForm (shear n x) (shear n y) = d1_sympForm x y := by
  simp only [d1_sympForm_apply, shear_apply_zero, shear_apply_one]
  ring

/-! ### The flat frame near a point -/

/-- The neighbourhood `|t / t₁ - 1| < 1` of `t₁`, on which `log (t / t₁)` is holomorphic.
Source: Ahlfors, *Complex Analysis*, ch. 3, §2.4 (branches of the logarithm). -/
def nbhd (b₁ : e1_punctured) : Set e1_punctured :=
  {b | ‖(b : ℂ) / b₁ - 1‖ < 1}

example (b₁ : e1_punctured) : b₁ ∈ nbhd b₁ := by
  simp [nbhd, div_self (coe_ne_zero b₁)]

theorem mem_nbhd_self (b₁ : e1_punctured) : b₁ ∈ nbhd b₁ := by
  simp [nbhd, div_self (coe_ne_zero b₁)]

theorem isOpen_nbhd (b₁ : e1_punctured) : IsOpen (nbhd b₁) :=
  isOpen_lt (by fun_prop) continuous_const

theorem slit_of_lt {z : ℂ} (hz : ‖z - 1‖ < 1) : z ∈ slitPlane := by
  have := mem_slitPlane_of_norm_lt_one hz
  simpa using this

/-- A holomorphic branch of `log t / 2πi` near `t₁`, equal to `ℓ(t₁)` at `t₁`.
Source: Ahlfors, *Complex Analysis*, ch. 3, §2.4. -/
def branch (b₁ : e1_punctured) (z : ℂ) : ℂ :=
  (Complex.log b₁ + Complex.log (z / b₁)) / (2 * Real.pi * I : ℂ)

example (b₁ : e1_punctured) : branch b₁ b₁ = ell b₁ := by
  simp [branch, ell, div_self (coe_ne_zero b₁)]

theorem branch_contDiffAt (b₁ : e1_punctured) {z : ℂ} (hz : ‖z / b₁ - 1‖ < 1) :
    ContDiffAt ℂ ω (branch b₁) z :=
  (contDiffAt_const.add ((Complex.contDiffAt_log (slit_of_lt hz)).comp z
    (contDiffAt_id.div_const _))).div_const _

theorem winding_classIn (b₁ : e1_punctured) (W : Set e1_punctured) (hW : IsSimplyConnected W)
    (hWO : W ⊆ nbhd b₁) (hb₁ : b₁ ∈ W) (b : W) :
    (winding (d1_LocalSystem.classIn W hW b ⟨b₁, hb₁⟩) : ℂ) = ell b - branch b₁ b := by
  have := hW.simplyConnectedSpace
  set S := PathConnectedSpace.somePath b (⟨b₁, hb₁⟩ : W)
  set R : Path (b : e1_punctured) b₁ := S.map continuous_subtype_val
  have hcls : d1_LocalSystem.classIn W hW b ⟨b₁, hb₁⟩ = .mk R := rfl
  have hslit : ∀ t, ((R t : ℂ) / b₁) ∈ slitPlane := fun t ↦ slit_of_lt (hWO (S t).2)
  have hcont : Continuous fun t ↦ Complex.log ((R t : ℂ) / b₁) :=
    continuous_iff_continuousAt.2 fun t ↦
      ContinuousAt.comp (f := fun t : unitInterval ↦ ((R t : ℂ) / b₁))
        (continuousAt_clog (hslit t))
        ((continuous_subtype_val.comp R.continuous).div_const _).continuousAt
  let Γ : C(unitInterval, ℂ) := ⟨fun t ↦ Complex.log b₁ + Complex.log ((R t : ℂ) / b₁),
    continuous_const.add hcont⟩
  have hΓ : ∀ t, exp (Γ t) = R t := fun t ↦ by
    show exp (Complex.log b₁ + Complex.log ((R t : ℂ) / b₁)) = R t
    rw [exp_add, exp_log (coe_ne_zero b₁), exp_log (slitPlane_ne_zero (hslit t)),
      mul_div_cancel₀ _ (coe_ne_zero b₁)]
  have h := winding_mul_eq R Γ hΓ
  have h0 : Γ 0 = Complex.log b₁ + Complex.log ((b : ℂ) / b₁) := by
    show Complex.log b₁ + Complex.log ((R 0 : ℂ) / b₁) = _
    rw [R.source]
  have h1 : Γ 1 = Complex.log b₁ := by
    show Complex.log b₁ + Complex.log ((R 1 : ℂ) / b₁) = _
    rw [R.target, div_self (coe_ne_zero b₁), Complex.log_one, add_zero]
  rw [hcls]
  rw [h0, h1] at h
  have h2 := two_pi_I_ne_zero'
  rw [ell, branch, div_sub_div_same, eq_div_iff h2, h]
  ring

/-! ### The variation -/

/-- The Hodge filtration of the Tate variation: `F¹_t = ℂ·(-ℓ(t), 1)`.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1 and ch. 13;
Silverman, *Advanced Topics*, ch. V. -/
def hodgeF (p : ℤ) (b : e1_punctured) : Submodule ℂ (localSystem.cFiber b) :=
  filt (ell b) p

example (b : e1_punctured) : hodgeF 0 b = ⊤ := filt_of_le_zero _ le_rfl

theorem baseChange_transport_apply {b b' : e1_punctured} (γ : Path.Homotopic.Quotient b b')
    (x : localSystem.cFiber b) :
    LinearEquiv.baseChange ℚ ℂ _ _ (localSystem.transport γ) x =
      LinearMap.baseChange ℂ (shear (winding γ)) x := rfl

theorem flatCoord_vec (b₁ : e1_punctured) (W : Set e1_punctured) (hW : IsSimplyConnected W)
    (hWO : W ⊆ nbhd b₁) (hb₁ : b₁ ∈ W) {b : e1_punctured} (hb : b ∈ W) :
    localSystem.flatCoord W hW ⟨b₁, hb₁⟩ (fun b ↦ vec (ell b)) b = vec (branch b₁ b) := by
  rw [d1per_flatCoord_of_mem localSystem W hW _ _ hb]
  show LinearEquiv.baseChange ℚ ℂ _ _ (localSystem.transport _) (vec (ell b)) = _
  rw [baseChange_transport_apply, shear_vec, winding_classIn b₁ W hW hWO hb₁ ⟨b, hb⟩]
  congr 1
  ring

theorem vec_holomorphicOn (b₁ : e1_punctured) (W : Set e1_punctured) (hWO : W ⊆ nbhd b₁) :
    d1_IsHolomorphicOn ℂ (fun b : e1_punctured ↦ vec (branch b₁ b)) W := by
  let a : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (-1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)
  let c : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (1 : ℂ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)
  have hvec : ∀ τ, vec τ = τ • a + c := fun τ ↦ by
    simp only [vec, a, c, TensorProduct.smul_tmul', smul_eq_mul, mul_neg, mul_one]
  let G : ℂ → Fin (Module.finrank ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) → ℂ := fun z ↦
    branch b₁ z • d1_coord _ a + d1_coord _ c
  have hG : d1_coord _ ∘ (fun b : e1_punctured ↦ vec (branch b₁ b)) = G ∘ Subtype.val := by
    funext b
    simp only [Function.comp_apply, hvec, map_add, map_smul, G]
  intro b hb
  show ContMDiffWithinAt _ _ _ (d1_coord _ ∘ fun b : e1_punctured ↦ vec (branch b₁ b)) W b
  rw [hG]
  have hGd : ContDiffAt ℂ ω G b :=
    ((branch_contDiffAt b₁ (hWO hb)).smul contDiffAt_const).add contDiffAt_const
  exact (hGd.contMDiffAt.comp b contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt

theorem exists_nbhd (b₁ : e1_punctured) :
    ∃ W : Set e1_punctured, IsOpen W ∧ IsSimplyConnected W ∧ b₁ ∈ W ∧ W ⊆ nbhd b₁ :=
  d1per_exists_simplyConnected_nhds ℂ (isOpen_nbhd b₁) (mem_nbhd_self b₁)

theorem holomorphic (p : ℤ) : localSystem.IsHolomorphicSubbundle ℂ (hodgeF p) := by
  intro b₁
  obtain ⟨W, hWo, hW, hb₁, hWO⟩ := exists_nbhd b₁
  refine ⟨W, hW, hb₁, hWo, ?_⟩
  by_cases hp0 : p ≤ 0
  · let bas := (Pi.basisFun ℚ (Fin 2)).baseChange ℂ
    refine ⟨2, fun i ↦ localSystem.flatSection W hW ⟨b₁, hb₁⟩ (bas i), fun i ↦ ?_, ?_⟩
    · show ContMDiffOn _ _ _ _ _
      exact contMDiffOn_const.congr fun b hb ↦ by
        rw [Function.comp_apply,
          localSystem.d1conn_flatCoord_flatSection W hW ⟨b₁, hb₁⟩ _ b hb]
    · intro b hb
      let e := (localSystem.flatTransport W hW ⟨b, hb⟩ ⟨b₁, hb₁⟩).symm
      have hs : (fun i ↦ localSystem.flatSection W hW ⟨b₁, hb₁⟩ (bas i) b) = bas.map e := by
        funext i
        rw [Module.Basis.map_apply]
        simp only [d1_LocalSystem.flatSection, hb, dite_true]
        rfl
      rw [hs, hodgeF, filt_of_le_zero _ hp0]
      exact ⟨(bas.map e).linearIndependent, (bas.map e).span_eq⟩
  by_cases hp1 : p = 1
  · subst hp1
    refine ⟨1, fun _ b ↦ vec (ell b), fun _ ↦ ?_, fun b _ ↦ ?_⟩
    · exact d1per_isHolomorphicOn_congr ℂ (vec_holomorphicOn b₁ W hWO)
        fun b hb ↦ flatCoord_vec b₁ W hW hWO hb₁ hb
    · refine ⟨linearIndependent_unique_iff.2 (vec_ne_zero _), ?_⟩
      rw [hodgeF, filt_one, Set.range_const]
  · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun b _ ↦ ⟨linearIndependent_empty_type, ?_⟩⟩
    rw [hodgeF, filt_of_two_le _ (by omega)]
    simp

theorem transversal : localSystem.IsTransversal ℂ hodgeF := by
  intro U hU hUo b₀ p s _ hs b v
  by_cases hp : p ≤ 1
  · rw [hodgeF, filt_of_le_zero _ (by omega)]
    exact Submodule.mem_top
  · have hzero : ∀ x ∈ U, localSystem.flatCoord U hU b₀ s x = (fun _ ↦ 0) x := fun x hx ↦ by
      have h := hs ⟨x, hx⟩
      rw [hodgeF, filt_of_two_le _ (by omega), Submodule.mem_bot] at h
      rw [d1per_flatCoord_of_mem localSystem U hU b₀ s hx]
      exact (congrArg _ h).trans (map_zero _)
    have hd := d1per_flatDeriv_congr (E := ℂ) hUo b.2 hzero v
    have h0 : d1_flatDeriv ℂ (fun _ : e1_punctured ↦ (0 : localSystem.cFiber b₀)) b v = 0 := by
      unfold d1_flatDeriv
      rw [show d1_coord _ ∘ (fun _ : e1_punctured ↦ (0 : localSystem.cFiber b₀)) = fun _ ↦ 0 from
        funext fun _ ↦ map_zero _, mfderiv_const]
      erw [zero_apply]
      exact map_zero _
    rw [d1_LocalSystem.connection, hd, h0, map_zero]
    exact Submodule.zero_mem _

/-- **The Tate variation** over `Δ*`: the Tate local system, `F¹_t = ℂ·(-ℓ(t), 1)`, and the
flat symplectic form.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V; Carlson--
Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1 and ch. 13; Schmid, Invent.
Math. 22 (1973), §4. -/
def tateVHS : d1_PolarizedVHS ℂ e1_punctured where
  L := localSystem
  weight := 1
  F := hodgeF
  Q _ := d1_sympForm
  holomorphic := holomorphic
  transversal := transversal
  flat _ _ γ x y := sympForm_shear (winding γ) x y
  polarized b := filt_polarized (ell_im_pos b)

example : tateVHS.weight = 1 := rfl

/-! ### The Tate frame -/

theorem exists_ell_cover (z : ℍ) : ∃ k : ℤ, ell (e1_cover z) = z + k := by
  have hexp : exp (Complex.log (e1_cover z)) = exp (2 * Real.pi * I * z) := by
    rw [exp_log (coe_ne_zero _)]
    show Complex.exp (2 * Real.pi * I * z / ((1 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_one, div_one]
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨k, ?_⟩
  rw [ell, hk, div_eq_iff two_pi_I_ne_zero']
  ring

/-- The integer `ℓ(e^{2πiz}) - z`.
Source: Ahlfors, *Complex Analysis*, ch. 3, §2.4. -/
def kInt (z : ℍ) : ℤ := (exists_ell_cover z).choose

example (z : ℍ) : ℤ := kInt z

theorem ell_cover (z : ℍ) : ell (e1_cover z) = z + kInt z := (exists_ell_cover z).choose_spec

/-- The winding number of the image of a path in `ℍ`. -/
theorem winding_cover {z z' : ℍ} (P : Path z z') {b b' : e1_punctured} (R : Path b b')
    (hR : ∀ t, R t = e1_cover (P t)) :
    (winding (.mk R) : ℂ) = (z' - ell b') - (z - ell b) := by
  let Γ : C(unitInterval, ℂ) := ⟨fun t ↦ 2 * Real.pi * I * (P t : ℂ),
    continuous_const.mul (UpperHalfPlane.continuous_coe.comp P.continuous)⟩
  have hΓ : ∀ t, exp (Γ t) = R t := fun t ↦ by
    rw [hR t]
    show _ = Complex.exp (2 * Real.pi * I * (P t : ℂ) / ((1 : ℝ) : ℂ))
    rw [Complex.ofReal_one, div_one]
    rfl
  have h := winding_mul_eq R Γ hΓ
  have h0 : Γ 0 = 2 * Real.pi * I * z := by
    show 2 * Real.pi * I * ((P 0 : ℍ) : ℂ) = _
    rw [P.source]
  have h1 : Γ 1 = 2 * Real.pi * I * z' := by
    show 2 * Real.pi * I * ((P 1 : ℍ) : ℂ) = _
    rw [P.target]
  rw [h0, h1, ← ell_mul b, ← ell_mul b'] at h
  have h2 := two_pi_I_ne_zero'
  apply mul_right_cancel₀ h2
  rw [h]
  ring

theorem winding_loop (z₀ : ℍ) : winding (Path.Homotopic.Quotient.mk (e1_loop z₀)) = 1 := by
  have h := winding_cover (PathConnectedSpace.somePath z₀ ((1 : ℝ) +ᵥ z₀)) (e1_loop z₀)
    (fun _ ↦ rfl)
  rw [UpperHalfPlane.coe_vadd] at h
  have h' : (winding (Path.Homotopic.Quotient.mk (e1_loop z₀)) : ℂ) = ((1 : ℤ) : ℂ) := by
    rw [h]; push_cast; ring
  exact_mod_cast h'

theorem conj_shear (k m : ℤ) : (shearEquiv k).conj (shear m) = shear m := by
  rw [LinearEquiv.conj_apply]
  show shear k ∘ₗ shear m ∘ₗ shear (-k) = shear m
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← shear_add, ← shear_add]
  congr 1
  ring

/-- **The Tate frame** of `tateVHS` at `z₀`: the shear by `ℓ(e^{2πiz₀}) - z₀`.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V; Carlson--
Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 13. -/
def frame (z₀ : ℍ) : tateVHS.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  shearEquiv (kInt z₀)

example (z₀ : ℍ) (x : Fin 2 → ℚ) : frame z₀ x = shear (kInt z₀) x := rfl

theorem isTateFrame (z₀ : ℍ) : e1_IsTateFrame tateVHS z₀ (frame z₀) := by
  constructor
  · show (shearEquiv (kInt z₀)).conj (shear (winding (.mk (e1_loop z₀)))) = e1_tateT
    rw [winding_loop, conj_shear, shear_one]
  · intro z
    set γ := Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath z z₀).map e1_cover.continuous)
    have hw := winding_cover (PathConnectedSpace.somePath z z₀)
      ((PathConnectedSpace.somePath z z₀).map e1_cover.continuous) (fun _ ↦ rfl)
    show ((filt (ell (e1_cover z)) 1).map
        (LinearEquiv.baseChange ℚ ℂ _ _ (localSystem.transport γ)).toLinearMap).map
        (LinearMap.baseChange ℂ (shear (kInt z₀))) = _
    rw [filt_one, map_span_singleton, map_span_singleton]
    show ℂ ∙ LinearMap.baseChange ℂ (shear (kInt z₀))
      (LinearMap.baseChange ℂ (shear (winding γ)) (vec (ell (e1_cover z)))) = _
    have hz : ell (e1_cover z) - (winding γ : ℂ) - (kInt z₀ : ℂ) = z := by
      rw [hw, ell_cover, ell_cover]; ring
    rw [shear_vec, shear_vec, hz]
    rfl

theorem tateVHS_exists :
    ∃ V : d1_PolarizedVHS ℂ e1_punctured, V.weight = 1 ∧ (∀ b, V.F 0 b = ⊤) ∧
      ∀ z₀ : ℍ, ∃ e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ), e1_IsTateFrame V z₀ e :=
  ⟨tateVHS, rfl, fun b ↦ filt_of_le_zero (ell b) le_rfl, fun z₀ ↦ ⟨frame z₀, isTateFrame z₀⟩⟩

end LimitMixedHodgeTate

end HodgeLean.Foundations.Program
