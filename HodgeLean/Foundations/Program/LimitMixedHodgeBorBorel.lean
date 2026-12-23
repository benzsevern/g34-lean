module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBorSchwarzPick
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorSiegel
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorPeriod
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorCaratheodory

@[expose] public section

/-!
# Borel's lemma and quasi-unipotence in weight one

Track E1, stage BOR. Let `V` be an effective weight-one polarized variation over
`Δ*`, `Φ` its lifted period map on `ℍ` with reference point `z₀`, `T` the monodromy and `K_z` the
Hodge norm of `Φ(z)¹` on the reference fibre (`e1bor_hodgeNorm`).

* **Distance decreasing** (`e1bor_hodgeNorm_le_exp_dist`): for a real vector `v`,
  `K_{z₂}(v) ≤ exp d(z₁, z₂) · K_{z₁}(v)`. Choose a real Lagrangian `L` through `σa - a`, where
  `a = v¹` at `Φ(z₂)`; then `z ↦ Q(v, π_z v)` (`π_z` the projection onto `Φ(z)¹` along `L`) is a
  holomorphic map `ℍ → ℍ` whose imaginary part equals `K_{z₂}(v)` at `z₂` and is at most
  `K_z(v)` everywhere, and Schwarz--Pick applies. This is the Carathéodory route: the functions
  `F ↦ Q(v, π_F v)` are the holomorphic maps from Siegel space to `ℍ` that compute the Hodge norm,
  and the pseudodistance `sup |log Im f(F₁) - log Im f(F₂)|` over them is non-increasing under
  the period map. It is shorter in Lean than the Kobayashi route, which would need a disc
  through every pair of points.
* **Equivariance**: `Φ(z + 1) = T⁻¹ Φ(z)` gives `K_{z+n}(v) = K_z(Tⁿ v)`.
* Hence `K_z(Tⁿ w) ≤ (1 + n / Im z)² K_z(w)` and `K_z(w) ≤ (1 + n / Im z)² K_z(Tⁿ w)` for all
  `w`: the monodromy grows at most linearly in the Hodge norm. An eigenvalue `μ` then has
  `|μ|^{±n} ≤ 1 + n / Im z` for all `n`, so `|μ| = 1` (**Borel's lemma**); and if `Tᵐ` is
  unipotent, `‖Tᵐⁿ v‖` growing at most linearly forces `(Tᵐ - 1)² = 0`.

The relation `Φ(z + 1) = T⁻¹ Φ(z)` (`e1_periodMap_vadd`, stage TOP2) is a hypothesis of the
statements here (`hvadd`).
-/

noncomputable section

open CategoryTheory Manifold Filter Topology Set Module
open scoped TensorProduct ContDiff UpperHalfPlane ComplexConjugate

namespace HodgeLean.Foundations.Program

open HodgeBlocks


section VHS

variable (V : d1_PolarizedVHS ℂ e1_punctured)

theorem e1bor_polarized_one (hw : V.weight = 1) (b : e1_punctured) :
    d1_IsPolarizedFiltration 1 (V.Q b) (fun p ↦ V.F p b) :=
  hw ▸ V.polarized b

theorem e1bor_antisymm (hw : V.weight = 1) (b : e1_punctured) :
    ∀ x y, V.Q b x y = -V.Q b y x := fun x y ↦ by
  simpa using (e1bor_polarized_one V hw b).symm x y

/-- The fibre `F¹_b` of an effective weight-one variation is a Siegel point. -/
theorem e1bor_siegel_fiber (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (b : e1_punctured) :
    e1bor_IsSiegelPoint (V.Q b) (V.F 1 b) where
  isCompl := by simpa using (e1bor_polarized_one V hw b).hodge.isCompl 1
  isotropic x hx y hy := (e1bor_polarized_one V hw b).riemann_first 1 x hx y (by simpa using hy)
  pos x hx h0' := by
    have h := (e1bor_polarized_one V hw b).riemann_second 1 0 (by norm_num) x
      (by
        rw [d1hs_hodgePiece_of_eq (by norm_num)]
        refine ⟨hx, ?_⟩
        simp only [h0 b]
        exact ⟨sigmaQ _ x, Submodule.mem_top, sigmaQ_involutive _ x⟩) h0'
    simpa [Iexp, e1bor_hq] using h

variable (z₀ : ℍ)

theorem e1bor_liftTransport_isometry (z : ℍ) (x y : V.L.fiber (e1_cover z)) :
    V.Q (e1_cover z₀) (e1_liftTransport V z₀ z x) (e1_liftTransport V z₀ z y) =
      V.Q (e1_cover z) x y :=
  V.flat _ _ _ x y

theorem e1bor_monodromy_isometry (x y : V.L.fiber (e1_cover z₀)) :
    V.Q (e1_cover z₀) (e1_monodromy V z₀ x) (e1_monodromy V z₀ y) = V.Q (e1_cover z₀) x y :=
  V.flat _ _ _ x y

theorem e1bor_monodromy_symm_isometry (x y : V.L.fiber (e1_cover z₀)) :
    V.Q (e1_cover z₀) ((e1_monodromy V z₀).symm x) ((e1_monodromy V z₀).symm y) =
      V.Q (e1_cover z₀) x y := by
  rw [← e1bor_monodromy_isometry V z₀, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Each `Φ(z)¹` is a Siegel point of the reference fibre. -/
theorem e1bor_siegel_periodMap (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z : ℍ) :
    e1bor_IsSiegelPoint (V.Q (e1_cover z₀)) (e1_periodMap V z₀ z 1) :=
  (e1bor_siegel_fiber V hw h0 (e1_cover z)).map (e1_liftTransport V z₀ z)
    (e1bor_liftTransport_isometry V z₀ z)

end VHS

section Lipschitz

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ) (hw : V.weight = 1)
  (h0 : ∀ b, V.F 0 b = ⊤)

/-- The Hodge norm of `Φ(z)¹` on the reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4 (Hodge norms of flat sections along the lifted
period map). -/
abbrev e1bor_K (z : ℍ) (x : V.L.cFiber (e1_cover z₀)) : ℝ :=
  e1bor_hodgeNorm (e1bor_siegel_periodMap V z₀ hw h0 z) x

example (z : ℍ) : e1bor_K V z₀ hw h0 z 0 = 0 := by
  simp [e1bor_K, e1bor_hodgeNorm, e1bor_hq]

include hw h0 in
/-- **The period map decreases distances**, read on Hodge norms: for a real vector `v` of the
reference fibre, `K_{z₂}(v) ≤ exp d(z₁, z₂) · K_{z₁}(v)`.
Source: Borel, J. Differential Geom. 6 (1972), Lemma 4.4 (via the Carathéodory functions of
Siegel space); Griffiths--Schmid, Acta Math. 123 (1969), §9 (distance decreasing property);
Schmid, Invent. Math. 22 (1973), Lemma 4.5. -/
theorem e1bor_hodgeNorm_le_exp_dist (z₁ z₂ : ℍ) {v : V.L.cFiber (e1_cover z₀)}
    (hv : sigmaQ _ v = v) :
    e1bor_K V z₀ hw h0 z₂ v ≤ Real.exp (dist z₁ z₂) * e1bor_K V z₀ hw h0 z₁ v := by
  set hS := e1bor_siegel_periodMap V z₀ hw h0
  have hQ := e1bor_antisymm V hw (e1_cover z₀)
  have hnd := (e1bor_polarized_one V hw (e1_cover z₀)).nondegenerate
  by_cases hv0 : v = 0
  · subst hv0
    have h1 : ∀ z, e1bor_K V z₀ hw h0 z 0 = 0 := fun z ↦ by
      simp [e1bor_K, e1bor_hodgeNorm, e1bor_hq]
    rw [h1, h1, mul_zero]
  set a := (hS z₂).p1 v
  have hu : sigmaQ _ (sigmaQ _ a - a) = -(sigmaQ _ a - a) := by
    rw [map_sub, sigmaQ_involutive, neg_sub]
  obtain ⟨L, huL, hL⟩ := e1bor_exists_realLagrangian_of_anti hQ hnd hu
  have hc : ∀ z, IsCompl (e1_periodMap V z₀ z 1) L := fun z ↦ (hS z).isCompl_realLagrangian hL
  set π : ℍ → V.L.cFiber (e1_cover z₀) := fun z ↦ (e1_periodMap V z₀ z 1).projection L (hc z) v
  have hπmem : ∀ z, π z ∈ e1_periodMap V z₀ z 1 := fun z ↦ Submodule.projection_apply_mem _ _
  have hπL : ∀ z, v - π z ∈ L := fun z ↦ e1bor_sub_proj_mem (hc z) v
  have heq := e1bor_hq_eq_hodgeNorm hQ (hS z₂) hL hv huL
  have hvL : v ∉ L := by
    intro hvL
    have h1 : π z₂ = 0 := Submodule.projection_apply_of_mem_right _ hvL
    have h2 : (2 : ℂ) • a = 0 := heq.1.symm.trans h1
    have ha0 : a = 0 := by
      rwa [smul_eq_zero, or_iff_right (two_ne_zero' ℂ)] at h2
    have hva : v = a + sigmaQ _ a := by rw [← (hS z₂).sub_p1_of_real hv]; abel
    exact hv0 (by rw [hva, ha0, map_zero, add_zero])
  have hπ0 : ∀ z, π z ≠ 0 := fun z h ↦ hvL (by simpa [h] using hπL z)
  have him : ∀ z, ((V.Q (e1_cover z₀)).baseChange ℂ v (π z)).im =
      e1bor_hq (V.Q (e1_cover z₀)) (π z) / 2 := fun z ↦
    e1bor_im_siegelFun hQ hL hv (hπL z) (by rw [add_sub_cancel])
  have hpos : ∀ z, 0 < ((V.Q (e1_cover z₀)).baseChange ℂ v (π z)).im := fun z ↦ by
    rw [him]
    exact half_pos ((hS z).pos _ (hπmem z) (hπ0 z))
  let f : ℍ → ℍ := fun z ↦ ⟨(V.Q (e1_cover z₀)).baseChange ℂ v (π z), hpos z⟩
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)) :=
    e1bor_mdifferentiable_projection (fun z ↦ e1_periodMap V z₀ z 1)
      (e1bor_periodMap_holomorphicFamily V z₀ 1) L hc ((V.Q (e1_cover z₀)).baseChange ℂ v) v
  have key := e1bor_im_le_exp_dist_mul_im hf z₁ z₂
  have hf₂ : (f z₂).im = e1bor_K V z₀ hw h0 z₂ v := by
    change ((V.Q (e1_cover z₀)).baseChange ℂ v (π z₂)).im = _
    rw [him]
    simp only [π]
    rw [heq.1, heq.2]
    ring
  have hf₁ : (f z₁).im ≤ e1bor_K V z₀ hw h0 z₁ v := by
    change ((V.Q (e1_cover z₀)).baseChange ℂ v (π z₁)).im ≤ _
    rw [him]
    have := e1bor_hq_le_hodgeNorm hQ (hS z₁) hL hv (hπmem z₁) (hπL z₁) (by rw [add_sub_cancel])
    linarith
  rw [← hf₂]
  exact key.trans (mul_le_mul_of_nonneg_left hf₁ (Real.exp_pos _).le)

variable (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
  (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))

theorem e1bor_baseChange_symm_T (x : V.L.cFiber (e1_cover z₀)) :
    LinearEquiv.baseChange ℚ ℂ _ _ (e1_monodromy V z₀).symm ((e1_T V z₀).baseChange ℂ x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp [LinearEquiv.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

include hvadd in
/-- **Equivariance.** `K_{z+1}(x) = K_z(T x)`, from `Φ(z + 1) = T⁻¹ Φ(z)`. -/
theorem e1bor_K_vadd_one (z : ℍ) (x : V.L.cFiber (e1_cover z₀)) :
    e1bor_K V z₀ hw h0 ((1 : ℝ) +ᵥ z) x = e1bor_K V z₀ hw h0 z ((e1_T V z₀).baseChange ℂ x) := by
  have h := e1bor_hodgeNorm_map (e1_monodromy V z₀).symm (e1bor_monodromy_symm_isometry V z₀)
    (e1bor_siegel_periodMap V z₀ hw h0 z) (e1bor_siegel_periodMap V z₀ hw h0 ((1 : ℝ) +ᵥ z))
    (hvadd z) ((e1_T V z₀).baseChange ℂ x)
  rwa [e1bor_baseChange_symm_T] at h

include hvadd in
theorem e1bor_K_vadd_nat (n : ℕ) (z : ℍ) (x : V.L.cFiber (e1_cover z₀)) :
    e1bor_K V z₀ hw h0 ((n : ℝ) +ᵥ z) x =
      e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ x) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_vadd, pow_zero, LinearMap.baseChange_one]
    rfl
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) +ᵥ z = (1 : ℝ) +ᵥ ((n : ℝ) +ᵥ z) by
      rw [vadd_vadd]; push_cast; ring_nf, e1bor_K_vadd_one V z₀ hw h0 hvadd, ih, pow_succ,
      LinearMap.baseChange_mul]
    rfl

theorem e1bor_baseChange_real (f : Module.End ℚ (V.L.fiber (e1_cover z₀)))
    {x : V.L.cFiber (e1_cover z₀)} (hx : sigmaQ _ x = x) :
    sigmaQ _ (f.baseChange ℂ x) = f.baseChange ℂ x := by
  rw [← e1bor_baseChange_sigma, hx]

include hvadd in
/-- **Linear growth of the monodromy in the Hodge norm**, real vectors. -/
theorem e1bor_K_pow_le_real (n : ℕ) (z : ℍ) {x : V.L.cFiber (e1_cover z₀)}
    (hx : sigmaQ _ x = x) :
    e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ x) ≤
        (1 + n / z.im) ^ 2 * e1bor_K V z₀ hw h0 z x ∧
      e1bor_K V z₀ hw h0 z x ≤
        (1 + n / z.im) ^ 2 * e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ x) := by
  have hb := e1bor_exp_dist_vadd_le z n
  rw [abs_of_nonneg (Nat.cast_nonneg n)] at hb
  have hK := (e1bor_siegel_periodMap V z₀ hw h0 z).hodgeNorm_nonneg
    (e1bor_antisymm V hw (e1_cover z₀))
  have hK' := (e1bor_siegel_periodMap V z₀ hw h0 ((n : ℝ) +ᵥ z)).hodgeNorm_nonneg
    (e1bor_antisymm V hw (e1_cover z₀))
  have h1 := e1bor_hodgeNorm_le_exp_dist V z₀ hw h0 z ((n : ℝ) +ᵥ z) hx
  have h2 := e1bor_hodgeNorm_le_exp_dist V z₀ hw h0 ((n : ℝ) +ᵥ z) z hx
  rw [e1bor_K_vadd_nat V z₀ hw h0 hvadd] at h1 h2
  rw [UpperHalfPlane.dist_comm] at h2
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_right hb (hK x))
  · refine h2.trans (mul_le_mul_of_nonneg_right hb ?_)
    exact hK _

include hvadd in
/-- **Linear growth of the monodromy in the Hodge norm**, all vectors. -/
theorem e1bor_K_pow_le (n : ℕ) (z : ℍ) (w : V.L.cFiber (e1_cover z₀)) :
    e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ w) ≤
        (1 + n / z.im) ^ 2 * e1bor_K V z₀ hw h0 z w ∧
      e1bor_K V z₀ hw h0 z w ≤
        (1 + n / z.im) ^ 2 * e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ w) := by
  have hQ := e1bor_antisymm V hw (e1_cover z₀)
  set hS := e1bor_siegel_periodMap V z₀ hw h0 z
  set σ := sigmaQ (V.L.fiber (e1_cover z₀))
  set a := (1 / 2 : ℂ) • (w + σ w)
  set b := (-(Complex.I / 2)) • (w - σ w)
  have ha : σ a = a := by
    simp only [a, LinearMap.map_smulₛₗ, map_add, sigmaQ_involutive, σ]
    rw [add_comm (sigmaQ _ w)]
    congr 1
    simp [map_ofNat]
  have hb : σ b = b := by
    simp only [b, LinearMap.map_smulₛₗ, map_sub, sigmaQ_involutive, σ]
    rw [← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp [map_div₀, map_ofNat, neg_div]
  have hw' : w = a + Complex.I • b := by
    simp only [a, b, smul_smul]
    rw [show Complex.I * -(Complex.I / 2) = 1 / 2 by
      rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring, smul_sub, smul_add]
    module
  have hTw : (e1_T V z₀ ^ n).baseChange ℂ w =
      (e1_T V z₀ ^ n).baseChange ℂ a + Complex.I • (e1_T V z₀ ^ n).baseChange ℂ b := by
    rw [hw', map_add, LinearMap.map_smul _ Complex.I b]
  have hra := e1bor_baseChange_real V z₀ (e1_T V z₀ ^ n) ha
  have hrb := e1bor_baseChange_real V z₀ (e1_T V z₀ ^ n) hb
  have ea := e1bor_K_pow_le_real V z₀ hw h0 hvadd n z ha
  have eb := e1bor_K_pow_le_real V z₀ hw h0 hvadd n z hb
  have hsplit : e1bor_K V z₀ hw h0 z w = e1bor_K V z₀ hw h0 z a + e1bor_K V z₀ hw h0 z b := by
    rw [hw']; exact hS.hodgeNorm_add_I_smul hQ ha hb
  have hsplit' : e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ w) =
      e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ a) +
        e1bor_K V z₀ hw h0 z ((e1_T V z₀ ^ n).baseChange ℂ b) := by
    rw [hTw]; exact hS.hodgeNorm_add_I_smul hQ hra hrb
  rw [hsplit, hsplit']
  constructor <;> nlinarith [ea.1, ea.2, eb.1, eb.2]

end Lipschitz

section Growth

/-- A sequence growing exponentially eventually beats a linear one. -/
theorem e1bor_le_one_of_pow_le {r y : ℝ} (h : ∀ n : ℕ, r ^ n ≤ 1 + n / y) :
    r ≤ 1 := by
  by_contra hr
  push Not at hr
  have t1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have t2 : Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hr)
  have t3 := t2.add (t1.const_mul y⁻¹)
  rw [mul_zero, add_zero] at t3
  obtain ⟨n, hn⟩ := (t3.eventually (gt_mem_nhds one_pos)).exists
  have hrn : 0 < r ^ n := pow_pos (by linarith) n
  have := h n
  have h2 : (r ^ n)⁻¹ * (1 + n / y) < 1 := by
    rw [mul_add, mul_one]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hn
  rw [inv_mul_lt_iff₀ hrn, mul_one] at h2
  linarith

/-- A quartic with positive leading coefficient is somewhere positive on `ℕ`. -/
theorem e1bor_exists_quartic_pos {A B C D E : ℝ} (hA : 0 < A) :
    ∃ n : ℕ, 0 < A * n ^ 4 + B * n ^ 3 + C * n ^ 2 + D * n + E := by
  have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have t := (((((tendsto_const_nhds (x := A)).add (hi.const_mul B)).add
    ((hi.pow 2).const_mul C)).add ((hi.pow 3).const_mul D)).add ((hi.pow 4).const_mul E))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at t
  obtain ⟨n, hn, hn1⟩ := ((t.eventually (lt_mem_nhds hA)).and (eventually_ge_atTop 1)).exists
  refine ⟨n, ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h4 : 0 < (n : ℝ) ^ 4 := by positivity
  have key : A * n ^ 4 + B * n ^ 3 + C * n ^ 2 + D * n + E =
      (n : ℝ) ^ 4 * (A + B * (n : ℝ)⁻¹ + C * ((n : ℝ)⁻¹) ^ 2 + D * ((n : ℝ)⁻¹) ^ 3 +
        E * ((n : ℝ)⁻¹) ^ 4) := by
    field_simp
  rw [key]
  exact mul_pos h4 (by linarith)

end Growth

section Borel

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ) (hw : V.weight = 1)
  (h0 : ∀ b, V.F 0 b = ⊤)
  (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
    (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
include hw h0 hvadd

/-- **Borel's lemma in weight one.** Every eigenvalue of the monodromy has absolute value one.
Source: Borel, J. Differential Geom. 6 (1972), Lemma 4.5; Schmid, Invent. Math. 22 (1973),
Lemma 4.5; Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
theorem e1bor_eigenvalue_norm :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((e1_T V z₀).baseChange ℂ) μ → ‖μ‖ = 1 := by
  intro μ hμ
  obtain ⟨w, hwv⟩ := hμ.exists_hasEigenvector
  have hw0 : w ≠ 0 := hwv.2
  have hpow : ∀ n : ℕ, (e1_T V z₀ ^ n).baseChange ℂ w = μ ^ n • w := fun n ↦ by
    rw [LinearMap.baseChange_pow]; exact hwv.pow_apply n
  have hS := e1bor_siegel_periodMap V z₀ hw h0 z₀
  have hQ := e1bor_antisymm V hw (e1_cover z₀)
  have hK : 0 < e1bor_K V z₀ hw h0 z₀ w := hS.hodgeNorm_pos hQ hw0
  have hsm : ∀ n : ℕ, e1bor_K V z₀ hw h0 z₀ (μ ^ n • w) =
      (‖μ‖ ^ n) ^ 2 * e1bor_K V z₀ hw h0 z₀ w := fun n ↦ by
    rw [e1bor_K, hS.hodgeNorm_smul, Complex.normSq_eq_norm_sq, norm_pow]
  have hy := z₀.im_pos
  have hup : ∀ n : ℕ, ‖μ‖ ^ n ≤ 1 + n / z₀.im := fun n ↦ by
    have h := (e1bor_K_pow_le V z₀ hw h0 hvadd n z₀ w).1
    rw [hpow, hsm] at h
    have h' : (‖μ‖ ^ n) ^ 2 ≤ (1 + n / z₀.im) ^ 2 := le_of_mul_le_mul_right h hK
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h'
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have h := (e1bor_K_pow_le V z₀ hw h0 hvadd 1 z₀ w).2
    rw [hpow, hsm] at h
    simp at h
    linarith
  have hlow : ∀ n : ℕ, ‖μ‖⁻¹ ^ n ≤ 1 + n / z₀.im := fun n ↦ by
    have h := (e1bor_K_pow_le V z₀ hw h0 hvadd n z₀ w).2
    rw [hpow, hsm] at h
    have hm : 0 < ‖μ‖ ^ n := pow_pos (norm_pos_iff.mpr hμ0) n
    have h' : 1 ≤ (1 + n / z₀.im) ^ 2 * (‖μ‖ ^ n) ^ 2 := by
      have h3 : 1 * e1bor_K V z₀ hw h0 z₀ w ≤
          ((1 + n / z₀.im) ^ 2 * (‖μ‖ ^ n) ^ 2) * e1bor_K V z₀ hw h0 z₀ w := by
        rw [one_mul, mul_assoc]; exact h
      exact le_of_mul_le_mul_right h3 hK
    have h'' : (‖μ‖⁻¹ ^ n) ^ 2 ≤ (1 + n / z₀.im) ^ 2 := by
      rw [inv_pow, inv_pow, ← one_div, div_le_iff₀ (by positivity)]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h''
  have h1 := e1bor_le_one_of_pow_le hup
  have h2 := e1bor_le_one_of_pow_le hlow
  have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  rw [inv_le_one₀ hpos] at h2
  linarith

omit hw h0 hvadd in
theorem e1bor_one_tmul_real (u : V.L.fiber (e1_cover z₀)) :
    sigmaQ _ ((1 : ℂ) ⊗ₜ[ℚ] u) = (1 : ℂ) ⊗ₜ[ℚ] u := by
  change sigmaQR _ _ = _
  rw [sigmaQ_tmul, map_one]

omit hw h0 hvadd in
theorem e1bor_one_tmul_qsmul (q : ℚ) (u : V.L.fiber (e1_cover z₀)) :
    (1 : ℂ) ⊗ₜ[ℚ] (q • u) = ((q : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] u) := by
  rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ q]
  congr 1

/-- **The monodromy theorem in weight one, index part.** If `Tᵐ` is unipotent then
`(Tᵐ - 1)² = 0`: otherwise `‖Tᵐⁿ v‖` would grow quadratically in `n` in a fixed Hodge norm.
Source: Grothendieck, SGA 7 I, Exposé IX, §3 (`(Tᵐ - 1)² = 0` for abelian varieties); Schmid,
Invent. Math. 22 (1973), Theorem 6.1 (`(Tᵐ - 1)^{w+1} = 0`); Landman, Trans. AMS 181 (1973). -/
theorem e1bor_unipotent_sq {m : ℕ} (hnil : IsNilpotent (e1_T V z₀ ^ m - 1)) :
    (e1_T V z₀ ^ m - 1) ^ 2 = 0 := by
  classical
  set T := e1_T V z₀
  set N := T ^ m - 1 with hN
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, (N ^ 2) v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  obtain ⟨k, hk⟩ := hnil
  have hex : ∃ j, (N ^ (j + 2)) v = 0 := ⟨k, by
    rw [pow_add, hk, zero_mul, LinearMap.zero_apply]⟩
  have hj₀ : Nat.find hex ≠ 0 := fun h ↦ hv (by simpa [h] using Nat.find_spec hex)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have h2 : (N ^ (j + 2)) v ≠ 0 := Nat.find_min hex (by omega)
  have h3 : (N ^ (j + 3)) v = 0 := by
    have := Nat.find_spec hex
    rwa [hj] at this
  set v' := (N ^ j) v
  have hN2 : (N ^ 2) v' ≠ 0 := by
    rw [← Module.End.mul_apply, ← pow_add, add_comm]; exact h2
  have hN3 : N ((N ^ 2) v') = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', ← Module.End.mul_apply, ← pow_add, add_comm]
    exact h3
  have hTm : T ^ m = N + 1 := by rw [hN, sub_add_cancel]
  -- the orbit of `v'` under `Tᵐ`
  have horb : ∀ n : ℕ, ((T ^ m) ^ n) v' =
      v' + (n : ℚ) • N v' + ((n : ℚ) * ((n : ℚ) - 1) / 2) • (N ^ 2) v' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hTm]
      simp only [LinearMap.add_apply, Module.End.one_apply, map_add, map_smul, hN3]
      rw [show N (N v') = (N ^ 2) v' by rw [pow_two, Module.End.mul_apply]]
      push_cast
      module
  -- complexify
  set x : V.L.cFiber (e1_cover z₀) := (1 : ℂ) ⊗ₜ[ℚ] v'
  set y1 : V.L.cFiber (e1_cover z₀) := (1 : ℂ) ⊗ₜ[ℚ] N v'
  set y2 : V.L.cFiber (e1_cover z₀) := (1 : ℂ) ⊗ₜ[ℚ] (N ^ 2) v'
  have hx := e1bor_one_tmul_real V z₀ v'
  have hy1 := e1bor_one_tmul_real V z₀ (N v')
  have hy2 := e1bor_one_tmul_real V z₀ ((N ^ 2) v')
  have hcx : ∀ n : ℕ, (T ^ (m * n)).baseChange ℂ x =
      (x + ((n : ℝ) : ℂ) • y1) + (((n : ℝ) * ((n : ℝ) - 1) / 2 : ℝ) : ℂ) • y2 := by
    intro n
    simp only [x, LinearMap.baseChange_tmul, pow_mul, horb, TensorProduct.tmul_add,
      e1bor_one_tmul_qsmul, y1, y2]
    push_cast
    rfl
  set hS := e1bor_siegel_periodMap V z₀ hw h0 z₀
  have hQ := e1bor_antisymm V hw (e1_cover z₀)
  have hKy2 : 0 < e1bor_K V z₀ hw h0 z₀ y2 := by
    refine hS.hodgeNorm_pos hQ fun h ↦ hN2 ?_
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ _ _).mp h
  set Kx := e1bor_K V z₀ hw h0 z₀ x
  set Ky1 := e1bor_K V z₀ hw h0 z₀ y1
  set Ky2 := e1bor_K V z₀ hw h0 z₀ y2
  set β1 := hS.beta x y1
  set β2 := hS.beta x y2
  set β3 := hS.beta y1 y2
  set τ := z₀.im
  have hexp : ∀ n : ℕ, e1bor_K V z₀ hw h0 z₀ ((T ^ (m * n)).baseChange ℂ x) =
      Kx + (n : ℝ) ^ 2 * Ky1 + 2 * n * β1 + ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 * Ky2 +
        2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) * (β2 + n * β3) := by
    intro n
    rw [hcx, e1bor_K, hS.hodgeNorm_add_real_smul hQ (e1bor_real_add_smul hx hy1 _) hy2,
      hS.hodgeNorm_add_real_smul hQ hx hy1, hS.beta_add_smul_left]
  obtain ⟨n, hn⟩ := e1bor_exists_quartic_pos (A := Ky2 / 4) (B := -(Ky2 / 2) + β3)
    (C := Ky2 / 4 + β2 - β3 + Ky1 - m ^ 2 * Kx / τ ^ 2) (D := -β2 + 2 * β1 - 2 * m * Kx / τ)
    (E := 0) (by linarith)
  have hb := (e1bor_K_pow_le V z₀ hw h0 hvadd (m * n) z₀ x).1
  rw [hexp] at hb
  have hτ : 0 < τ := z₀.im_pos
  have key : Ky2 / 4 * n ^ 4 + (-(Ky2 / 2) + β3) * n ^ 3 +
      (Ky2 / 4 + β2 - β3 + Ky1 - m ^ 2 * Kx / τ ^ 2) * n ^ 2 +
      (-β2 + 2 * β1 - 2 * m * Kx / τ) * n + 0 =
      (Kx + (n : ℝ) ^ 2 * Ky1 + 2 * n * β1 + ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 * Ky2 +
        2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) * (β2 + n * β3)) -
      (1 + ((m * n : ℕ) : ℝ) / τ) ^ 2 * Kx := by
    push_cast
    field_simp
    ring
  linarith

end Borel

end HodgeLean.Foundations.Program
