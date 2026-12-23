module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBorBorel
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorOrbit
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorLimit

@[expose] public section

/-!
# The weight-one limit Hodge filtration

Track E1, stage LIM1. For an effective weight-one variation over `Δ*` with
`Tᵐ` unipotent for some `m > 0`:

* `(T^{m₀} - 1)² = 0` for the least such `m₀` (`e1bor_unipotent_sq`), so the monodromy logarithm
  is `N = (T^{m₀} - 1)/m₀`, `N² = 0`, `N` is `Q`-skew with `Q(N·, N·) = 0`, and the twist is
  `exp(zN) = 1 + zN` (`e1bor_N_spec`, `e1bor_twist_eq`).
* A real Lagrangian `L` through `(im N)_ℂ` is killed by `N`; the twist `1 + zN` preserves
  complements of `L`, and the Siegel functions satisfy
  `Q(v, π_{Ψ(z)} v) = Q(v, π_{Φ(z)} v) + z Q(v, N v)`, while `Φ(z + m₀) = (1 - m₀N) Φ(z)` gives
  `Q(v, π_{Φ(z+m₀)} v) = Q(v, π_{Φ(z)} v) - m₀ Q(v, N v)`.
* The one-dimensional nilpotent orbit theorem (`e1bor_orbit_scalar`) then makes
  `Q(v, π_{Ψ(z)} v)` converge exponentially for every real `v`, and
  `e1bor_subspaceApprox_of_conv` gives the limit of `Ψ(z)¹` with error `O(e^{-2π Im z / m₀})`
  (`e1bor_untwisted_approx`).

The relation `Φ(z + 1) = T⁻¹ Φ(z)` (`e1_periodMap_vadd`, stage TOP2) and quasi-unipotence (from
Borel's lemma and Kronecker's theorem) are hypotheses here.
-/

noncomputable section

open CategoryTheory Manifold Filter Topology Set Module
open scoped TensorProduct ContDiff UpperHalfPlane ComplexConjugate Real

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section LogUnipotent

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

/-- If `(U - 1)² = 0`, the truncated logarithm is `U - 1`. -/
theorem e1bor_logUnipotent_eq {U : Module.End ℚ W} (hU : (U - 1) ^ 2 = 0) :
    e1_logUnipotent U = U - 1 := by
  unfold e1_logUnipotent
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [show i + 1 + 1 = 2 + i by ring, pow_add, hU, zero_mul, smul_zero]
  · intro h0
    have : finrank ℚ W = 0 := by simpa using h0
    have := Module.finrank_zero_iff.mp this
    exact (Subsingleton.elim _ _)

/-- The monodromy logarithm when `(Tᵐ - 1)² = 0` for every `m` with `Tᵐ` unipotent. -/
theorem e1bor_monodromyLog_eq {T : Module.End ℚ W} (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1))
    (hsq : ∀ m : ℕ, IsNilpotent (T ^ m - 1) → (T ^ m - 1) ^ 2 = 0) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ (T ^ m₀ - 1) ^ 2 = 0 ∧
      e1_monodromyLog T = ((m₀ : ℚ))⁻¹ • (T ^ m₀ - 1) := by
  classical
  unfold e1_monodromyLog
  rw [dite_eq_left_of_eq_true (eq_true hqu)]
  have hspec := Nat.find_spec hqu
  exact ⟨_, hspec.1, hsq _ hspec.2, by rw [e1bor_logUnipotent_eq (hsq _ hspec.2)]⟩

omit [FiniteDimensional ℚ W] in
/-- Skewness from isometry: if `(1 + m₀ N)ᵏ` preserves `Q` for `k = 1, 2` and `N² = 0`, then
`Q(Nx, y) + Q(x, Ny) = 0` and `Q(Nx, Ny) = 0`. -/
theorem e1bor_skew_of_isometry {Q : LinearMap.BilinForm ℚ W} {N : Module.End ℚ W} {m₀ : ℕ}
    (hm₀ : 0 < m₀) (hN2 : N ^ 2 = 0)
    (hiso : ∀ k : ℕ, ∀ x y, Q ((((1 : Module.End ℚ W) + (m₀ : ℚ) • N) ^ k) x)
      ((((1 : Module.End ℚ W) + (m₀ : ℚ) • N) ^ k) y) = Q x y) :
    (∀ x y, Q (N x) y + Q x (N y) = 0) ∧ ∀ x y, Q (N x) (N y) = 0 := by
  have hNN : ∀ x, N (N x) = 0 := fun x ↦ by
    rw [← Module.End.mul_apply, ← pow_two, hN2, LinearMap.zero_apply]
  have hm : (m₀ : ℚ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have key : ∀ x y, Q (N x) (N y) = 0 := by
    intro x y
    have h1 := hiso 1 x y
    have h2 := hiso 2 x y
    simp only [pow_one, pow_two, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
      LinearMap.smul_apply, map_add, map_smul, hNN, smul_zero, add_zero, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at h1 h2
    have : 2 * (m₀ : ℚ) ^ 2 * Q (N x) (N y) = 0 := by linear_combination h2 - 2 * h1
    simpa [hm] using this
  refine ⟨fun x y ↦ ?_, key⟩
  have h1 := hiso 1 x y
  simp only [pow_one, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, map_add,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, key] at h1
  have : (m₀ : ℚ) * (Q (N x) y + Q x (N y)) = 0 := by linear_combination h1
  simpa [hm] using this

end LogUnipotent

section Complex

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {Q : LinearMap.BilinForm ℚ W} {N : Module.End ℚ W}

omit [FiniteDimensional ℚ W] in
theorem e1bor_skew_baseChange (hskew : ∀ x y, Q (N x) y + Q x (N y) = 0) (x y : ℂ ⊗[ℚ] W) :
    Q.baseChange ℂ (N.baseChange ℂ x) y + Q.baseChange ℂ x (N.baseChange ℂ y) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, ← add_smul,
        hskew u w, zero_smul]
    | add y z hy hz =>
      simp only [map_add] at hy hz ⊢
      linear_combination hy + hz
  | add x z hx hz =>
    simp only [map_add, LinearMap.add_apply] at hx hz ⊢
    linear_combination hx + hz

omit [FiniteDimensional ℚ W] in
theorem e1bor_NN_baseChange (hNN : ∀ x y, Q (N x) (N y) = 0) (x y : ℂ ⊗[ℚ] W) :
    Q.baseChange ℂ (N.baseChange ℂ x) (N.baseChange ℂ y) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w => simp [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hNN u w]
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_zero]

/-- The twist `exp(c N) = 1 + c N` when `N² = 0` (and the dimension is not one). -/
theorem e1bor_twist_eq (hN2 : N ^ 2 = 0) (hdim : finrank ℂ (ℂ ⊗[ℚ] W) ≠ 1) (c : ℂ) :
    e1_twist N c = 1 + c • N.baseChange ℂ := by
  have hNc : (c • N.baseChange ℂ) ^ 2 = 0 := by
    rw [smul_pow, ← LinearMap.baseChange_pow, hN2, LinearMap.baseChange_zero, smul_zero]
  unfold e1_twist e1_expNil
  rcases Nat.lt_or_ge (finrank ℂ (ℂ ⊗[ℚ] W)) 2 with h | h
  · have h0 : finrank ℂ (ℂ ⊗[ℚ] W) = 0 := by omega
    have := Module.finrank_zero_iff.mp h0
    exact Subsingleton.elim _ _
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    rw [hn, add_comm, Finset.sum_range_succ', Finset.sum_range_succ']
    rw [Finset.sum_eq_zero fun j _ ↦ by
      rw [show j + 1 + 1 = 2 + j by ring, pow_add, hNc, zero_mul, smul_zero]]
    simp [add_comm]

omit [FiniteDimensional ℚ W] in
/-- The twist `g = 1 + t N` preserves complements of `L` when `N V ⊆ L` and `N L = 0`. -/
theorem e1bor_isCompl_map_twist {F L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hc : IsCompl F L)
    {Nc : Module.End ℂ (ℂ ⊗[ℚ] W)} (hNV : ∀ v, Nc v ∈ L) (t : ℂ) :
    IsCompl (F.map (1 + t • Nc)) L := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨f, hf, rfl⟩ hfL
    have hf' : f ∈ L := by
      have : f = (1 + t • Nc) f - t • Nc f := by
        simp [LinearMap.add_apply]
      rw [this]
      exact L.sub_mem hfL (L.smul_mem _ (hNV f))
    have : f = 0 := (Submodule.disjoint_def.mp hc.disjoint) f hf hf'
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v ∈ F ⊔ L := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨f, hf, ℓ, hℓ, rfl⟩ := Submodule.mem_sup.mp hv
    refine Submodule.mem_sup.mpr ⟨(1 + t • Nc) f, ⟨f, hf, rfl⟩, ℓ - t • Nc f,
      L.sub_mem hℓ (L.smul_mem _ (hNV f)), ?_⟩
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply]
    abel

omit [FiniteDimensional ℚ W] in
/-- The projection onto the twisted subspace: `π_{gF} v = g (π_F v)`. -/
theorem e1bor_projection_twist {F L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hc : IsCompl F L)
    {Nc : Module.End ℂ (ℂ ⊗[ℚ] W)} (hNV : ∀ v, Nc v ∈ L) (t : ℂ)
    (hc' : IsCompl (F.map (1 + t • Nc)) L) (v : ℂ ⊗[ℚ] W) :
    (F.map (1 + t • Nc)).projection L hc' v = (1 + t • Nc) (F.projection L hc v) := by
  refine e1bor_projection_eq hc' ⟨_, Submodule.projection_apply_mem _ _, rfl⟩
    (L.sub_mem (e1bor_sub_proj_mem hc v) (L.smul_mem t (hNV (F.projection L hc v)))) ?_
  simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply]
  abel

end Complex

section VHS

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

theorem e1bor_T_pow_isometry (k : ℕ) (x y : V.L.fiber (e1_cover z₀)) :
    V.Q (e1_cover z₀) ((e1_T V z₀ ^ k) x) ((e1_T V z₀ ^ k) y) = V.Q (e1_cover z₀) x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact (e1bor_monodromy_isometry V z₀ _ _).trans ih

/-- The monodromy logarithm in weight one: `N = (T^{m₀} - 1)/m₀`, `N² = 0`, `T^{m₀} = 1 + m₀ N`,
and `N` is `Q`-skew with `Q(N·, N·) = 0`. -/
theorem e1bor_N_spec (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ e1_N V z₀ ^ 2 = 0 ∧ e1_T V z₀ ^ m₀ = 1 + (m₀ : ℚ) • e1_N V z₀ ∧
      (∀ x y, V.Q (e1_cover z₀) (e1_N V z₀ x) y + V.Q (e1_cover z₀) x (e1_N V z₀ y) = 0) ∧
      ∀ x y, V.Q (e1_cover z₀) (e1_N V z₀ x) (e1_N V z₀ y) = 0 := by
  obtain ⟨m₀, hm₀, hsq, hN⟩ := e1bor_monodromyLog_eq hqu
    (fun m hm ↦ e1bor_unipotent_sq V z₀ hw h0 hvadd hm)
  have hm : (m₀ : ℚ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hN' : e1_N V z₀ = ((m₀ : ℚ))⁻¹ • (e1_T V z₀ ^ m₀ - 1) := hN
  have hN2 : e1_N V z₀ ^ 2 = 0 := by rw [hN', smul_pow, hsq, smul_zero]
  have hTm : e1_T V z₀ ^ m₀ = 1 + (m₀ : ℚ) • e1_N V z₀ := by
    rw [hN', smul_smul, mul_inv_cancel₀ hm, one_smul, add_sub_cancel]
  refine ⟨m₀, hm₀, hN2, hTm, e1bor_skew_of_isometry hm₀ hN2 fun k x y ↦ ?_⟩
  rw [← hTm, ← pow_mul]
  exact e1bor_T_pow_isometry V z₀ _ x y

theorem e1bor_S_pow_eq {m₀ : ℕ} (hN2 : e1_N V z₀ ^ 2 = 0)
    (hTm : e1_T V z₀ ^ m₀ = 1 + (m₀ : ℚ) • e1_N V z₀) :
    (e1_monodromy V z₀).symm.toLinearMap ^ m₀ = 1 - (m₀ : ℚ) • e1_N V z₀ := by
  set S := (e1_monodromy V z₀).symm.toLinearMap
  set T := e1_T V z₀
  have hST : S * T = 1 := by ext x; simp [S, T]
  have hTS : T * S = 1 := by ext x; simp [S, T]
  have hcomm : Commute S T := hST.trans hTS.symm
  have hpow : S ^ m₀ * T ^ m₀ = 1 := by rw [← hcomm.mul_pow, hST, one_pow]
  have hinv : T ^ m₀ * (1 - (m₀ : ℚ) • e1_N V z₀) = 1 := by
    rw [hTm, add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, ← pow_two (e1_N V z₀), hN2,
      smul_zero]
    abel
  calc S ^ m₀ = S ^ m₀ * (T ^ m₀ * (1 - (m₀ : ℚ) • e1_N V z₀)) := by rw [hinv, mul_one]
    _ = 1 - (m₀ : ℚ) • e1_N V z₀ := by rw [← mul_assoc, hpow, one_mul]

theorem e1bor_periodMap_vadd_nat
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (n : ℕ) (z : ℍ) :
    e1_periodMap V z₀ ((n : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map (((e1_monodromy V z₀).symm.toLinearMap ^ n).baseChange ℂ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_vadd, pow_zero, LinearMap.baseChange_one]
    exact (Submodule.map_id _).symm
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) +ᵥ z = (1 : ℝ) +ᵥ ((n : ℝ) +ᵥ z) by
      rw [vadd_vadd]; push_cast; ring_nf, hvadd, ih, ← Submodule.map_comp, pow_succ',
      LinearMap.baseChange_mul]
    rfl

/-- **The nilpotent orbit theorem in weight one.** For an effective weight-one variation over
`Δ*` with `Tᵐ` unipotent for some `m > 0`, the untwisted period map `Ψ(z)¹ = exp(zN) Φ(z)¹`
converges as `Im z → ∞`, with error `O(e^{-2π Im z / m₀})` for some `m₀ > 0`.
Source: Schmid, Invent. Math. 22 (1973), Theorems 4.9 and 4.12; Namikawa, *Toroidal
Compactification of Siegel Spaces*, LNM 812 (1980), §5; Carlson--Müller-Stach--Peters, *Period
Mappings and Period Domains*, ch. 13. -/
theorem e1bor_untwisted_approx (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    ∃ (m : ℕ) (C : ℝ) (G : Submodule ℂ (V.L.cFiber (e1_cover z₀))), 0 < m ∧
      e1_SubspaceApprox (fun z ↦ e1_untwisted V z₀ z 1) UpperHalfPlane.atImInfty G
        (fun z ↦ C * Real.exp (-2 * Real.pi * z.im / m)) := by
  obtain ⟨m₀, hm₀, hN2, hTm, hskew, hNN⟩ := e1bor_N_spec V z₀ hw h0 hvadd hqu
  have hQ := e1bor_antisymm V hw (e1_cover z₀)
  have hnd := (e1bor_polarized_one V hw (e1_cover z₀)).nondegenerate
  set Qc := (V.Q (e1_cover z₀)).baseChange ℂ
  set N := e1_N V z₀
  set Nc := N.baseChange ℂ
  have hskc := e1bor_skew_baseChange hskew
  have hNNc := e1bor_NN_baseChange hNN
  set Φ : ℍ → Submodule ℂ (V.L.cFiber (e1_cover z₀)) := fun z ↦ e1_periodMap V z₀ z 1
  have hS : ∀ z, e1bor_IsSiegelPoint (V.Q (e1_cover z₀)) (Φ z) :=
    e1bor_siegel_periodMap V z₀ hw h0
  have hdim : finrank ℂ (V.L.cFiber (e1_cover z₀)) ≠ 1 := by
    have h := (hS z₀).two_mul_finrank
    intro h1
    change finrank ℂ (ℂ ⊗[ℚ] V.L.fiber (e1_cover z₀)) = 1 at h1
    omega
  -- a real Lagrangian through `im N`
  have hIσ : ∀ x ∈ LinearMap.range Nc, sigmaQ _ x ∈ LinearMap.range Nc := by
    rintro _ ⟨y, rfl⟩
    exact ⟨sigmaQ _ y, e1bor_baseChange_sigma N y⟩
  have hIiso : ∀ x ∈ LinearMap.range Nc, ∀ y ∈ LinearMap.range Nc, Qc x y = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hNNc a b
  obtain ⟨L, hIL, hL⟩ := e1bor_exists_realLagrangian hQ hnd _ hIσ hIiso
  have hNV : ∀ v, Nc v ∈ L := fun v ↦ hIL ⟨v, rfl⟩
  have hNL : ∀ ℓ ∈ L, Nc ℓ = 0 := by
    intro ℓ hℓ
    refine (e1bor_nondegenerate_baseChange hnd).2 _ fun u ↦ ?_
    have := hskc u ℓ
    rwa [hL.isotropic _ (hNV u) _ hℓ, zero_add] at this
  -- the untwisted map is `(1 + zN) Φ(z)`
  have hΨ : ∀ z : ℍ, e1_untwisted V z₀ z 1 = (Φ z).map (1 + (z : ℂ) • Nc) := by
    intro z
    rw [e1_untwisted, e1bor_twist_eq hN2 hdim]
  have hcΦ : ∀ z, IsCompl (Φ z) L := fun z ↦ (hS z).isCompl_realLagrangian hL
  have hcΨ : ∀ z, IsCompl (e1_untwisted V z₀ z 1) L := fun z ↦ by
    rw [hΨ]; exact e1bor_isCompl_map_twist (hcΦ z) hNV _
  have hisoΨ : ∀ z, ∀ x ∈ e1_untwisted V z₀ z 1, ∀ y ∈ e1_untwisted V z₀ z 1, Qc x y = 0 := by
    intro z
    rw [hΨ]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, map_add,
      map_smul, smul_eq_mul]
    rw [(hS z).isotropic a ha b hb, hNNc a b]
    linear_combination (z : ℂ) * hskc a b
  -- projections onto twisted subspaces
  have hproj : ∀ (F : Submodule ℂ (V.L.cFiber (e1_cover z₀))) (hF : IsCompl F L) (t : ℂ)
      (F' : Submodule ℂ (V.L.cFiber (e1_cover z₀))) (hF' : IsCompl F' L)
      (hFF : F' = F.map (1 + t • Nc)) (v : V.L.cFiber (e1_cover z₀)),
      Qc v (F'.projection L hF' v) = Qc v (F.projection L hF v) + t * Qc v (Nc v) := by
    intro F hF t F' hF' hFF v
    have h1 : F'.projection L hF' v = (1 + t • Nc) (F.projection L hF v) := by
      refine e1bor_projection_eq hF' (hFF ▸ ⟨_, Submodule.projection_apply_mem _ _, rfl⟩)
        (L.sub_mem (e1bor_sub_proj_mem hF v) (L.smul_mem t (hNV (F.projection L hF v)))) ?_
      simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply]
      abel
    have h2 : Nc (F.projection L hF v) = Nc v := by
      have := hNL _ (e1bor_sub_proj_mem hF v)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    rw [h1]
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, map_add,
      map_smul, smul_eq_mul, h2]
  -- `Φ(z + m₀) = (1 - m₀ N) Φ(z)`
  have hΦm : ∀ z : ℍ, Φ ((m₀ : ℝ) +ᵥ z) = (Φ z).map (1 + (-(m₀ : ℂ)) • Nc) := by
    intro z
    simp only [Φ]
    rw [e1bor_periodMap_vadd_nat V z₀ hvadd, e1bor_S_pow_eq V z₀ hN2 hTm]
    congr 1
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.baseChange_smul,
      neg_smul, ← sub_eq_add_neg]
    congr 1
    simp only [Nat.cast_smul_eq_nsmul, Nc, N]
  -- convergence of the untwisted Siegel functions
  have hconv : ∀ v, sigmaQ _ v = v → ∃ ℓ, e1bor_ExpConv (m₀ : ℝ)
      (fun z ↦ Qc v ((e1_untwisted V z₀ z 1).projection L (hcΨ z) v)) ℓ := by
    intro v hv
    have hid : ∀ z : ℍ, Qc v ((e1_untwisted V z₀ z 1).projection L (hcΨ z) v) =
        Qc v ((Φ z).projection L (hcΦ z) v) + z * Qc v (Nc v) :=
      fun z ↦ hproj _ (hcΦ z) _ _ (hcΨ z) (hΨ z) v
    by_cases hvL : v ∈ L
    · refine ⟨0, 0, 0, fun z _ ↦ ?_⟩
      dsimp only
      rw [Submodule.projection_apply_of_mem_right _ hvL, map_zero]
      simp
    · set f : ℍ → ℍ := fun z ↦ e1bor_siegelFun hQ (hS z) hL hv hvL
      have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)) :=
        e1bor_mdifferentiable_projection Φ (e1bor_periodMap_holomorphicFamily V z₀ 1) L hcΦ
          (Qc v) v
      have hreal : (Qc v (Nc v)).im = 0 := by
        have h1 : starRingEnd ℂ (Qc v (Nc v)) = Qc v (Nc v) := by
          rw [← e1bor_qc_sigma, hv, ← e1bor_baseChange_sigma, hv]
        exact Complex.conj_eq_iff_im.mp h1
      have hre : ((Qc v (Nc v)).re : ℂ) = Qc v (Nc v) := by
        apply Complex.ext <;> simp [hreal]
      set c : ℝ := -(m₀ : ℝ) * (Qc v (Nc v)).re
      have hper : ∀ z : ℍ, (f ((m₀ : ℝ) +ᵥ z) : ℂ) = f z + c := by
        intro z
        change Qc v ((Φ _).projection L _ v) = Qc v ((Φ z).projection L _ v) + _
        rw [hproj _ (hcΦ z) _ _ (hcΦ _) (hΦm z) v]
        simp only [c]
        push_cast
        rw [hre]
      obtain ⟨ℓ, C, R, hb⟩ := e1bor_orbit_scalar hf (m := (m₀ : ℝ)) (by positivity) hper
      refine ⟨ℓ, C, R, fun z hz ↦ ?_⟩
      have h := hb z hz
      dsimp only
      rw [hid]
      have hm : (m₀ : ℂ) ≠ 0 := by exact_mod_cast hm₀.ne'
      have : (f z : ℂ) - (c : ℂ) / (m₀ : ℝ) * z = Qc v ((Φ z).projection L (hcΦ z) v) +
          z * Qc v (Nc v) := by
        change Qc v _ - _ = _
        simp only [c]
        push_cast
        rw [hre]
        field_simp
        ring
      rwa [this] at h
  obtain ⟨C, G, hG⟩ := e1bor_subspaceApprox_of_conv hQ hnd hL (fun z ↦ e1_untwisted V z₀ z 1)
    hcΨ hisoΨ hconv
  exact ⟨m₀, C, G, hm₀, hG⟩

theorem e1bor_F_of_nonpos (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) {p : ℤ} (hp : p ≤ 0)
    (b : e1_punctured) : V.F p b = ⊤ :=
  eq_top_iff.mpr (h0 b ▸ (e1bor_polarized_one V hw b).hodge.antitone hp)

theorem e1bor_F_of_two_le (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) {p : ℤ} (hp : 2 ≤ p)
    (b : e1_punctured) : V.F p b = ⊥ := by
  have h2 := (e1bor_polarized_one V hw b).hodge.isCompl 2
  rw [show (1 : ℤ) - 2 + 1 = 0 by norm_num] at h2
  simp only [h0 b, d1_map_sigmaQ_top] at h2
  have hF2 : V.F 2 b = ⊥ := disjoint_top.mp h2.disjoint
  exact eq_bot_iff.mpr (hF2 ▸ (e1bor_polarized_one V hw b).hodge.antitone hp)

theorem e1bor_untwisted_of_two_le (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) {p : ℤ}
    (hp : 2 ≤ p) (z : ℍ) : e1_untwisted V z₀ z p = ⊥ := by
  rw [e1_untwisted, e1_periodMap, e1bor_F_of_two_le V hw h0 hp, Submodule.map_bot,
    Submodule.map_bot]

theorem e1bor_untwisted_of_nonpos (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) {p : ℤ} (hp : p ≤ 0) (z : ℍ) :
    e1_untwisted V z₀ z p = ⊤ := by
  obtain ⟨m₀, hm₀, hN2, -, -, -⟩ := e1bor_N_spec V z₀ hw h0 hvadd hqu
  have hS := e1bor_siegel_periodMap V z₀ hw h0 z₀
  have hdim : finrank ℂ (V.L.cFiber (e1_cover z₀)) ≠ 1 := by
    have h := hS.two_mul_finrank
    intro h1
    change finrank ℂ (ℂ ⊗[ℚ] V.L.fiber (e1_cover z₀)) = 1 at h1
    omega
  rw [e1_untwisted, e1_periodMap, e1bor_F_of_nonpos V hw h0 hp, Submodule.map_top,
    LinearEquiv.range, Submodule.map_top, LinearMap.range_eq_top, e1bor_twist_eq hN2 hdim]
  intro y
  refine ⟨(1 - (z : ℂ) • (e1_N V z₀).baseChange ℂ) y, ?_⟩
  have hNN : ∀ w, (e1_N V z₀).baseChange ℂ ((e1_N V z₀).baseChange ℂ w) = 0 := fun w ↦ by
    rw [← Module.End.mul_apply, ← pow_two, ← LinearMap.baseChange_pow, hN2,
      LinearMap.baseChange_zero, LinearMap.zero_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
    map_sub, map_smul, hNN, smul_zero, sub_zero]
  abel

/-- **Existence of the limit Hodge filtration** in weight one, for every step `p`. -/
theorem e1bor_limit_exists (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) (p : ℤ) :
    ∃ G, e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p) UpperHalfPlane.atImInfty G := by
  rcases le_or_gt p 0 with hp | hp
  · refine ⟨⊤, ?_⟩
    rw [show (fun z ↦ e1_untwisted V z₀ z p) = fun _ ↦ ⊤ from
      funext (e1bor_untwisted_of_nonpos V z₀ hw h0 hvadd hqu hp)]
    exact e1bor_subspaceTendsto_const _ _
  rcases le_or_gt 2 p with hp2 | hp2
  · refine ⟨⊥, ?_⟩
    rw [show (fun z ↦ e1_untwisted V z₀ z p) = fun _ ↦ ⊥ from
      funext (e1bor_untwisted_of_two_le V z₀ hw h0 hp2)]
    exact e1bor_subspaceTendsto_const _ _
  have hp1 : p = 1 := by omega
  subst hp1
  obtain ⟨m, C, G, hm, hG⟩ := e1bor_untwisted_approx V z₀ hw h0 hvadd hqu
  exact ⟨G, e1bor_subspaceTendsto_of_approx hG
    (e1bor_tendsto_exp_atImInfty (by exact_mod_cast hm) C)⟩

end VHS

end HodgeLean.Foundations.Program
