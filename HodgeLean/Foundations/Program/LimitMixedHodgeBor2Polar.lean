module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBor2Positive
public import HodgeLean.Foundations.Program.LimitMixedHodgeBor2Limit
public import HodgeLean.Foundations.Program.LimitMixedHodgeBor2Graded

@[expose] public section

/-!
# The limiting polarization and the limit mixed Hodge structure in weight one

Track E1, stage LMHS. Let `V` be an effective weight-one polarized variation
over `Δ*` with `Tᵐ` unipotent for some `m > 0`, so `N² = 0` and `N` is `Q`-skew
(`e1bor_N_spec`). Choose a real Lagrangian `L ⊇ (im N)_ℂ`; then `L ⊆ (ker N)_ℂ`.

* The untwisted period map `Ψ(z)¹ = (1 + zN) Φ(z)¹` consists of isotropic complements of `L`, and
  its Siegel functions converge (the nilpotent orbit theorem, `e1bor_untwisted_approx`), so its
  limit `F¹_∞` is an isotropic complement of `L` and `Q(u, π_{Ψ(z)} v) → Q(u, π_∞ v)`
  (`e1bor2_limit_of_conv`).
* **Limiting polarization.** For a real `v ∈ ker N ∖ L`, the Siegel function
  `z ↦ Q(v, π_{Φ(z)} v) = Q(v, π_{Ψ(z)} v)` is a holomorphic map `ℍ → ℍ`, periodic of period
  `m₀` (as `Φ(z + m₀) = (1 - m₀N) Φ(z)` and `Nv = 0`), with limit `Q(v, π_∞ v)`. So
  `Im Q(v, π_∞ v) > 0` (`e1bor2_im_pos_of_periodic`), and `h = Re(i Q(x, σx)) > 0` on
  `(F¹_∞ ∩ (ker N)_ℂ) ∖ 0` (`e1bor2_pos_of_real`): `Gr^W_1 = ker N / im N` carries a polarized
  Hodge structure of weight one.
* The linear algebra of `LimitMixedHodgeBor2Graded` then gives the limit mixed Hodge structure
  (`e1bor2_limitMHS`).

The relation `Φ(z + 1) = T⁻¹ Φ(z)` and quasi-unipotence are hypotheses here, as in
`LimitMixedHodgeBorNilpotent`.
-/

noncomputable section

open CategoryTheory Manifold Filter Topology Set Module
open scoped TensorProduct ContDiff UpperHalfPlane ComplexConjugate Real

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section VHS

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)

set_option maxHeartbeats 400000 in
/-- **The limiting polarization in weight one, and the limit filtration.** For an effective
weight-one variation over `Δ*` with `Tᵐ` unipotent for some `m > 0`, there is a real Lagrangian
`L` with `(im N)_ℂ ⊆ L ⊆ (ker N)_ℂ` such that `F¹_∞` is an isotropic complement of `L` and
`Re(i Q(x, σx)) > 0` on `(F¹_∞ ∩ (ker N)_ℂ) ∖ 0`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16 and Lemma 6.17 (here in weight one);
Cattani--Kaplan--Schmid, Ann. of Math. 123 (1986), §1 (the limiting polarized mixed Hodge
structure); Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 13. -/
theorem e1bor2_limit_polarized (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    ∃ L : Submodule ℂ (V.L.cFiber (e1_cover z₀)),
      e1bor_IsRealLagrangian (V.Q (e1_cover z₀)) L ∧
      LinearMap.range ((e1_N V z₀).baseChange ℂ) ≤ L ∧
      L ≤ LinearMap.ker ((e1_N V z₀).baseChange ℂ) ∧
      ∃ hGL : IsCompl (e1_limitHodge V z₀ 1) L,
        (∀ x ∈ e1_limitHodge V z₀ 1, ∀ y ∈ e1_limitHodge V z₀ 1,
          (V.Q (e1_cover z₀)).baseChange ℂ x y = 0) ∧
        ∀ x ∈ e1_limitHodge V z₀ 1 ⊓ LinearMap.ker ((e1_N V z₀).baseChange ℂ), x ≠ 0 →
          0 < e1bor_hq (V.Q (e1_cover z₀)) x := by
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
  -- a real Lagrangian through `im N`; it lies in `ker N`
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
  have hLK : L ≤ LinearMap.ker Nc := fun ℓ hℓ ↦ hNL ℓ hℓ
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
  obtain ⟨C, G, hGL, hG, hGiso, hlim⟩ := e1bor2_limit_of_conv hQ hnd hL
    (fun z ↦ e1_untwisted V z₀ z 1) hcΨ hisoΨ hconv (by exact_mod_cast hm₀)
  -- `G` is the limit Hodge filtration
  have hT := e1bor_subspaceTendsto_of_approx hG
    (e1bor_tendsto_exp_atImInfty (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) C)
  have hex : ∃ G', e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z 1)
      UpperHalfPlane.atImInfty G' := ⟨G, hT⟩
  have hGlim : e1_limitHodge V z₀ 1 = G := by
    rw [e1_limitHodge, dite_eq_left hex]
    exact e1bor_subspaceTendsto_unique hex.choose_spec hT
  -- positivity of the Siegel functions of real vectors of `ker N`
  have hposreal : ∀ v, sigmaQ _ v = v → v ∈ LinearMap.ker Nc → v ∉ L →
      0 < (Qc v (G.projection L hGL v)).im := by
    intro v hv hvK hvL
    have hNv : Nc v = 0 := hvK
    let f : ℍ → ℍ := fun z ↦ e1bor_siegelFun hQ (hS z) hL hv hvL
    have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)) :=
      e1bor_mdifferentiable_projection Φ (e1bor_periodMap_holomorphicFamily V z₀ 1) L hcΦ
        (Qc v) v
    have hper : ∀ z : ℍ, f ((m₀ : ℝ) +ᵥ z) = f z := by
      intro z
      apply UpperHalfPlane.ext
      change Qc v ((Φ _).projection L _ v) = Qc v ((Φ z).projection L _ v)
      rw [hproj _ (hcΦ z) _ _ (hcΦ _) (hΦm z) v, hNv, map_zero, mul_zero, add_zero]
    have hfΨ : ∀ z, (f z : ℂ) = Qc v ((e1_untwisted V z₀ z 1).projection L (hcΨ z) v) := by
      intro z
      rw [hproj _ (hcΦ z) _ _ (hcΨ z) (hΨ z) v, hNv, map_zero, mul_zero, add_zero]
      rfl
    have hft : Tendsto (fun z ↦ (f z : ℂ)) UpperHalfPlane.atImInfty
        (𝓝 (Qc v (G.projection L hGL v))) := by
      simp only [hfΨ]
      exact hlim v v
    exact e1bor2_im_pos_of_periodic hf (by exact_mod_cast hm₀) hper hft
  have hpos := e1bor2_pos_of_real hQ hL hGL hGiso
    (fun x hx ↦ e1bor2_sigma_mem_ker N hx) hposreal
  subst hGlim
  exact ⟨L, hL, hIL, hLK, hGL, hGiso, hpos⟩

/-- The limit filtration in weight one: `F^p_∞ = V_ℂ` for `p ≤ 0` and `0` for `p ≥ 2`. -/
theorem e1bor2_limitHodge_eq (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    (∀ p ≤ 0, e1_limitHodge V z₀ p = ⊤) ∧ ∀ p, 2 ≤ p → e1_limitHodge V z₀ p = ⊥ := by
  have key : ∀ (p : ℤ) (G : Submodule ℂ (V.L.cFiber (e1_cover z₀))),
      (∀ z, e1_untwisted V z₀ z p = G) → e1_limitHodge V z₀ p = G := by
    intro p G hG
    have hT := e1bor_subspaceTendsto_const G UpperHalfPlane.atImInfty
    rw [← funext hG] at hT
    have hex : ∃ G', e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p)
        UpperHalfPlane.atImInfty G' := ⟨_, hT⟩
    rw [e1_limitHodge, dite_eq_left hex]
    exact e1bor_subspaceTendsto_unique hex.choose_spec hT
  exact ⟨fun p hp ↦ key p ⊤ (e1bor_untwisted_of_nonpos V z₀ hw h0 hvadd hqu hp),
    fun p hp ↦ key p ⊥ (e1bor_untwisted_of_two_le V z₀ hw h0 hp)⟩

/-- **The weight-one limit mixed Hodge structure.** For an effective weight-one variation over
`Δ*` with `Tᵐ` unipotent for some `m > 0`, `(W(N), F_∞)` is a mixed Hodge structure, `W(N)`
centred at `1`.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16; Steenbrink, Invent. Math. 31 (1976)
(the limit mixed Hodge structure); Carlson--Müller-Stach--Peters, *Period Mappings and Period
Domains*, ch. 13 (degenerations of curves). -/
theorem e1bor2_limitMHS (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    e1_IsMixedHodge (e1_weightFiltration (e1_N V z₀) 1) (e1_limitHodge V z₀) := by
  obtain ⟨m₀, hm₀, hN2, hTm, hskew, hNN⟩ := e1bor_N_spec V z₀ hw h0 hvadd hqu
  obtain ⟨L, hL, hIL, hLK, hGL, -, hpos⟩ := e1bor2_limit_polarized V z₀ hw h0 hvadd hqu
  obtain ⟨hF0, hF2⟩ := e1bor2_limitHodge_eq V z₀ hw h0 hvadd hqu
  exact e1bor2_isMixedHodge (e1bor_antisymm V hw (e1_cover z₀)) hN2 hskew hL hIL hLK hGL hpos
    hF0 rfl hF2

/-- The shape of the limit filtration in weight one: `F^p_∞ = V_ℂ` for `p ≤ 0`, `0` for
`p ≥ 2`, and `dim F¹_∞ = dim F¹`. -/
theorem e1bor2_limitHodge_shape (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    (∀ p ≤ 0, e1_limitHodge V z₀ p = ⊤) ∧ (∀ p, 2 ≤ p → e1_limitHodge V z₀ p = ⊥) ∧
      finrank ℂ (e1_limitHodge V z₀ 1) = finrank ℂ (V.F 1 (e1_cover z₀)) := by
  obtain ⟨hF0, hF2⟩ := e1bor2_limitHodge_eq V z₀ hw h0 hvadd hqu
  obtain ⟨L, hL, -, -, hGL, -, -⟩ := e1bor2_limit_polarized V z₀ hw h0 hvadd hqu
  refine ⟨hF0, hF2, ?_⟩
  have h1 : finrank ℂ (e1_limitHodge V z₀ 1) + finrank ℂ L =
      finrank ℂ (V.L.cFiber (e1_cover z₀)) := Submodule.finrank_add_eq_of_isCompl hGL
  have h2 : 2 * finrank ℂ L = finrank ℂ (V.L.cFiber (e1_cover z₀)) := hL.finrank
  have h3 : 2 * finrank ℂ (V.F 1 (e1_cover z₀)) = finrank ℂ (V.L.cFiber (e1_cover z₀)) :=
    (e1bor_siegel_fiber V hw h0 (e1_cover z₀)).two_mul_finrank
  omega

/-- `F¹_∞ ∩ (im N)_ℂ = 0` in weight one, directly from the real Lagrangian `L ⊇ (im N)_ℂ`
complementary to `F¹_∞`. -/
theorem e1bor2_limitHodge_inf_range (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hvadd : ∀ z : ℍ, e1_periodMap V z₀ ((1 : ℝ) +ᵥ z) 1 =
      (e1_periodMap V z₀ z 1).map ((e1_monodromy V z₀).symm.toLinearMap.baseChange ℂ))
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    e1_limitHodge V z₀ 1 ⊓ LinearMap.range ((e1_N V z₀).baseChange ℂ) = ⊥ := by
  obtain ⟨L, -, hIL, -, hGL, -, -⟩ := e1bor2_limit_polarized V z₀ hw h0 hvadd hqu
  exact eq_bot_iff.mpr ((inf_le_inf_left _ hIL).trans hGL.disjoint.eq_bot.le)

end VHS

end HodgeLean.Foundations.Program
