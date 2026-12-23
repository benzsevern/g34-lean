module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBorSchwarzPick
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorSiegel
public import HodgeLean.Foundations.Program.LimitMixedHodgeBorHolomorphic

@[expose] public section

/-!
# A Carathéodory pseudodistance on Siegel space

Track E1, stage BOR, target 2. **Choice of route: Carathéodory.** The Kobayashi
pseudodistance is an infimum over chains of holomorphic discs and needs discs through given points;
the Carathéodory pseudodistance is a supremum over holomorphic maps to the disc (here to `ℍ`), and
its distance-decreasing property is Schwarz--Pick applied to each map. We take the supremum over
an explicit family of holomorphic maps from Siegel space to `ℍ`:
`f_{L,v}(F) = Q_ℂ(v, π_F v)`, for a real Lagrangian `L`, a real vector `v ∉ L` and the projection
`π_F` onto `F` along `L` (`e1bor_siegelFun`). The family is invariant under rational isometries,
and it computes the Hodge norm: `Im f_{L,v}(F) ≤ K_F(v)`, with equality for a suitable `L`
(`LimitMixedHodgeBorSiegel`).

* `e1bor_caraDist`: `ρ(F₁, F₂) = sup_{L,v} d_ℍ(f_{L,v}(F₁), f_{L,v}(F₂))`, an extended
  pseudodistance (`e1bor_caraDist_self`, `e1bor_caraDist_comm`, `e1bor_caraDist_triangle`).
* **Distance decreasing**: a holomorphic family of Siegel points over `ℍ` (D1's
  `d1_IsHolomorphicFamilyOn`) does not increase distances, `ρ(Φ z₁, Φ z₂) ≤ d_ℍ(z₁, z₂)`
  (`e1bor_caraDist_le_of_holomorphic`).
* **Invariance** under rational isometries (`e1bor_caraDist_map`).
* **Hodge norms**: `K_{F₂}(v) ≤ exp ρ(F₁, F₂) · K_{F₁}(v)` for real `v`
  (`e1bor_hodgeNorm_le_exp_caraDist`).
-/

noncomputable section

open Set Filter Topology Module
open scoped TensorProduct ComplexConjugate UpperHalfPlane Manifold ENNReal

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
variable {Q : LinearMap.BilinForm ℚ W} (hQ : ∀ x y, Q x y = -Q y x)

include hQ in
theorem e1bor_siegelFun_im_pos {F L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
    (hL : e1bor_IsRealLagrangian Q L) {v : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) (hvL : v ∉ L) :
    0 < (Q.baseChange ℂ v (F.projection L (hF.isCompl_realLagrangian hL) v)).im := by
  have hc := hF.isCompl_realLagrangian hL
  rw [e1bor_im_siegelFun hQ hL hv (e1bor_sub_proj_mem hc v) (by rw [add_sub_cancel])]
  refine half_pos (hF.pos _ (Submodule.projection_apply_mem _ _) fun h ↦ hvL ?_)
  simpa [h] using e1bor_sub_proj_mem hc v

/-- The holomorphic function `f_{L,v}(F) = Q_ℂ(v, π_F v)` from Siegel space to `ℍ`.
Source: Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), §§2--3 (the Siegel half space
and its bounded realization); Kobayashi, *Hyperbolic Complex Spaces* (1998), §4.1 (the
Carathéodory pseudodistance). -/
def e1bor_siegelFun {F L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
    (hL : e1bor_IsRealLagrangian Q L) {v : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) (hvL : v ∉ L) : ℍ :=
  ⟨Q.baseChange ℂ v (F.projection L (hF.isCompl_realLagrangian hL) v),
    e1bor_siegelFun_im_pos hQ hF hL hv hvL⟩

example {F L : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
    (hL : e1bor_IsRealLagrangian Q L) {v : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) (hvL : v ∉ L) :
    0 < (e1bor_siegelFun hQ hF hL hv hvL).im :=
  (e1bor_siegelFun hQ hF hL hv hvL).im_pos

/-- The Carathéodory pseudodistance of Siegel space for the family `f_{L,v}`:
`ρ(F₁, F₂) = sup_{L, v} d_ℍ(f_{L,v}(F₁), f_{L,v}(F₂))`, in `[0, ∞]`.
Source: Carathéodory, *Über das Schwarzsche Lemma bei analytischen Funktionen von zwei komplexen
Veränderlichen*, Math. Ann. 97 (1926); Kobayashi, *Hyperbolic Complex Spaces* (1998), §4.1;
Borel, J. Differential Geom. 6 (1972), §3. -/
def e1bor_caraDist {F₁ F₂ : Submodule ℂ (ℂ ⊗[ℚ] W)} (h₁ : e1bor_IsSiegelPoint Q F₁)
    (h₂ : e1bor_IsSiegelPoint Q F₂) : ℝ≥0∞ :=
  ⨆ (L : Submodule ℂ (ℂ ⊗[ℚ] W)) (hL : e1bor_IsRealLagrangian Q L) (v : ℂ ⊗[ℚ] W)
    (hv : sigmaQ W v = v) (hvL : v ∉ L),
    edist (e1bor_siegelFun hQ h₁ hL hv hvL) (e1bor_siegelFun hQ h₂ hL hv hvL)

variable {hQ}

example {F : Submodule ℂ (ℂ ⊗[ℚ] W)} (h : e1bor_IsSiegelPoint Q F) :
    e1bor_caraDist hQ h h = 0 := by
  simp [e1bor_caraDist]

theorem e1bor_caraDist_self {F : Submodule ℂ (ℂ ⊗[ℚ] W)} (h : e1bor_IsSiegelPoint Q F) :
    e1bor_caraDist hQ h h = 0 := by
  simp [e1bor_caraDist]

theorem e1bor_caraDist_comm {F₁ F₂ : Submodule ℂ (ℂ ⊗[ℚ] W)} (h₁ : e1bor_IsSiegelPoint Q F₁)
    (h₂ : e1bor_IsSiegelPoint Q F₂) : e1bor_caraDist hQ h₁ h₂ = e1bor_caraDist hQ h₂ h₁ := by
  simp only [e1bor_caraDist, edist_comm]

theorem e1bor_caraDist_triangle {F₁ F₂ F₃ : Submodule ℂ (ℂ ⊗[ℚ] W)}
    (h₁ : e1bor_IsSiegelPoint Q F₁) (h₂ : e1bor_IsSiegelPoint Q F₂)
    (h₃ : e1bor_IsSiegelPoint Q F₃) :
    e1bor_caraDist hQ h₁ h₃ ≤ e1bor_caraDist hQ h₁ h₂ + e1bor_caraDist hQ h₂ h₃ := by
  refine iSup₂_le fun L hL ↦ iSup₂_le fun v hv ↦ iSup_le fun hvL ↦ ?_
  refine (edist_triangle _ (e1bor_siegelFun hQ h₂ hL hv hvL) _).trans (add_le_add ?_ ?_)
  · exact le_iSup₂_of_le L hL (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le hvL le_rfl)))
  · exact le_iSup₂_of_le L hL (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le hvL le_rfl)))

/-- **The distance-decreasing property.** A holomorphic family of Siegel points over `ℍ` does not
increase distances: `ρ(Φ z₁, Φ z₂) ≤ d_ℍ(z₁, z₂)`.
Source: Kobayashi, *Hyperbolic Complex Spaces* (1998), Proposition 4.1.3; Pick, Math. Ann. 77
(1916) (Schwarz--Pick on each `f_{L,v} ∘ Φ`). -/
theorem e1bor_caraDist_le_of_holomorphic (Φ : ℍ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (hΦ : d1_IsHolomorphicFamilyOn ℂ Φ Set.univ) (hS : ∀ z, e1bor_IsSiegelPoint Q (Φ z))
    (z₁ z₂ : ℍ) : e1bor_caraDist hQ (hS z₁) (hS z₂) ≤ edist z₁ z₂ := by
  refine iSup₂_le fun L hL ↦ iSup₂_le fun v hv ↦ iSup_le fun hvL ↦ ?_
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z ↦ (e1bor_siegelFun hQ (hS z) hL hv hvL : ℂ)) :=
    e1bor_mdifferentiable_projection Φ hΦ L (fun z ↦ (hS z).isCompl_realLagrangian hL)
      (Q.baseChange ℂ v) v
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (e1bor_dist_le_of_mdifferentiable (f := fun z ↦ e1bor_siegelFun hQ (hS z) hL hv hvL) hf z₁ z₂)

/-- **Hodge norms are controlled by the distance**: `K_{F₂}(v) ≤ exp r · K_{F₁}(v)` for real `v`
whenever `ρ(F₁, F₂) ≤ r`.
Source: Borel, J. Differential Geom. 6 (1972), §3; Schmid, Invent. Math. 22 (1973), Lemma 4.5. -/
theorem e1bor_hodgeNorm_le_exp_caraDist (hnd : Q.Nondegenerate) {F₁ F₂ : Submodule ℂ (ℂ ⊗[ℚ] W)}
    (h₁ : e1bor_IsSiegelPoint Q F₁) (h₂ : e1bor_IsSiegelPoint Q F₂) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : e1bor_caraDist hQ h₁ h₂ ≤ ENNReal.ofReal r) {v : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) :
    e1bor_hodgeNorm h₂ v ≤ Real.exp r * e1bor_hodgeNorm h₁ v := by
  by_cases hv0 : v = 0
  · subst hv0; simp [e1bor_hodgeNorm, e1bor_hq]
  set a := h₂.p1 v
  have hu : sigmaQ W (sigmaQ W a - a) = -(sigmaQ W a - a) := by
    rw [map_sub, sigmaQ_involutive, neg_sub]
  obtain ⟨L, huL, hL⟩ := e1bor_exists_realLagrangian_of_anti hQ hnd hu
  have heq := e1bor_hq_eq_hodgeNorm hQ h₂ hL hv huL
  have hvL : v ∉ L := by
    intro hvL
    have h1 : F₂.projection L (h₂.isCompl_realLagrangian hL) v = 0 :=
      Submodule.projection_apply_of_mem_right _ hvL
    have h2 : (2 : ℂ) • a = 0 := heq.1.symm.trans h1
    have ha0 : a = 0 := by rwa [smul_eq_zero, or_iff_right (two_ne_zero' ℂ)] at h2
    have hva : v = a + sigmaQ W a := by rw [← h₂.sub_p1_of_real hv]; abel
    exact hv0 (by rw [hva, ha0, map_zero, add_zero])
  set f₁ := e1bor_siegelFun hQ h₁ hL hv hvL
  set f₂ := e1bor_siegelFun hQ h₂ hL hv hvL
  have hd : dist f₂ f₁ ≤ r := by
    have : edist f₁ f₂ ≤ ENNReal.ofReal r :=
      (le_iSup₂_of_le L hL (le_iSup_of_le v (le_iSup_of_le hv
        (le_iSup (fun hvL' : v ∉ L ↦ edist (e1bor_siegelFun hQ h₁ hL hv hvL')
          (e1bor_siegelFun hQ h₂ hL hv hvL')) hvL)))).trans hr
    rw [edist_dist] at this
    rw [dist_comm]
    rcases ENNReal.ofReal_le_ofReal_iff' |>.mp this with h | h
    · exact h
    · linarith
  have hlog := UpperHalfPlane.dist_log_im_le f₂ f₁
  have him₂ : f₂.im = e1bor_hodgeNorm h₂ v := by
    change (Q.baseChange ℂ v (F₂.projection L _ v)).im = _
    rw [e1bor_im_siegelFun hQ hL hv (e1bor_sub_proj_mem _ v) (by rw [add_sub_cancel]), heq.1,
      heq.2]
    ring
  have him₁ : f₁.im ≤ e1bor_hodgeNorm h₁ v := by
    change (Q.baseChange ℂ v (F₁.projection L _ v)).im ≤ _
    rw [e1bor_im_siegelFun hQ hL hv (e1bor_sub_proj_mem _ v) (by rw [add_sub_cancel])]
    have := e1bor_hq_le_hodgeNorm hQ h₁ hL hv (Submodule.projection_apply_mem _ _)
      (e1bor_sub_proj_mem (h₁.isCompl_realLagrangian hL) v) (by rw [add_sub_cancel])
    linarith
  have h3 : Real.log f₂.im ≤ Real.log (Real.exp r * f₁.im) := by
    rw [Real.log_mul (Real.exp_pos _).ne' f₁.im_pos.ne', Real.log_exp]
    rw [Real.dist_eq] at hlog
    linarith [le_abs_self (Real.log f₂.im - Real.log f₁.im)]
  have h4 := (Real.log_le_log_iff f₂.im_pos (by positivity)).mp h3
  rw [← him₂]
  exact h4.trans (mul_le_mul_of_nonneg_left him₁ (Real.exp_pos _).le)

section Invariance

/-- A `σ`-equivariant `Q_ℂ`-isometry of `ℂ ⊗ W`, such as the complexification of a rational
isometry (`e1bor_IsRealIsometry.baseChange`): an element of `Sp(V_ℝ, Q)` acting on `V_ℂ`.
Source: Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), §1 (the symplectic group acting
on the Siegel half space). -/
structure e1bor_IsRealIsometry (Q : LinearMap.BilinForm ℚ W) (e : (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W)) :
    Prop where
  sigma : ∀ x, e (sigmaQ W x) = sigmaQ W (e x)
  isometry : ∀ x y, Q.baseChange ℂ (e x) (e y) = Q.baseChange ℂ x y

omit [FiniteDimensional ℚ W] in
theorem e1bor_IsRealIsometry.baseChange (g : W ≃ₗ[ℚ] W) (hg : ∀ x y, Q (g x) (g y) = Q x y) :
    e1bor_IsRealIsometry Q (LinearEquiv.baseChange ℚ ℂ _ _ g) :=
  ⟨e1bor_baseChange_sigma g.toLinearMap, e1bor_baseChange_isometry g.toLinearMap hg⟩

example : e1bor_IsRealIsometry Q (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] W)) := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

omit [FiniteDimensional ℚ W] in
theorem e1bor_IsRealIsometry.symm {e : (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W)}
    (he : e1bor_IsRealIsometry Q e) : e1bor_IsRealIsometry Q e.symm where
  sigma x := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he.sigma, LinearEquiv.apply_symm_apply]
  isometry x y := by
    rw [← he.isometry, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℚ W] in
theorem e1bor_IsRealLagrangian.map_equiv {e : (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W)}
    (he : e1bor_IsRealIsometry Q e) {L : Submodule ℂ (ℂ ⊗[ℚ] W)}
    (hL : e1bor_IsRealLagrangian Q L) : e1bor_IsRealLagrangian Q (L.map e.toLinearMap) where
  sigma_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hL.sigma_mem x hx, he.sigma x⟩
  isotropic := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (he.isometry x y).trans (hL.isotropic x hx y hy)
  finrank := by
    rw [LinearEquiv.finrank_map_eq]
    exact hL.finrank

theorem e1bor_siegelFun_map {e : (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W)} (he : e1bor_IsRealIsometry Q e)
    {F L F' L' : Submodule ℂ (ℂ ⊗[ℚ] W)} (hF : e1bor_IsSiegelPoint Q F)
    (hL : e1bor_IsRealLagrangian Q L) {v v' : ℂ ⊗[ℚ] W} (hv : sigmaQ W v = v) (hvL : v ∉ L)
    (hF' : e1bor_IsSiegelPoint Q F') (hL' : e1bor_IsRealLagrangian Q L')
    (hv' : sigmaQ W v' = v') (hvL' : v' ∉ L') (hFF : F' = F.map e.toLinearMap)
    (hLL : L' = L.map e.toLinearMap) (hvv : v' = e v) :
    e1bor_siegelFun hQ hF' hL' hv' hvL' = e1bor_siegelFun hQ hF hL hv hvL := by
  subst hFF hLL hvv
  have hc := hF.isCompl_realLagrangian hL
  have hproj : (F.map e.toLinearMap).projection (L.map e.toLinearMap)
      (hF'.isCompl_realLagrangian hL') (e v) = e (F.projection L hc v) := by
    refine e1bor_projection_eq _ (Submodule.mem_map_of_mem (Submodule.projection_apply_mem _ _))
      (Submodule.mem_map_of_mem (e1bor_sub_proj_mem hc v)) ?_
    change e v = e _ + e _
    rw [← map_add, add_sub_cancel]
  apply UpperHalfPlane.ext
  change Q.baseChange ℂ (e v) (_ : ℂ ⊗[ℚ] W) = Q.baseChange ℂ v _
  rw [hproj]
  exact he.isometry v _

theorem e1bor_caraDist_map_le {e : (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W)} (he : e1bor_IsRealIsometry Q e)
    {F₁ F₂ F₁' F₂' : Submodule ℂ (ℂ ⊗[ℚ] W)} (h₁ : e1bor_IsSiegelPoint Q F₁)
    (h₂ : e1bor_IsSiegelPoint Q F₂) (h₁' : e1bor_IsSiegelPoint Q F₁')
    (h₂' : e1bor_IsSiegelPoint Q F₂') (hF₁ : F₁' = F₁.map e.toLinearMap)
    (hF₂ : F₂' = F₂.map e.toLinearMap) :
    e1bor_caraDist hQ h₁' h₂' ≤ e1bor_caraDist hQ h₁ h₂ := by
  refine iSup₂_le fun L hL ↦ iSup₂_le fun v hv ↦ iSup_le fun hvL ↦ ?_
  set L₀ := L.map e.symm.toLinearMap
  have hL₀ : e1bor_IsRealLagrangian Q L₀ := hL.map_equiv he.symm
  set v₀ := e.symm v
  have hv₀ : sigmaQ W v₀ = v₀ := by
    rw [← he.symm.sigma, hv]
  have hv₀L : v₀ ∉ L₀ := by
    rintro ⟨y, hy, hyv⟩
    apply hvL
    have : y = v := e.symm.injective hyv
    rwa [← this]
  have hLL : L = L₀.map e.toLinearMap := by
    rw [← Submodule.map_comp]
    ext x
    simp
  have hvv : v = e v₀ := by simp [v₀]
  rw [e1bor_siegelFun_map he h₁ hL₀ hv₀ hv₀L h₁' hL hv hvL hF₁ hLL hvv,
    e1bor_siegelFun_map he h₂ hL₀ hv₀ hv₀L h₂' hL hv hvL hF₂ hLL hvv]
  exact le_iSup₂_of_le L₀ hL₀ (le_iSup_of_le v₀ (le_iSup_of_le hv₀
    (le_iSup (fun hvL' : v₀ ∉ L₀ ↦ edist (e1bor_siegelFun hQ h₁ hL₀ hv₀ hvL')
      (e1bor_siegelFun hQ h₂ hL₀ hv₀ hvL')) hv₀L)))

/-- **Invariance.** The pseudodistance is invariant under `σ`-equivariant isometries, in
particular under rational isometries of `(W, Q)` (`e1bor_IsRealIsometry.baseChange`).
Source: Kobayashi, *Hyperbolic Complex Spaces* (1998), Proposition 4.1.3 (biholomorphisms are
isometries of the Carathéodory pseudodistance). -/
theorem e1bor_caraDist_map {e : (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] W)} (he : e1bor_IsRealIsometry Q e)
    {F₁ F₂ F₁' F₂' : Submodule ℂ (ℂ ⊗[ℚ] W)} (h₁ : e1bor_IsSiegelPoint Q F₁)
    (h₂ : e1bor_IsSiegelPoint Q F₂) (h₁' : e1bor_IsSiegelPoint Q F₁')
    (h₂' : e1bor_IsSiegelPoint Q F₂') (hF₁ : F₁' = F₁.map e.toLinearMap)
    (hF₂ : F₂' = F₂.map e.toLinearMap) :
    e1bor_caraDist hQ h₁' h₂' = e1bor_caraDist hQ h₁ h₂ := by
  refine le_antisymm (e1bor_caraDist_map_le he h₁ h₂ h₁' h₂' hF₁ hF₂)
    (e1bor_caraDist_map_le he.symm h₁' h₂' h₁ h₂ ?_ ?_)
  · rw [hF₁, ← Submodule.map_comp]; ext x; simp
  · rw [hF₂, ← Submodule.map_comp]; ext x; simp

end Invariance

end HodgeLean.Foundations.Program
