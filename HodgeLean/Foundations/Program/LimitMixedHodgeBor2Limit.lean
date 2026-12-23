module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBorLimit

@[expose] public section

/-!
# Limits of Lagrangian complements: the limit and its projections

Track E1, stage LMHS. A strengthening of `e1bor_subspaceApprox_of_conv`: if
`Ψ(z)` are `Q_ℂ`-isotropic complements of a real Lagrangian `L` and the Siegel functions
`Q_ℂ(v, π_z v)` converge exponentially for every real `v`, then the limit `G` of `Ψ(z)` is again
an isotropic complement of `L`, and `Q_ℂ(u, π_z v) → Q_ℂ(u, π_G v)` for all `u`, `v`
(`e1bor2_limit_of_conv`).

The limit frame is `σ_j = x_j + λ_j` with `x_j` a basis of a complement `L'` of `L` and
`λ_j ∈ L`, so `G + L ⊇ L'` and `dim G = dim L'`. The projections `π_z x_j` are the frame of
`Ψ(z)` and converge to `π_G x_j = σ_j`; isotropy of `G` passes to the limit through the identity
`Q_ℂ(u, π v) - Q_ℂ(v, π u) = Q_ℂ(u, v)` (`e1bor_proj_skew`).
-/

noncomputable section

open Set Filter Topology Module
open scoped TensorProduct UpperHalfPlane Real

namespace HodgeLean.Foundations.Program

open HodgeBlocks

theorem e1bor2_ExpConv.tendsto {E : Type*} [SeminormedAddCommGroup E] {m : ℝ} (hm : 0 < m)
    {φ : ℍ → E} {ℓ : E} (h : e1bor_ExpConv m φ ℓ) :
    Tendsto φ UpperHalfPlane.atImInfty (𝓝 ℓ) := by
  obtain ⟨C, R, hCR⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (e1bor_tendsto_exp_atImInfty hm C)
  exact (UpperHalfPlane.atImInfty_mem _).mpr ⟨R, fun z hz ↦ hCR z hz⟩

section Graph

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
variable {Q : LinearMap.BilinForm ℚ W} (hQ : ∀ x y, Q x y = -Q y x)
include hQ

variable (hnd : Q.Nondegenerate)
include hnd

/-- **The limit of Lagrangian complements and its projections.** Under the hypotheses of
`e1bor_subspaceApprox_of_conv`, the limit `G` is an isotropic complement of `L`, and
`Q_ℂ(u, π_z v) → Q_ℂ(u, π_G v)` for all `u`, `v`.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 1, §5 (affine charts of the
Grassmannian); Siegel, Amer. J. Math. 65 (1943), §2. -/
theorem e1bor2_limit_of_conv {L : Submodule ℂ (ℂ ⊗[ℚ] W)}
    (hL : e1bor_IsRealLagrangian Q L) (Ψ : ℍ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (hc : ∀ z, IsCompl (Ψ z) L) (hΨ : ∀ z, ∀ x ∈ Ψ z, ∀ y ∈ Ψ z, Q.baseChange ℂ x y = 0)
    {m : ℝ} (hconv : ∀ v, sigmaQ W v = v → ∃ ℓ, e1bor_ExpConv m
      (fun z ↦ Q.baseChange ℂ v ((Ψ z).projection L (hc z) v)) ℓ) (hm : 0 < m) :
    ∃ (C : ℝ) (G : Submodule ℂ (ℂ ⊗[ℚ] W)) (hGL : IsCompl G L),
      e1_SubspaceApprox Ψ UpperHalfPlane.atImInfty G
        (fun z ↦ C * Real.exp (-2 * π * z.im / m)) ∧
      (∀ x ∈ G, ∀ y ∈ G, Q.baseChange ℂ x y = 0) ∧
      ∀ u v, Tendsto (fun z ↦ Q.baseChange ℂ u ((Ψ z).projection L (hc z) v))
        UpperHalfPlane.atImInfty (𝓝 (Q.baseChange ℂ u (G.projection L hGL v))) := by
  classical
  set B := Q.baseChange ℂ
  set P : ℍ → (ℂ ⊗[ℚ] W) →ₗ[ℂ] (ℂ ⊗[ℚ] W) := fun z ↦ (Ψ z).projection L (hc z)
  -- step 1: `B u (P z v)` converges for all `u`, `v`
  set bV := (Module.finBasis ℚ W).baseChange ℂ
  have hbV : ∀ i, sigmaQ W (bV i) = bV i := fun i ↦ by
    simp only [bV, Module.Basis.baseChange_apply]; exact e1bor_one_tmul_real' _
  have hbasis : ∀ i j, ∃ ℓ, e1bor_ExpConv m (fun z ↦ B (bV i) (P z (bV j))) ℓ := by
    intro i j
    obtain ⟨ℓ₁, h₁⟩ := hconv (bV i + bV j) (by rw [map_add, hbV, hbV])
    obtain ⟨ℓ₂, h₂⟩ := hconv (bV i) (hbV i)
    obtain ⟨ℓ₃, h₃⟩ := hconv (bV j) (hbV j)
    refine ⟨(1 / 2 : ℂ) * (ℓ₁ - ℓ₂ - ℓ₃ + B (bV i) (bV j)), ?_⟩
    have h := ((h₁.sub h₂).sub h₃).add (e1bor_ExpConv.const m (B (bV i) (bV j)))
    have h' := h.smul (1 / 2 : ℂ)
    refine (funext fun z ↦ ?_ : (fun z ↦ B (bV i) (P z (bV j))) = _) ▸ h'
    simp only [smul_eq_mul]
    exact e1bor_proj_polarization hQ (hc z) (hΨ z) hL.isotropic _ _
  choose ℓb hℓb using hbasis
  have hall : ∀ u v, e1bor_ExpConv m (fun z ↦ B u (P z v))
      (∑ i, ∑ j, (bV.repr u i * bV.repr v j) * ℓb i j) := by
    intro u v
    have hexp : ∀ z, B u (P z v) =
        ∑ i, ∑ j, (bV.repr u i * bV.repr v j) * B (bV i) (P z (bV j)) := by
      intro z
      conv_lhs => rw [← bV.sum_repr u, ← bV.sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [show (fun z ↦ B u (P z v)) = fun z ↦ ∑ i, ∑ j, (bV.repr u i * bV.repr v j) *
        B (bV i) (P z (bV j)) from funext hexp]
    refine e1bor_ExpConv.sum _ fun i _ ↦ e1bor_ExpConv.sum _ fun j _ ↦ ?_
    simpa [smul_eq_mul] using (hℓb i j).smul (bV.repr u i * bV.repr v j)
  -- step 2: a complement `L'` of `L` with a basis `x`
  obtain ⟨L', hLL'⟩ := Submodule.exists_isCompl L
  set k := finrank ℂ L'
  set x : Fin k → ℂ ⊗[ℚ] W := fun j ↦ (Module.finBasis ℂ L' j : ℂ ⊗[ℚ] W)
  have hxli : LinearIndependent ℂ x :=
    (Module.finBasis ℂ L').linearIndependent.map' L'.subtype (Submodule.ker_subtype L')
  have hxsp : Submodule.span ℂ (Set.range x) = L' := by
    have : Set.range x = L'.subtype '' Set.range (Module.finBasis ℂ L') := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, (Module.finBasis ℂ L').span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hxL' : ∀ j, x j ∈ L' := fun j ↦ (Module.finBasis ℂ L' j).2
  -- step 3: the pairing `Θ : L → ℂᵏ`, `ℓ ↦ (Q(x_i, ℓ))_i`, is a linear equivalence
  set Θ : L →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i ↦ (B (x i)).comp L.subtype with hΘ
  have hBnd := e1bor_nondegenerate_baseChange hnd
  have hΘinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ℓ hℓ
    have h1 : ∀ i, B (x i) ℓ = 0 := fun i ↦ congrFun (LinearMap.mem_ker.mp hℓ) i
    have h2 : ∀ u ∈ L', B u ℓ = 0 := by
      intro u hu
      rw [← hxsp] at hu
      induction hu using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact h1 i
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul _ _ _ h => simp [h]
    have h3 : ∀ u, B u ℓ = 0 := by
      intro u
      have hu : u ∈ L ⊔ L' := hLL'.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      rw [map_add, LinearMap.add_apply, hL.isotropic a ha ℓ ℓ.2, h2 b hb, add_zero]
    have : (ℓ : ℂ ⊗[ℚ] W) = 0 := hBnd.2 ℓ h3
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  have hdim : finrank ℂ L = finrank ℂ (Fin k → ℂ) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hLL'
    have h2 := hL.finrank
    rw [Module.finrank_fin_fun]
    omega
  set Θe : L ≃ₗ[ℂ] (Fin k → ℂ) := LinearEquiv.ofBijective Θ
    ⟨hΘinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΘinj⟩
  -- step 4: the graph `A_z x_j = π_z x_j - x_j ∈ L` in the coordinates `Θ`
  have hmemL : ∀ z j, P z (x j) - x j ∈ L := fun z j ↦ by
    have := L.neg_mem (e1bor_sub_proj_mem (hc z) (x j))
    rwa [neg_sub] at this
  set a : ℍ → Fin k → Fin k → ℂ := fun z j ↦ Θ ⟨P z (x j) - x j, hmemL z j⟩
  set ainf : Fin k → Fin k → ℂ := fun j i ↦
    (∑ i', ∑ j', (bV.repr (x i) i' * bV.repr (x j) j') * ℓb i' j') - B (x i) (x j)
  have ha : ∀ j, e1bor_ExpConv m (fun z ↦ a z j) (ainf j) := by
    intro j
    refine e1bor_ExpConv.pi fun i ↦ ?_
    have h := (hall (x i) (x j)).sub (e1bor_ExpConv.const m (B (x i) (x j)))
    refine (funext fun z ↦ ?_ : (fun z ↦ a z j i) = _) ▸ h
    simp [a, Θ, map_sub]
  -- step 5: frames
  set Lin : (Fin k → ℂ) →ₗ[ℂ] (Fin (finrank ℂ (ℂ ⊗[ℚ] W)) → ℂ) :=
    (d1_coord (ℂ ⊗[ℚ] W)).toLinearMap ∘ₗ L.subtype ∘ₗ Θe.symm.toLinearMap
  set σ : Fin k → ℍ → ℂ ⊗[ℚ] W := fun j z ↦ P z (x j)
  set σinf : Fin k → ℂ ⊗[ℚ] W := fun j ↦ x j + (Θe.symm (ainf j) : ℂ ⊗[ℚ] W)
  have hσ : ∀ j z, d1_coord _ (σ j z) = d1_coord _ (x j) + Lin (a z j) := by
    intro j z
    have h1 : (Θe.symm (a z j) : ℂ ⊗[ℚ] W) = P z (x j) - x j := by
      have : Θe ⟨P z (x j) - x j, hmemL z j⟩ = a z j := rfl
      rw [← this, LinearEquiv.symm_apply_apply]
    simp only [Lin, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, h1,
      ← map_add]
    congr 1
    abel
  have hσinf : ∀ j, d1_coord _ (σinf j) = d1_coord _ (x j) + Lin (ainf j) := by
    intro j
    simp [σinf, Lin, map_add]
  have hconvσ : e1bor_ExpConv m (fun z j ↦ d1_coord _ (σ j z)) (fun j ↦ d1_coord _ (σinf j)) := by
    refine e1bor_ExpConv.pi fun j ↦ ?_
    have h := (e1bor_ExpConv.const m (d1_coord _ (x j))).add ((ha j).map
      (LinearMap.toContinuousLinearMap Lin))
    simp only [LinearMap.coe_toContinuousLinearMap'] at h
    rw [hσinf, show (fun z ↦ d1_coord _ (σ j z)) = fun z ↦ d1_coord _ (x j) + Lin (a z j) from
      funext (hσ j)]
    exact h
  -- step 6: the limit and its projections
  have hσt : ∀ j, Tendsto (fun z ↦ d1_coord _ (σ j z)) UpperHalfPlane.atImInfty
      (𝓝 (d1_coord _ (σinf j))) := fun j ↦
    tendsto_pi_nhds.mp (e1bor2_ExpConv.tendsto hm hconvσ) j
  have hσinfL : ∀ j, σinf j - x j ∈ L := fun j ↦ by
    simp only [σinf, add_sub_cancel_left]; exact (Θe.symm (ainf j)).2
  set G := Submodule.span ℂ (Set.range σinf)
  have hσinfG : ∀ j, σinf j ∈ G := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have hli : LinearIndependent ℂ σinf := by
    refine LinearIndependent.of_comp (L'.projection L hLL'.symm) ?_
    have : (L'.projection L hLL'.symm) ∘ σinf = x := by
      funext j
      simp only [Function.comp_apply, σinf, map_add]
      rw [Submodule.projection_apply_of_mem_left _ (hxL' j),
        Submodule.projection_apply_of_mem_right _ (Θe.symm (ainf j)).2, add_zero]
    rw [this]; exact hxli
  have hGL : IsCompl G L := by
    have hfG : finrank ℂ G = k := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hfL := Submodule.finrank_add_eq_of_isCompl hLL'
    have hcod : G ⊔ L = ⊤ := by
      rw [eq_top_iff, ← hLL'.sup_eq_top, sup_le_iff]
      refine ⟨le_sup_right, ?_⟩
      rw [← hxsp, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have : x j = σinf j - (σinf j - x j) := by abel
      rw [SetLike.mem_coe, this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (hσinfG j))
        (Submodule.mem_sup_right (hσinfL j))
    have hinf := Submodule.finrank_sup_add_finrank_inf_eq G L
    rw [hcod, finrank_top] at hinf
    have h0 : finrank ℂ ↥(G ⊓ L) = 0 := by omega
    exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0), codisjoint_iff.mpr hcod⟩
  have hπx : ∀ j, G.projection L hGL (x j) = σinf j := fun j ↦
    e1bor_proj_eq hGL (hσinfG j) (by
      have := L.neg_mem (hσinfL j); rwa [neg_sub] at this) (by abel)
  -- every projection converges, in coordinates
  have hPv : ∀ v, Tendsto (fun z ↦ d1_coord _ (P z v)) UpperHalfPlane.atImInfty
      (𝓝 (d1_coord _ (G.projection L hGL v))) := by
    intro v
    set w := L'.projection L hLL'.symm v
    have hwL' : w ∈ L' := Submodule.projection_apply_mem _ _
    have hvw : v - w ∈ L := e1bor_sub_proj_mem hLL'.symm v
    set d := (Module.finBasis ℂ L').repr ⟨w, hwL'⟩
    have hw : w = ∑ j, d j • x j := by
      have := congrArg Subtype.val ((Module.finBasis ℂ L').sum_repr ⟨w, hwL'⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have hP : ∀ z, P z v = ∑ j, d j • σ j z := by
      intro z
      have : v = (v - w) + w := by abel
      rw [this, map_add, Submodule.projection_apply_of_mem_right _ hvw, zero_add, hw, map_sum]
      simp [σ, P, map_smul]
    have hG : G.projection L hGL v = ∑ j, d j • σinf j := by
      have : v = (v - w) + w := by abel
      rw [this, map_add, Submodule.projection_apply_of_mem_right _ hvw, zero_add, hw, map_sum]
      simp only [map_smul, hπx]
    simp only [hP, hG, map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ ↦ (hσt j).const_smul (d j)
  have hlim : ∀ u v, Tendsto (fun z ↦ B u (P z v)) UpperHalfPlane.atImInfty
      (𝓝 (B u (G.projection L hGL v))) := by
    intro u v
    set φ : (Fin (finrank ℂ (ℂ ⊗[ℚ] W)) → ℂ) →ₗ[ℂ] ℂ :=
      (B u).comp (d1_coord (ℂ ⊗[ℚ] W)).symm.toLinearMap
    have h := (φ.continuous_of_finiteDimensional.tendsto _).comp (hPv v)
    simpa [φ, Function.comp_def] using h
  -- isotropy of the limit
  have hiso : ∀ x ∈ G, ∀ y ∈ G, B x y = 0 := by
    have hskew : ∀ u v, B u (G.projection L hGL v) - B v (G.projection L hGL u) = B u v := by
      intro u v
      refine tendsto_nhds_unique ((hlim u v).sub (hlim v u)) ?_
      refine tendsto_const_nhds.congr fun z ↦ ?_
      exact (e1bor_proj_skew hQ (hc z) (hΨ z) hL.isotropic u v).symm
    intro a ha b hb
    have h := hskew b a
    rw [Submodule.projection_apply_of_mem_left _ ha,
      Submodule.projection_apply_of_mem_left _ hb] at h
    linear_combination -h
  -- assembly
  obtain ⟨C, R, hCR⟩ := hconvσ
  refine ⟨C, G, hGL, ⟨k, σ, σinf, hli, rfl, ?_⟩, hiso, hlim⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨R, fun z hz ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · -- the frame spans `Ψ z`
    have hr : Set.range (fun i ↦ σ i z) = P z '' Set.range x := by
      rw [← Set.range_comp]; rfl
    rw [hr, ← Submodule.map_span, hxsp]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, -, rfl⟩
      exact Submodule.projection_apply_mem _ _
    · intro w hw
      have hu : w ∈ L ⊔ L' := hLL'.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a', ha', b', hb', hab⟩ := Submodule.mem_sup.mp hu
      refine ⟨b', hb', ?_⟩
      have h1 : P z w = w := Submodule.projection_apply_of_mem_left _ hw
      rw [← hab, map_add, Submodule.projection_apply_of_mem_right _ ha', zero_add] at h1
      exact h1.trans hab
  · exact (norm_le_pi_norm (fun j ↦ d1_coord _ (σ j z) - d1_coord _ (σinf j)) i).trans
      (hCR z hz)

end Graph

end HodgeLean.Foundations.Program
