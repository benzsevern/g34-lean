module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoNorm
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoProj

@[expose] public section

/-!
# Positivity of the distance

Near a point `G₀` of the period domain the derivatives of the step projections `P_{γ(t)^p}` along
an admissible curve are bounded by a multiple of its speed
(`PeriodDomainGeometryGeo_hasDerivWithinAt_proj_of`). A curve from `G₁` to `G₂ ≠ G₁` moves
some step projection by a definite amount; up to its first exit from a small neighbourhood of
`G₁` it is controlled by its speed, so its length is bounded below.
-/

noncomputable section

open Module Set Filter Topology MeasureTheory
open scoped TensorProduct ENNReal

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

local notation "EVd" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

theorem PeriodDomainGeometryGeo_proj_injective {W₁ W₂ : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (h : d1b_proj W₁ = d1b_proj W₂) : W₁ = W₂ := by
  rw [d1b_proj, d1b_proj, Submodule.starProjection_inj] at h
  exact Submodule.map_injective_of_injective (d1b_euclid V).injective h

/-- A basic neighbourhood of a flag: finitely many steps with projections close to those of the
centre. -/
theorem PeriodDomainGeometryGeo_exists_basic {G₀ : d1b_Flag V} {U : Set (d1b_Flag V)}
    (hU : U ∈ 𝓝 G₀) : ∃ S : Finset ℤ, ∃ η : ℝ, 0 < η ∧
      ∀ G : d1b_Flag V, (∀ q ∈ S, ‖d1b_proj (G q) - d1b_proj (G₀ q)‖ < η) → G ∈ U := by
  have hU' : U ∈ Filter.comap (d1b_flagEmbedding V) (𝓝 (d1b_flagEmbedding V G₀)) := by
    rw [← nhds_induced]
    exact hU
  obtain ⟨T, hT, hTU⟩ := Filter.mem_comap.mp hU'
  rw [nhds_pi, Filter.mem_pi'] at hT
  obtain ⟨S, t, ht, hSt⟩ := hT
  have hev : ∀ q ∈ (S : Set ℤ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      Metric.ball (d1b_flagEmbedding V G₀ q) η ⊆ t q := by
    intro q _
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp (ht q)
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη
    exact (Metric.ball_subset_ball hη.2.le).trans hεt
  rw [← Filter.eventually_all_finite S.finite_toSet] at hev
  obtain ⟨η, hη, hη0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨S, η, hη0, fun G hG ↦ hTU (hSt fun q hq ↦ hη q hq ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hG q hq

/-- The length of an admissible curve from `G₁` to `G₂ ≠ G₁` is bounded below. -/
theorem PeriodDomainGeometryGeo_length_pos {G₁ G₂ : d1b_Flag V}
    (hG₁ : G₁ ∈ d1_PeriodDomain n Q f)
    (hgs : ∀ X : Module.End ℂ (ℂ ⊗[ℚ] V), X ≠ 0 → 0 < d1b_gsNormSq n Q G₁ X) (h : G₁ ≠ G₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ → d1b_Flag V, d1b_IsAdmissible n Q f γ → γ 0 = G₁ → γ 1 = G₂ →
      ε ≤ ∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ t := by
  classical
  obtain ⟨U, hU, M, hM, hder⟩ := PeriodDomainGeometryGeo_hasDerivWithinAt_proj_of hG₁ hgs
  obtain ⟨S, η, hη, hSU⟩ := PeriodDomainGeometryGeo_exists_basic hU
  obtain ⟨p, hp⟩ : ∃ p, G₁ p ≠ G₂ p := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  set S' := insert p S
  let Ψ : d1b_Flag V → (S' → EVd →L[ℂ] EVd) := fun G q ↦ d1b_proj (G q) - d1b_proj (G₁ q)
  set ρ₀ := ‖Ψ G₂‖
  have hρ₀ : 0 < ρ₀ := by
    refine norm_pos_iff.mpr fun h0 ↦ hp ?_
    have := congrFun h0 ⟨p, Finset.mem_insert_self _ _⟩
    exact (PeriodDomainGeometryGeo_proj_injective (sub_eq_zero.mp this)).symm
  set ρ := min η ρ₀ / 2
  have hρ : 0 < ρ := by positivity
  have hρη : ρ < η := by
    have := min_le_left η ρ₀
    simp only [ρ]; linarith
  have hρρ₀ : ρ ≤ ρ₀ := by
    have := min_le_right η ρ₀
    simp only [ρ]; linarith
  refine ⟨ρ / M, div_pos hρ hM, fun γ hγ h0 h1 ↦ ?_⟩
  set ψ : ℝ → (S' → EVd →L[ℂ] EVd) := fun t ↦ Ψ (γ t)
  have hψc : ContinuousOn ψ (Icc 0 1) := by
    refine continuousOn_pi.mpr fun q ↦ ?_
    exact ((PeriodDomainGeometryGeo_continuous_proj (q : ℤ)).comp_continuousOn hγ.2.1).sub
      continuousOn_const
  have hψ0 : ψ 0 = 0 := by
    funext q
    simp [ψ, Ψ, h0]
  have hψ1 : ‖ψ 1‖ = ρ₀ := by simp [ψ, h1, ρ₀]
  -- the first time `ψ` reaches the sphere of radius `ρ`
  set A := {t ∈ Icc (0 : ℝ) 1 | ρ ≤ ‖ψ t‖}
  have hA1 : (1 : ℝ) ∈ A := ⟨right_mem_Icc.mpr zero_le_one, by rw [hψ1]; exact hρρ₀⟩
  have hAc : IsClosed A :=
    hψc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAb : BddBelow A := ⟨0, fun t ht ↦ ht.1.1⟩
  set τ := sInf A
  have hτA : τ ∈ A := hAc.csInf_mem ⟨1, hA1⟩ hAb
  have hτ1 : τ ≤ 1 := csInf_le hAb hA1
  have hτ0 : 0 ≤ τ := hτA.1.1
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, t < τ → ‖ψ t‖ < ρ := by
    intro t ht htτ
    by_contra hc
    exact (not_le.mpr htτ) (csInf_le hAb ⟨ht, not_lt.mp hc⟩)
  obtain ⟨ℓ, hℓ1, hℓ⟩ := exists_dual_vector'' ℝ (ψ τ)
  set g : ℝ → ℝ := fun t ↦ ℓ (ψ t)
  have hgc : ContinuousOn g (Icc 0 τ) :=
    ℓ.continuous.comp_continuousOn (hψc.mono (Icc_subset_Icc_right hτ1))
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) τ, ∃ ψ' : S' → EVd →L[ℂ] EVd,
      HasDerivWithinAt g (ℓ ψ') (Ioi x) x ∧ ℓ ψ' ≤ M * d1b_curveSpeed n Q γ x := by
    intro x hx
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hτ1⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx1
    have hxU : γ x ∈ U := by
      refine hSU _ fun q hq ↦ ?_
      have hq' : q ∈ S' := Finset.mem_insert_of_mem hq
      calc ‖d1b_proj (γ x q) - d1b_proj (G₁ q)‖ = ‖ψ x ⟨q, hq'⟩‖ := rfl
        _ ≤ ‖ψ x‖ := norm_le_pi_norm (ψ x) ⟨q, hq'⟩
        _ < ρ := hlt x hxI hx.2
        _ < η := hρη
    choose D hD hDb using hder γ hγ x hxI hxU
    refine ⟨fun q ↦ D q, ?_, ?_⟩
    · have hψd : HasDerivWithinAt ψ (fun q ↦ D q) (Icc 0 1) x :=
        hasDerivWithinAt_pi.mpr fun q ↦ (hD q).sub_const _
      have := (hψd.hasDerivAt (Icc_mem_nhds hx1.1 hx1.2))
      exact (ℓ.hasFDerivAt.comp_hasDerivAt x this).hasDerivWithinAt
    · have hsp := PeriodDomainGeometryGeo_curveSpeed_nonneg n Q γ x
      set w : S' → EVd →L[ℂ] EVd := fun q ↦ D q
      have hw : ‖w‖ ≤ M * d1b_curveSpeed n Q γ x :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ hDb q
      have hℓw : ℓ w ≤ ‖ℓ‖ * ‖w‖ := (Real.le_norm_self _).trans (ℓ.le_opNorm w)
      have h1 : ‖ℓ‖ * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hℓ1
      linarith
  choose! ψ' hψ' hψ'b using hderiv
  have hint : IntegrableOn (fun t ↦ M * d1b_curveSpeed n Q γ t) (Icc 0 1) :=
    (PeriodDomainGeometryGeo_integrableOn_curveSpeed n Q f hγ).const_mul M
  have hmain := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hτ0 hgc hψ'
    (hint.mono_set (Icc_subset_Icc_right hτ1)) hψ'b
  have hgτ : ρ ≤ g τ := by
    simp only [g, hℓ]
    exact hτA.2
  have hg0 : g 0 = 0 := by
    show ℓ (ψ 0) = 0
    rw [hψ0]
    exact ContinuousLinearMap.map_zero ℓ
  have hmono : (∫ t in (0 : ℝ)..τ, M * d1b_curveSpeed n Q γ t) ≤
      ∫ t in (0 : ℝ)..1, M * d1b_curveSpeed n Q γ t := by
    refine intervalIntegral.integral_mono_interval le_rfl hτ0 hτ1 ?_ ?_
    · exact Filter.Eventually.of_forall fun t ↦
        mul_nonneg hM.le (PeriodDomainGeometryGeo_curveSpeed_nonneg n Q γ t)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint
  simp only [intervalIntegral.integral_const_mul] at hmono hmain
  rw [div_le_iff₀' hM]
  linarith

theorem PeriodDomainGeometryGeo_dist_pos
    (hgs : ∀ G ∈ d1_PeriodDomain n Q f, ∀ X : Module.End ℂ (ℂ ⊗[ℚ] V), X ≠ 0 →
      0 < d1b_gsNormSq n Q G X) {G₁ G₂ : d1b_Flag V} (h : G₁ ≠ G₂) :
    0 < d1b_dist n Q f G₁ G₂ := by
  by_cases hG₁ : G₁ ∈ d1_PeriodDomain n Q f
  · obtain ⟨ε, hε, hlen⟩ := PeriodDomainGeometryGeo_length_pos n Q f hG₁ (hgs G₁ hG₁) h
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) ?_
    refine le_iInf₂ fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
    exact hlen γ hγ.1 hγ.2.1 hγ.2.2
  · have : d1b_dist n Q f G₁ G₂ = ⊤ := by
      refine iInf₂_eq_top.mpr fun γ hγ ↦ absurd ?_ hG₁
      rw [← hγ.2.1]
      exact hγ.1.1 0 (left_mem_Icc.mpr zero_le_one)
    rw [this]
    exact ENNReal.zero_lt_top

end HodgeLean.Foundations.Program
