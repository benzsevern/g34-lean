module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section

/-! # Period distance control of flag neighbourhoods -/
noncomputable section
open Module Set Filter Topology MeasureTheory Metric
open scoped TensorProduct ENNReal
namespace HodgeLean.Foundations.Program
open HodgeBlocks

/-- Every neighbourhood of a period-domain point contains a Griffiths--Schmid
distance ball of positive radius, in the retained flag topology.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9; Schmid, Invent.
Math. 22 (1973), the local chart argument preceding (8.14). -/
theorem boundary_period_distance_nhds
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)
    {G₀ : d1b_Flag V} (hG₀ : G₀ ∈ d1_PeriodDomain n Q f)
    (U : Set (d1b_Flag V)) (hU : U ∈ 𝓝 G₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : d1b_Flag V,
      d1b_dist n Q f G₀ G < ENNReal.ofReal ε → G ∈ U := by
  classical
  let EVd := EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
  obtain ⟨O, hO, M, hM, hder⟩ := PeriodDomainGeometryGeo_hasDerivWithinAt_proj_of hG₀
    (fun X hX ↦ d1b_gsNormSq_pos n Q f hG₀ hX)
  obtain ⟨S, η, hη, hSU⟩ := PeriodDomainGeometryGeo_exists_basic (inter_mem hU hO)
  let Ψ : d1b_Flag V → (S → EVd →L[ℂ] EVd) := fun G q ↦ d1b_proj (G q) - d1b_proj (G₀ q)
  let ρ := η / 2
  have hρ : 0 < ρ := by positivity
  have hρη : ρ < η := by dsimp [ρ]; linarith
  refine ⟨ρ / M, div_pos hρ hM, ?_⟩
  intro G hdist
  by_contra hGU
  let ρ₀ := ‖Ψ G‖
  have hηρ₀ : η ≤ ρ₀ := by
    by_contra hh
    have hb : G ∈ U ∩ O := hSU G (fun q hq ↦ by
      have he : ‖d1b_proj (G q) - d1b_proj (G₀ q)‖ = ‖Ψ G ⟨q, hq⟩‖ := rfl
      rw [he]
      exact (norm_le_pi_norm (Ψ G) ⟨q, hq⟩).trans_lt (lt_of_not_ge hh))
    exact hGU hb.1
  have hρρ₀ : ρ ≤ ρ₀ := hρη.le.trans hηρ₀
  have hlen : ∀ (γ : ℝ → d1b_Flag V), d1b_IsAdmissible n Q f γ →
      γ 0 = G₀ → γ 1 = G → ρ / M ≤ ∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ t := by
    intro γ hγ h0 h1
    set ψ : ℝ → (S → EVd →L[ℂ] EVd) := fun t ↦ Ψ (γ t)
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
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) τ, ∃ ψ' : S → EVd →L[ℂ] EVd,
        HasDerivWithinAt g (ℓ ψ') (Ioi x) x ∧ ℓ ψ' ≤ M * d1b_curveSpeed n Q γ x := by
      intro x hx
      have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hτ1⟩
      have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx1
      have hxU : γ x ∈ O := by
        refine (hSU _ ?_).2
        intro q hq
        have hq' : q ∈ S := hq
        calc ‖d1b_proj (γ x q) - d1b_proj (G₀ q)‖ = ‖ψ x ⟨q, hq'⟩‖ := rfl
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
        set w : S → EVd →L[ℂ] EVd := fun q ↦ D q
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
  have hd : ENNReal.ofReal (ρ / M) ≤ d1b_dist n Q f G₀ G := by
    refine le_iInf₂ fun γ hγ ↦ ENNReal.ofReal_le_ofReal ?_
    exact hlen γ hγ.1 hγ.2.1 hγ.2.2
  exact (not_le_of_gt hdist) hd

#print axioms boundary_period_distance_nhds

/-- A sufficiently small Griffiths--Schmid ball about a period-domain point
has bounded coordinates in its fixed nilpotent cell chart.
Source: Schmid, Invent. Math. 22 (1973), (8.14); the big-cell embedding
and the distance topology at the reference flag. -/
theorem boundary_period_distance_bounded_cell
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)
    {G₀ : d1b_Flag V} (hG₀ : G₀ ∈ d1_PeriodDomain n Q f) (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : d1b_Flag V, G ∈ d1_PeriodDomain n Q f →
      d1b_dist n Q f G₀ G < ENNReal.ofReal ε →
      ∃ Y : d1b_nilCoord Q (d1b_conj G₀), ‖Y‖ < r ∧ d1b_cell G₀ (Y : _) = G := by
  classical
  let C := d1b_conj G₀
  have h₀ := d1b_periodDomain_subset_compactDual n Q f hG₀
  have hC := d1b_conj_mem n Q f hG₀
  let cell := fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _)
  have he : IsEmbedding cell := d1b_isEmbedding_cell n Q f hG₀.1.nondegenerate
    hG₀.1.symm h₀ hC.1 hC.2
  have hz : cell (0 : d1b_nilCoord Q C) = G₀ := by
    funext p
    simp [cell, d1b_cell, PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id]
  have hb : ball (0 : d1b_nilCoord Q C) r ∈ 𝓝 (0 : d1b_nilCoord Q C) :=
    isOpen_ball.mem_nhds (mem_ball_self hr)
  rw [he.isInducing.nhds_eq_comap (0 : d1b_nilCoord Q C), hz] at hb
  obtain ⟨U, hU, hUse⟩ := Filter.mem_comap.mp hb
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (d1b_isOpen_opposite n Q f C)
  have hG₀O : G₀ ∈ O := by
    have ht : (⟨G₀, h₀⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' O := by
      rw [hOeq]
      exact hC.2
    exact ht
  obtain ⟨ε, hε, hball⟩ := boundary_period_distance_nhds n Q f hG₀
    (U ∩ O) (inter_mem hU (hO.mem_nhds hG₀O))
  refine ⟨ε, hε, ?_⟩
  intro G hG hd
  have hmem := hball G hd
  have hGc := d1b_periodDomain_subset_compactDual n Q f hG
  have hGo : d1b_IsOpposite n G C := by
    have ht : (⟨G, hGc⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' O := hmem.2
    rw [hOeq] at ht
    exact ht
  have hR : range cell = {G | G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G C} :=
    d1b_range_cell n Q f hG₀.1.nondegenerate hG₀.1.symm h₀ hC.1 hC.2
  have hGin : G ∈ range cell := by rw [hR]; exact ⟨hGc, hGo⟩
  obtain ⟨Y, hY⟩ := hGin
  refine ⟨Y, ?_, hY⟩
  have hyU : cell Y ∈ U := hY.symm ▸ hmem.1
  simpa only [mem_ball, dist_zero_right] using hUse hyU

#print axioms boundary_period_distance_bounded_cell
end HodgeLean.Foundations.Program
