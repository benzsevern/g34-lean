module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryDefs
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoLinear
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoVHS
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTop
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoStab
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoOpp
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoCell
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoChart
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTrans
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoOpenD
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHol
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHor
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTransitive
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoSmooth
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoBorel
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoNorm
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoDist
public import HodgeLean.Foundations.Program.PeriodDomainGeometryScafCara
public import HodgeLean.Foundations.Program.PeriodDomainGeometryScafCurv
public import HodgeLean.Foundations.Program.PeriodDomainGeometryTopLinear
public import HodgeLean.Foundations.Program.PeriodDomainGeometryDistMatrix
public import HodgeLean.Foundations.Program.PeriodDomainGeometryDistHyp
public import HodgeLean.Foundations.Program.PeriodDomainGeometryDistAct
public import HodgeLean.Foundations.Program.PeriodDomainGeometryDistAhlfors
public import HodgeLean.Foundations.Program.PeriodDomainGeometryDistHol
public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

noncomputable section

open Module Set Topology Laplacian
open scoped TensorProduct ComplexConjugate ENNReal UpperHalfPlane

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

/-! ### The fixed-fibre period map of a variation -/

theorem d1b_vhsPeriodMap_mem_aux (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    {z : ℂ} (hz : 0 < z.im) :
    d1b_vhsPeriodMap W z₀ z ∈ d1_PeriodDomain W.weight (W.Q (e1_cover z₀))
      (d1_hodgeNumbers W (e1_cover z₀)) := by
  rw [PeriodDomainGeometryGeo_vhsPeriodMap_of_im_pos W z₀ hz]
  refine ⟨PeriodDomainGeometryGeo_polarized_map _
    (fun x y ↦ W.flat _ _ _ x y)
    (W.polarized (e1_cover (UpperHalfPlane.ofComplex z))), fun p ↦ ?_⟩
  exact PeriodDomainGeometryGeo_finrank_periodMap W z₀ _ p

theorem d1b_vhsPeriodMap_holomorphic_aux (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (p : ℤ) : d1_IsHolomorphicFamilyOn ℂ (fun z ↦ d1b_vhsPeriodMap W z₀ z p)
      {z | 0 < z.im} :=
  PeriodDomainGeometryGeo_vhsPeriodMap_holomorphic W z₀ p

theorem d1b_vhsPeriodMap_horizontal_aux (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ) :
    d1_IsHorizontalOn ℂ (d1b_vhsPeriodMap W z₀) {z | 0 < z.im} :=
  PeriodDomainGeometryGeo_vhsPeriodMap_horizontal W z₀

theorem d1b_vhsPeriodMap_vadd_aux (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ z : ℍ) :
    d1b_vhsPeriodMap W z₀ ((1 : ℝ) +ᵥ z) =
      d1b_act (LinearEquiv.baseChange ℚ ℂ _ _ (e1_monodromy W z₀).symm)
        (d1b_vhsPeriodMap W z₀ z) := by
  rw [PeriodDomainGeometryGeo_vhsPeriodMap_coe, PeriodDomainGeometryGeo_vhsPeriodMap_coe]
  funext p
  exact e1bor_periodMap_vadd W z₀ z p

/-! ### The compact dual and its charts -/

theorem d1b_periodDomain_subset_compactDual_aux :
    (d1_PeriodDomain n Q f : Set (d1b_Flag V)) ⊆ d1b_CompactDual n Q f := by
  intro G hG
  refine ⟨⟨hG.1.hodge.antitone, hG.1.hodge.exhaustive, hG.1.hodge.separated, ?_⟩, hG.2⟩
  intro p
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    exact hG.1.riemann_first p y hy x hx
  · rw [LinearMap.BilinForm.finrank_orthogonal (e1bor_nondegenerate_baseChange hG.1.nondegenerate)]
    have hc := Submodule.finrank_add_eq_of_isCompl (hG.1.hodge.isCompl p)
    rw [WeilAction.finrank_map_sigmaQ] at hc
    omega

theorem d1b_isCompact_compactDual_aux : IsCompact (d1b_CompactDual n Q f) :=
  PeriodDomainGeometryGeo_isCompact_compactDual n Q f

theorem d1b_isOpen_periodDomain_aux :
    IsOpen {G : d1b_CompactDual n Q f | (G : d1b_Flag V) ∈ d1_PeriodDomain n Q f} :=
  PeriodDomainGeometryGeo_isOpen_periodDomain n Q f

set_option maxHeartbeats 400000 in
theorem d1b_conj_mem_aux {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    d1b_conj G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G (d1b_conj G) := by
  have hfin (p : ℤ) : finrank ℂ (d1b_conj G p) = finrank ℂ (G p) := by
    exact WeilAction.finrank_map_sigmaQ (G p)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p q hpq
    exact d1hs_map_sigmaQ_mono (hG.1.hodge.antitone hpq)
  · obtain ⟨a, ha⟩ := hG.1.hodge.exhaustive
    refine ⟨a, ?_⟩
    rw [d1b_conj, ha, d1_map_sigmaQ_top]
  · obtain ⟨c, hc⟩ := hG.1.hodge.separated
    refine ⟨c, ?_⟩
    rw [d1b_conj, hc, Submodule.map_bot]
  · intro p
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      change x ∈ (G (n - p + 1)).map (sigmaQ V) at hx
      change y ∈ (G p).map (sigmaQ V) at hy
      rw [d1hs_mem_map_sigmaQ] at hx hy
      have hzero := hG.1.riemann_first p (sigmaQ V y) hy (sigmaQ V x) hx
      rw [d1hs_baseChange_sigmaQ, map_eq_zero] at hzero
      exact hzero
    · rw [LinearMap.BilinForm.finrank_orthogonal (e1bor_nondegenerate_baseChange hG.1.nondegenerate)]
      have hc := Submodule.finrank_add_eq_of_isCompl (hG.1.hodge.isCompl p)
      rw [hfin, hfin]
      change finrank ℂ (G p) + finrank ℂ ((G (n - p + 1)).map (sigmaQ V)) = _ at hc
      rw [WeilAction.finrank_map_sigmaQ] at hc
      omega
  · intro p
    rw [hfin]
    exact hG.2 p
  · exact hG.1.hodge.isCompl

theorem d1b_exists_opposite_aux (hQ : Q.Nondegenerate) (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x)
    {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f) :
    ∃ C ∈ d1b_CompactDual n Q f, d1b_IsOpposite n G C :=
  PeriodDomainGeometryGeo_exists_opposite hs hG

theorem d1b_cell_mem_aux {G₀ C : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (hC : C ∈ d1b_CompactDual n Q f) (Y : d1b_nilCoord Q C) :
    d1b_cell G₀ (Y : _) ∈ d1b_CompactDual n Q f := by
  obtain ⟨X, hX, hXY⟩ := Y.property
  have hcoord : (d1b_endCoord V).symm (Y : _) = X := by
    rw [← hXY]
    simp
  have hnil : IsNilpotent X :=
    PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX.2
  have hexp : IsUnit (e1_expNil X) := LimitMixedHodgeTop2.expNil_isUnit hnil
  let e : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
    { e1_expNil X, Equiv.ofBijective _ ((Module.End.isUnit_iff _).mp hexp) with }
  have he : ∀ u v, Q.baseChange ℂ (e u) (e v) = Q.baseChange ℂ u v := by
    exact LimitMixedHodgeTop2.expNil_isometry_complex (Q.baseChange ℂ) hnil hX.1
  have hcell (p : ℤ) : d1b_cell G₀ (Y : _) p = (G₀ p).map e.toLinearMap := by
    rw [d1b_cell, hcoord]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p q hpq
    rw [hcell, hcell]
    exact Submodule.map_mono (h₀.1.antitone hpq)
  · obtain ⟨a, ha⟩ := h₀.1.exhaustive
    refine ⟨a, ?_⟩
    rw [hcell, ha]
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, trivial, rfl⟩
  · obtain ⟨c, hc⟩ := h₀.1.separated
    exact ⟨c, by rw [hcell, hc, Submodule.map_bot]⟩
  · intro p
    rw [hcell, hcell, h₀.1.orthogonal p]
    exact PeriodDomainGeometryGeo_map_orthogonal (Q.baseChange ℂ) e he (G₀ p)
  · intro p
    rw [hcell, LinearEquiv.finrank_map_eq]
    exact h₀.2 p

theorem d1b_isEmbedding_cell_aux (hQ : Q.Nondegenerate)
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G₀ C : d1b_Flag V}
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (hC : C ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) :
    IsEmbedding (fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _)) :=
  PeriodDomainGeometryGeo_isEmbedding_cell hC h₀ ho

theorem d1b_range_cell_aux (hQ : Q.Nondegenerate)
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G₀ C : d1b_Flag V}
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (hC : C ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) :
    range (fun Y : d1b_nilCoord Q C ↦ d1b_cell G₀ (Y : _)) =
      {G | G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G C} := by
  ext G
  constructor
  · rintro ⟨Y, rfl⟩
    obtain ⟨X, hX, hXY⟩ := Y.property
    have hcoord : (d1b_endCoord V).symm (Y : _) = X := by rw [← hXY]; simp
    refine ⟨d1b_cell_mem_aux n Q f h₀ hC Y, ?_⟩
    have h := PeriodDomainGeometryGeo_cell_isOpposite hC ho hX
    intro p
    simpa only [d1b_cell, hcoord] using h p
  · rintro ⟨hG, hoG⟩
    obtain ⟨X, hX, hXG⟩ := PeriodDomainGeometryGeo_exists_cell hC h₀ ho hG hoG
    refine ⟨⟨d1b_endCoord V X, X, hX, rfl⟩, ?_⟩
    rw [← hXG]
    funext p
    simp [d1b_cell]

theorem d1b_isOpen_opposite_aux (C : d1b_Flag V) :
    IsOpen {G : d1b_CompactDual n Q f | d1b_IsOpposite n (G : d1b_Flag V) C} :=
  PeriodDomainGeometryGeo_isOpen_forall_step (fun p U ↦ IsCompl U (C (n - p + 1)))
    fun p ↦ PeriodDomainGeometryGeo_isOpen_isCompl_step p _ _

theorem d1b_analyticOnNhd_transition_aux (hQ : Q.Nondegenerate)
    (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x) {G₀ C G₁ C₁ : d1b_Flag V}
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (hC : C ∈ d1b_CompactDual n Q f)
    (h₁ : G₁ ∈ d1b_CompactDual n Q f) (hC₁ : C₁ ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) (ho₁ : d1b_IsOpposite n G₁ C₁) :
    AnalyticOnNhd ℂ (fun Y : d1b_nilCoord Q C ↦ d1b_chartInv Q G₁ C₁ (d1b_cell G₀ (Y : _)))
      {Y | d1b_IsOpposite n (d1b_cell G₀ (Y : _)) C₁} :=
  PeriodDomainGeometryGeo_analyticOnNhd_transition h₀ hC h₁ hC₁ ho₁

/-! ### The action of `G_ℝ` -/

theorem d1b_act_mem_aux {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)} (hg : e1bor_IsRealIsometry Q g)
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    d1b_act g G ∈ d1_PeriodDomain n Q f := by
  have hmap_sigma (P : Submodule ℂ (ℂ ⊗[ℚ] V)) :
      (P.map g.toLinearMap).map (sigmaQ V) = (P.map (sigmaQ V)).map g.toLinearMap := by
    ext x
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨sigmaQ V y, ⟨y, hy, rfl⟩, hg.sigma y⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (hg.sigma y).symm⟩
  have hpiece (pq : ℤ × ℤ) :
      d1_hodgePiece n (d1b_act g G) pq = (d1_hodgePiece n G pq).map g.toLinearMap := by
    unfold d1_hodgePiece d1b_act
    split_ifs
    · rw [hmap_sigma, Submodule.map_inf _ g.injective]
    · rw [Submodule.map_bot]
  refine ⟨?_, fun p ↦ ?_⟩
  · obtain ⟨⟨hanti, ⟨a, ha⟩, ⟨c, hc⟩, hcompl⟩, hnd, hsymm, hR1, hR2⟩ := hG.1
    refine ⟨⟨fun _ _ hpq ↦ Submodule.map_mono (hanti hpq), ⟨a, ?_⟩, ⟨c, ?_⟩, fun p ↦ ?_⟩,
      hnd, hsymm, ?_, ?_⟩
    · simp only [d1b_act, ha, Submodule.map_top, LinearEquiv.range]
    · simp only [d1b_act, hc, Submodule.map_bot]
    · change IsCompl ((G p).map g.toLinearMap)
        (((G (n - p + 1)).map g.toLinearMap).map (sigmaQ V))
      rw [hmap_sigma]
      exact Submodule.isCompl_map g (hcompl p)
    · rintro p _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hg.isometry x y).trans (hR1 p x hx y hy)
    · intro p q hpq x hx hx0
      rw [hpiece] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      have hx0' : x ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
      have hi := hg.isometry x (sigmaQ V x)
      rw [hg.sigma x] at hi
      change 0 < (Iexp (p - q) * Q.baseChange ℂ (g x) (sigmaQ V (g x))).re
      rw [hi]
      exact hR2 p q hpq x hx hx0'
  · rw [d1b_act, LinearEquiv.finrank_map_eq]
    exact hG.2 p

theorem d1b_act_transitive_aux {G₁ G₂ : d1b_Flag V} (h₁ : G₁ ∈ d1_PeriodDomain n Q f)
    (h₂ : G₂ ∈ d1_PeriodDomain n Q f) :
    ∃ g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V), e1bor_IsRealIsometry Q g ∧ d1b_act g G₁ = G₂ :=
  PeriodDomainGeometryGeo_act_transitive h₁ h₂

theorem d1b_isCompact_stabilizer_aux {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    IsCompact ((fun g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) ↦ d1b_endCoord V g.toLinearMap) ''
      {g | e1bor_IsRealIsometry Q g ∧ d1b_act g G = G}) :=
  PeriodDomainGeometryGeo_isCompact_stabilizer n Q f hG

/-! ### Holomorphic and horizontal maps -/

theorem d1b_holomorphic_iff_chart_aux (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn Φ U) (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) ↔
      ∀ z₀ ∈ U, DifferentiableAt ℂ
        (fun z ↦ (d1b_chartInv Q (Φ z₀) (d1b_conj (Φ z₀)) (Φ z)).1) z₀ :=
  PeriodDomainGeometryGeo_holomorphic_iff_chart Φ hU hc hD

theorem d1b_horizontal_iff_tangent_aux (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) U ↔
      ∀ z ∈ U, d1b_tangent Q Φ z ∈ d1b_horizontal Q (Φ z) (d1b_conj (Φ z)) :=
  PeriodDomainGeometryGeo_horizontal_iff_tangent Φ hU hΦ hD

theorem d1b_horizontal_weightOne_aux {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain 1 Q f)
    (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) :
    d1b_horizontal Q G (d1b_conj G) = d1b_nil Q (d1b_conj G) := by
  apply le_antisymm inf_le_left
  intro X hX
  refine ⟨hX, ?_⟩
  intro p x hx
  by_cases hp : p ≤ 1
  · have hle : G 0 ≤ G (p - 1) := hG.1.hodge.antitone (by omega)
    rw [h0] at hle
    exact hle (Submodule.mem_top)
  · have hle : G p ≤ G 2 := hG.1.hodge.antitone (by omega)
    have : x = 0 := by
      rw [h2] at hle
      exact hle hx
    subst x
    rw [map_zero]
    exact Submodule.zero_mem _

/-! ### The Hodge norm and the Griffiths--Schmid metric -/

private theorem PeriodDomainGeometryAlg_weightOne_step {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain 1 Q f) (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) (p : ℤ) :
    G p = if p ≤ 0 then ⊤ else if p ≤ 1 then G 1 else ⊥ := by
  by_cases hp0 : p ≤ 0
  · simp only [hp0, if_true]
    apply top_unique
    rw [← h0]
    exact hG.1.hodge.antitone hp0
  · have hp1 : 1 ≤ p := by omega
    by_cases hp2 : p ≤ 1
    · have : p = 1 := by omega
      subst p
      simp
    · simp only [hp0, hp2, if_false]
      apply bot_unique
      rw [← h2]
      exact hG.1.hodge.antitone (by omega)

private theorem PeriodDomainGeometryAlg_weightOne_piece {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain 1 Q f) (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) (p : ℤ) :
    d1_hodgePiece 1 (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p, 1 - p) =
      if p = 1 then G 1 else if p = 0 then (G 1).map (sigmaQ V) else ⊥ := by
  simp only [d1_hodgePiece, sub_add_cancel, if_true]
  by_cases hp1 : p = 1
  · subst p
    norm_num
    rw [h0, d1_map_sigmaQ_top]
    exact le_top
  by_cases hp0 : p = 0
  · subst p
    simp [h0]
  have hcases : p < 0 ∨ 1 < p := by omega
  rcases hcases with hp | hp
  · have hnp : ¬ 1 - p ≤ 1 := by omega
    have hp' : ¬ 1 ≤ p := by omega
    rw [PeriodDomainGeometryAlg_weightOne_step Q f hG h0 h2 p,
      PeriodDomainGeometryAlg_weightOne_step Q f hG h0 h2 (1 - p)]
    simp [hp.le, hp', hnp, hp1, hp0]
  · have hnp : ¬ p ≤ 1 := by omega
    have hp' : ¬ p ≤ 0 := by omega
    rw [PeriodDomainGeometryAlg_weightOne_step Q f hG h0 h2 p]
    simp [hp', hnp, hp1, hp0]

private theorem PeriodDomainGeometryAlg_weightOne_proj_one {G : d1b_Flag V}
    (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) (hS : e1bor_IsSiegelPoint Q (G 1)) :
    d1b_hodgeProj 1 G 1 = (G 1).projection ((G 1).map (sigmaQ V)) hS.isCompl := by
  have hp : d1_hodgePiece 1 (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (1, 1 - 1) = G 1 := by
    norm_num [d1_hodgePiece]
    rw [h0, d1_map_sigmaQ_top]
    exact le_top
  have hc : G (1 + 1) ⊔ (G (1 - 1 + 1)).map (sigmaQ V) = (G 1).map (sigmaQ V) := by
    norm_num
    simp [h2]
  rw [d1b_hodgeProj, hp, hc]
  simp [hS.isCompl, Submodule.projection]

private theorem PeriodDomainGeometryAlg_weightOne_proj_zero {G : d1b_Flag V}
    (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) (hS : e1bor_IsSiegelPoint Q (G 1)) :
    d1b_hodgeProj 1 G 0 = ((G 1).map (sigmaQ V)).projection (G 1) hS.isCompl.symm := by
  have hp : d1_hodgePiece 1 (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (0, 1 - 0) =
      (G 1).map (sigmaQ V) := by simp [d1_hodgePiece, h0]
  have hc : G (0 + 1) ⊔ (G (1 - 0 + 1)).map (sigmaQ V) = G 1 := by
    norm_num
    simp [h2]
  rw [d1b_hodgeProj, hp, hc]
  simp [hS.isCompl.symm, Submodule.projection]

private theorem PeriodDomainGeometryAlg_proj_eq_zero_of_piece_eq_bot (m : ℤ) (G : d1b_Flag V)
    (p : ℤ) (hp : d1_hodgePiece m (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p, m - p) = ⊥) :
    d1b_hodgeProj m G p = 0 := by
  rw [d1b_hodgeProj, hp]
  split
  · apply LinearMap.ext
    intro x
    change (((⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)).projectionOnto _ _ x : ℂ ⊗[ℚ] V)) = 0
    simpa only [Submodule.mem_bot] using
      (Submodule.coe_mem ((⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)).projectionOnto _ _ x))
  · rfl

private theorem PeriodDomainGeometryAlg_weightOne_proj_other {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain 1 Q f) (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) (p : ℤ)
    (hp1 : p ≠ 1) (hp0 : p ≠ 0) : d1b_hodgeProj 1 G p = 0 := by
  apply PeriodDomainGeometryAlg_proj_eq_zero_of_piece_eq_bot
  rw [PeriodDomainGeometryAlg_weightOne_piece Q f hG h0 h2 p]
  simp [hp1, hp0]

private theorem PeriodDomainGeometryAlg_weightOne_weil {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain 1 Q f) (h0 : G 0 = ⊤) (h2 : G 2 = ⊥)
    (hS : e1bor_IsSiegelPoint Q (G 1)) :
    d1b_weil 1 G = Complex.I • (G 1).projection ((G 1).map (sigmaQ V)) hS.isCompl -
      Complex.I • ((G 1).map (sigmaQ V)).projection (G 1) hS.isCompl.symm := by
  rw [d1b_weil, finsum_eq_sum_of_support_subset (s := {0, 1})]
  · simp [PeriodDomainGeometryAlg_weightOne_proj_one Q h0 h2 hS,
      PeriodDomainGeometryAlg_weightOne_proj_zero Q h0 h2 hS, Iexp]
    abel
  · intro p hp
    simp only [Function.mem_support] at hp
    by_contra hmem
    have hp1 : p ≠ 1 := by intro h; subst p; simp at hmem
    have hp0 : p ≠ 0 := by intro h; subst p; simp at hmem
    rw [PeriodDomainGeometryAlg_weightOne_proj_other Q f hG h0 h2 p hp1 hp0, smul_zero] at hp
    exact hp rfl

private theorem PeriodDomainGeometryAlg2_hodgePiece_isCompl {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) :
    IsCompl (d1_hodgePiece n G (p, n - p))
      (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)) := by
  change IsCompl (d1_hodgePiece n (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p, n - p))
    (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V))
  unfold d1_hodgePiece
  rw [if_pos (by omega)]
  simp only [Prod.fst, Prod.snd]
  refine ⟨d1hs_disjoint_sup hG.1.hodge p, ?_⟩
  rw [codisjoint_iff]
  calc
    (G p ⊓ (G (n - p)).map (sigmaQ V)) ⊔
        (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)) =
      (G (p + 1) ⊔ (G p ⊓ (G (n - p)).map (sigmaQ V))) ⊔
        (G (n - p + 1)).map (sigmaQ V) := by ac_rfl
    _ = G p ⊔ (G (n - p + 1)).map (sigmaQ V) := by
      rw [d1hs_split hG.1.hodge p]
    _ = ⊤ := (hG.1.hodge.isCompl p).sup_eq_top

private theorem PeriodDomainGeometryAlg2_hodgeProj_apply_of_mem {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) : d1b_hodgeProj n G p x = x := by
  rw [d1b_hodgeProj, dif_pos (PeriodDomainGeometryAlg2_hodgePiece_isCompl n Q f hG p)]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left
      (PeriodDomainGeometryAlg2_hodgePiece_isCompl n Q f hG p) hx)

private theorem PeriodDomainGeometryAlg2_hodgeProj_apply_of_mem_ne {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) {p r : ℤ} (hpr : r ≠ p) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) : d1b_hodgeProj n G r x = 0 := by
  have hx' : x ∈ G p ⊓ (G (n - p)).map (sigmaQ V) := by
    change x ∈ if p + (n - p) = n then G p ⊓ (G (n - p)).map (sigmaQ V) else ⊥ at hx
    rwa [if_pos (by omega)] at hx
  have hxR : x ∈ G (r + 1) ⊔ (G (n - r + 1)).map (sigmaQ V) := by
    rcases lt_or_gt_of_ne hpr with hrp | hpr'
    · exact Submodule.mem_sup_left ((hG.1.hodge.antitone (by omega)) hx'.1)
    · exact Submodule.mem_sup_right
        (d1hs_map_sigmaQ_mono (hG.1.hodge.antitone (by omega)) hx'.2)
  rw [d1b_hodgeProj, dif_pos (PeriodDomainGeometryAlg2_hodgePiece_isCompl n Q f hG r)]
  exact Submodule.coe_eq_zero.mpr
    (Submodule.projectionOnto_apply_of_mem_right
      (PeriodDomainGeometryAlg2_hodgePiece_isCompl n Q f hG r) hxR)

private theorem PeriodDomainGeometryAlg2_weil_apply_of_mem {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) :
    d1b_weil n G x = Iexp (2 * p - n) • x := by
  unfold d1b_weil
  have hfin : Function.HasFiniteSupport
      (fun r : ℤ ↦ Iexp (2 * r - n) • d1b_hodgeProj n G r) := by
    obtain ⟨c, hc⟩ := hG.1.hodge.separated
    refine ((Finset.Icc (n - c + 1) (c - 1)).finite_toSet.subset ?_)
    intro r hr
    simp only [Function.mem_support, ne_eq] at hr ⊢
    by_contra hrs
    have hmem : ¬ (n - c + 1 ≤ r ∧ r ≤ c - 1) := by simpa using hrs
    have hrange : r < n - c + 1 ∨ c - 1 < r := by omega
    have hpiece : d1_hodgePiece n G (r, n - r) = ⊥ := by
      simp only [d1_hodgePiece, if_pos (by omega)]
      rcases hrange with hrange | hrange
      · have hle : G (n - r) ≤ G c := hG.1.hodge.antitone (by omega)
        rw [hc] at hle
        rw [show G (n - r) = ⊥ from bot_unique hle, Submodule.map_bot, inf_bot_eq]
        simp
      · have hle : G r ≤ G c := hG.1.hodge.antitone (by omega)
        rw [hc] at hle
        rw [show G r = ⊥ from bot_unique hle, bot_inf_eq]
        simp
    rw [PeriodDomainGeometryAlg_proj_eq_zero_of_piece_eq_bot n G r hpiece, smul_zero] at hr
    exact hr rfl
  let ev : Module.End ℂ (ℂ ⊗[ℚ] V) →+ ℂ ⊗[ℚ] V :=
    { toFun := fun A ↦ A x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  calc
    (∑ᶠ r : ℤ, Iexp (2 * r - n) • d1b_hodgeProj n G r) x =
        ∑ᶠ r : ℤ, (Iexp (2 * r - n) • d1b_hodgeProj n G r) x :=
      map_finsum ev hfin
    _ = (Iexp (2 * p - n) • d1b_hodgeProj n G p) x := finsum_eq_single _ p (by
      intro r hr
      simp only [LinearMap.smul_apply,
        PeriodDomainGeometryAlg2_hodgeProj_apply_of_mem_ne n Q f hG hr hx, smul_zero])
    _ = _ := by simp only [LinearMap.smul_apply,
        PeriodDomainGeometryAlg2_hodgeProj_apply_of_mem n Q f hG p hx]

private theorem PeriodDomainGeometryAlg2_hodgeNormSq_pos_of_mem {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) (hx0 : x ≠ 0) :
    0 < d1b_hodgeNormSq n Q G x := by
  unfold d1b_hodgeNormSq d1b_hodgeForm
  rw [PeriodDomainGeometryAlg2_weil_apply_of_mem n Q f hG p hx]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  convert hG.1.riemann_second p (n - p) (by omega) x hx hx0 using 1 <;> ring

private theorem PeriodDomainGeometryAlg2_hodgeForm_eq_zero_of_mem_ne {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) {p r : ℤ} (hpr : p ≠ r)
    {x y : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (p, n - p))
    (hy : y ∈ d1_hodgePiece n G (r, n - r)) : d1b_hodgeForm n Q G x y = 0 := by
  have hsig : sigmaQ V y ∈ d1_hodgePiece n G (n - r, r) := by
    rw [← d1_hodgePiece_conj n G r (n - r)]
    exact ⟨y, hy, rfl⟩
  have hne : (n - r, r) ≠ (n - p, p) := by
    intro h
    exact hpr (congrArg Prod.snd h).symm
  unfold d1b_hodgeForm
  rw [PeriodDomainGeometryAlg2_weil_apply_of_mem n Q f hG p hx]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [d1_fiber_orthogonal hG.1 p (n - p) (n - r) r hne x hx (sigmaQ V y) hsig,
    mul_zero]

theorem d1b_hodgeNormSq_pos_aux {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {x : ℂ ⊗[ℚ] V} (hx : x ≠ 0) : 0 < d1b_hodgeNormSq n Q G x := by
  classical
  let H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) := d1_hodgePiece n G
  let hInt : DirectSum.IsInternal H := d1_hodgePiece_isInternal hG.1.hodge
  letI : DirectSum.Decomposition H := hInt.chooseDecomposition
  let d := DirectSum.decompose H x
  let s : Finset (ℤ × ℤ) := d.support
  let z : ℤ × ℤ → ℂ ⊗[ℚ] V := fun i ↦ (d i : ℂ ⊗[ℚ] V)
  have hzmem (i) : z i ∈ d1_hodgePiece n G i := (d i).2
  have hsum : ∑ i ∈ s, z i = x := by
    simpa [H, d, s, z] using DirectSum.sum_support_decompose H x
  have hsne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hsum
    simp only [Finset.sum_empty] at hsum
    exact hx hsum.symm
  have hz0 {i} (hi : i ∈ s) : z i ≠ 0 := by
    have hdi : d i ≠ 0 := by simpa [s] using hi
    exact fun h ↦ hdi (Subtype.ext h)
  have hweight {i} (hi : i ∈ s) : i.1 + i.2 = n := by
    by_contra hiw
    have hbot : d1_hodgePiece n G i = ⊥ := d1_hodgePiece_supported n G i hiw
    have : z i = 0 := by
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ hzmem i)
    exact hz0 hi this
  have hdiag {i} (hi : i ∈ s) : 0 < (d1b_hodgeForm n Q G (z i) (z i)).re := by
    obtain ⟨p, q⟩ := i
    have hpq : p + q = n := hweight hi
    have hq : q = n - p := by omega
    subst q
    exact PeriodDomainGeometryAlg2_hodgeNormSq_pos_of_mem n Q f hG p (hzmem (p, n - p)) (hz0 hi)
  have hoff {i j} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
      d1b_hodgeForm n Q G (z i) (z j) = 0 := by
    obtain ⟨p, q⟩ := i
    obtain ⟨r, u⟩ := j
    have hpq : p + q = n := hweight hi
    have hru : r + u = n := hweight hj
    have hpr : p ≠ r := by
      intro h
      apply hij
      apply Prod.ext h
      omega
    have hq : q = n - p := by omega
    have hu : u = n - r := by omega
    subst q
    subst u
    exact PeriodDomainGeometryAlg2_hodgeForm_eq_zero_of_mem_ne n Q f hG hpr
      (hzmem (p, n - p)) (hzmem (r, n - r))
  have hform : d1b_hodgeForm n Q G (∑ i ∈ s, z i) (∑ i ∈ s, z i) =
      ∑ i ∈ s, d1b_hodgeForm n Q G (z i) (z i) := by
    unfold d1b_hodgeForm
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i (fun j hj hji ↦ by
      have hz := hoff hi hj hji.symm
      unfold d1b_hodgeForm at hz
      simpa using hz) (fun h ↦ (h hi).elim)]
  rw [← hsum]
  unfold d1b_hodgeNormSq
  rw [hform]
  have hre : (∑ i ∈ s, d1b_hodgeForm n Q G (z i) (z i)).re =
      ∑ i ∈ s, (d1b_hodgeForm n Q G (z i) (z i)).re := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hre]
  exact Finset.sum_pos (fun i hi ↦ hdiag hi) hsne

theorem d1b_hodgeNormSq_weightOne_aux {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain 1 Q f)
    (h0 : G 0 = ⊤) (h2 : G 2 = ⊥) (hS : e1bor_IsSiegelPoint Q (G 1)) (x : ℂ ⊗[ℚ] V) :
    d1b_hodgeNormSq 1 Q G x = e1bor_hodgeNorm hS x := by
  let a := hS.p1 x
  let b := x - a
  have ha : a ∈ G 1 := hS.p1_mem x
  have hb : b ∈ (G 1).map (sigmaQ V) := hS.sub_p1_mem x
  have hsiga : sigmaQ V a ∈ (G 1).map (sigmaQ V) := e1bor_sigma_mem_map ha
  have hsigb : sigmaQ V b ∈ G 1 := by
    rwa [e1bor_mem_map_sigma] at hb
  have hab : Q.baseChange ℂ a (sigmaQ V b) = 0 := hG.1.riemann_first 1 a ha _ hsigb
  have hba : Q.baseChange ℂ b (sigmaQ V a) = 0 := by
    have h := d1hs_baseChange_sigmaQ Q a (sigmaQ V b)
    rw [sigmaQ_involutive, hab, map_zero] at h
    have hs := d1hs_baseChange_symm (n := 1) (Q := Q) hG.1.symm b (sigmaQ V a)
    rw [hs, h]
    simp
  have hp1 : (G 1).projection ((G 1).map (sigmaQ V)) hS.isCompl x = a := rfl
  have hp0 : ((G 1).map (sigmaQ V)).projection (G 1) hS.isCompl.symm x = b := by
    apply e1bor_proj_eq hS.isCompl.symm hb ha
    dsimp [b]
    abel
  rw [d1b_hodgeNormSq, d1b_hodgeForm,
    PeriodDomainGeometryAlg_weightOne_weil Q f hG h0 h2 hS]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hp1, hp0,
    map_sub, map_mul, LinearMap.sub_apply]
  have hx : x = a + b := by dsimp [b]; abel
  rw [hx, map_add]
  simp only [LinearMap.add_apply, map_add, mul_add]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hab, hba]
  simp [e1bor_hodgeNorm, e1bor_hq, a, b]

/- The factor `2` is sharp on the weight-one example `F_i`, `F_{2i}`. -/
theorem d1b_caraDist_le_dist_aux {G₁ G₂ : d1b_Flag V}
    (hQ : ∀ x y, Q x y = -Q y x)
    (h₁ : G₁ ∈ d1_PeriodDomain 1 Q f) (h₂ : G₂ ∈ d1_PeriodDomain 1 Q f)
    (hS₁ : e1bor_IsSiegelPoint Q (G₁ 1)) (hS₂ : e1bor_IsSiegelPoint Q (G₂ 1)) :
    e1bor_caraDist hQ hS₁ hS₂ ≤ 2 * d1b_dist 1 Q f G₁ G₂ := by
  exact PeriodDomainGeometryScaf_caraDist_infimum Q f hQ h₁ h₂ hS₁ hS₂

theorem d1b_hodgeNormSq_act_aux {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x : ℂ ⊗[ℚ] V) : d1b_hodgeNormSq n Q (d1b_act g G) (g x) = d1b_hodgeNormSq n Q G x := by
  have hmap_sigma (P : Submodule ℂ (ℂ ⊗[ℚ] V)) :
      (P.map g.toLinearMap).map (sigmaQ V) = (P.map (sigmaQ V)).map g.toLinearMap := by
    ext y
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨sigmaQ V z, ⟨z, hz, rfl⟩, hg.sigma z⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (hg.sigma z).symm⟩
  have hpiece (p : ℤ) :
      d1_hodgePiece n (d1b_act g G) (p, n - p) =
        (d1_hodgePiece n G (p, n - p)).map g.toLinearMap := by
    simp only [d1_hodgePiece, add_sub_cancel, if_true, d1b_act]
    rw [hmap_sigma, Submodule.map_inf _ g.injective]
  have hcomp (p : ℤ) :
      d1b_act g G (p + 1) ⊔ (d1b_act g G (n - p + 1)).map (sigmaQ V) =
        (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)).map g.toLinearMap := by
    simp only [d1b_act, hmap_sigma, Submodule.map_sup]
  have hprojection (P R : Submodule ℂ (ℂ ⊗[ℚ] V)) (h : IsCompl P R) (y : ℂ ⊗[ℚ] V) :
      (P.map g.toLinearMap).projection (R.map g.toLinearMap) (Submodule.isCompl_map g h) (g y) =
        g (P.projection R h y) := by
    let a := P.projection R h y
    have ha : a ∈ P := Submodule.projection_apply_mem h y
    have hyr : y - a ∈ R := by
      have heq := Submodule.projection_add_projection_eq_self h y
      rw [show y - a = R.projection P h.symm y by
        calc
          y - a = (a + R.projection P h.symm y) - a := by rw [heq]
          _ = R.projection P h.symm y := by abel]
      exact Submodule.projection_apply_mem h.symm y
    have hga : g a ∈ P.map g.toLinearMap := ⟨a, ha, rfl⟩
    have hzero : (P.map g.toLinearMap).projection (R.map g.toLinearMap)
        (Submodule.isCompl_map g h) (g (y - a)) = 0 :=
      Submodule.projection_apply_of_mem_right (Submodule.isCompl_map g h) ⟨y - a, hyr, rfl⟩
    rw [map_sub] at hzero
    have := congrArg (fun z ↦ z + g a) hzero
    simpa [map_sub, Submodule.projection_apply_of_mem_left (Submodule.isCompl_map g h) hga]
      using this
  have hproj (p : ℤ) (y : ℂ ⊗[ℚ] V) :
      d1b_hodgeProj n (d1b_act g G) p (g y) = g (d1b_hodgeProj n G p y) := by
    let P := d1_hodgePiece n G (p, n - p)
    let R := G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)
    have hiff : IsCompl (P.map g.toLinearMap) (R.map g.toLinearMap) ↔ IsCompl P R := by
      constructor
      · intro h
        have hm := Submodule.isCompl_map g.symm h
        have hp : (P.map g.toLinearMap).map g.symm.toLinearMap = P := by
          ext z
          simp
        have hr : (R.map g.toLinearMap).map g.symm.toLinearMap = R := by
          ext z
          simp
        rwa [hp, hr] at hm
      · exact Submodule.isCompl_map g
    rw [d1b_hodgeProj, d1b_hodgeProj, hpiece, hcomp]
    by_cases h : IsCompl P R
    · rw [dif_pos h, dif_pos (hiff.mpr h)]
      change (P.map g.toLinearMap).projection (R.map g.toLinearMap) _ (g y) =
        g (P.projection R h y)
      exact hprojection P R h y
    · rw [dif_neg h, dif_neg (hiff.not.mpr h)]
      simp
  have hweil : d1b_weil n (d1b_act g G) (g x) = g (d1b_weil n G x) := by
    obtain ⟨c, hc⟩ := hG.1.hodge.separated
    let s : Finset ℤ := Finset.Icc (n - c + 1) (c - 1)
    have hsupp (H : d1b_Flag V) (hH : d1_IsHodgeFiltration n H) (hcH : H c = ⊥) :
        Function.support (fun p : ℤ ↦ Iexp (2 * p - n) • d1b_hodgeProj n H p) ⊆ s := by
      intro p hp
      by_contra hmem
      have hmem2 : ¬ (n - c + 1 ≤ p ∧ p ≤ c - 1) := by simpa [s] using hmem
      have hmem' : p < n - c + 1 ∨ c - 1 < p := by
        omega
      have hbot : d1_hodgePiece n H (p, n - p) = ⊥ := by
        simp only [d1_hodgePiece, add_sub_cancel, if_true]
        rcases hmem' with hp | hp
        · have hle : H (n - p) ≤ H c := hH.antitone (by omega)
          rw [hcH] at hle
          rw [show H (n - p) = ⊥ from bot_unique hle, Submodule.map_bot, inf_bot_eq]
        · have hle : H p ≤ H c := hH.antitone (by omega)
          rw [hcH] at hle
          rw [show H p = ⊥ from bot_unique hle, bot_inf_eq]
      change Iexp (2 * p - n) • d1b_hodgeProj n H p ≠ 0 at hp
      rw [PeriodDomainGeometryAlg_proj_eq_zero_of_piece_eq_bot n H p hbot, smul_zero] at hp
      exact hp rfl
    have hact := d1b_act_mem_aux n Q f hg hG
    have hsumG : (∑ᶠ p : ℤ, Iexp (2 * p - n) • d1b_hodgeProj n G p) =
        ∑ p ∈ s, Iexp (2 * p - n) • d1b_hodgeProj n G p := by
      apply finsum_eq_sum_of_support_subset
      exact hsupp G hG.1.hodge hc
    have hsumAct : (∑ᶠ p : ℤ, Iexp (2 * p - n) • d1b_hodgeProj n (d1b_act g G) p) =
        ∑ p ∈ s, Iexp (2 * p - n) • d1b_hodgeProj n (d1b_act g G) p := by
      apply finsum_eq_sum_of_support_subset
      exact hsupp (d1b_act g G) hact.1.hodge (by simp [d1b_act, hc])
    unfold d1b_weil
    rw [hsumG, hsumAct]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hproj]
  unfold d1b_hodgeNormSq d1b_hodgeForm
  rw [hweil, ← hg.sigma x]
  exact congrArg Complex.re (hg.isometry (d1b_weil n G x) (sigmaQ V x))

private theorem PeriodDomainGeometryDist_conj_Iexp (p : ℤ) :
    starRingEnd ℂ (Iexp (2 * p - n)) = (-1 : ℂ) ^ n * Iexp (2 * p - n) := by
  have hI : starRingEnd ℂ Complex.I = (-1 : ℂ) * Complex.I := by simp
  have hsq : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
    rw [← mul_zpow]; norm_num
  have hm : (-1 : ℂ) ^ (2 * p - n) = (-1 : ℂ) ^ n := by
    rw [zpow_sub₀ (by norm_num), zpow_mul]
    norm_num
    calc ((-1 : ℂ) ^ n)⁻¹ = ((-1 : ℂ) ^ n)⁻¹ * (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) := by
          rw [hsq, mul_one]
      _ = (-1 : ℂ) ^ n := by
          rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)), one_mul]
  rw [Iexp, map_zpow₀, hI, mul_zpow, hm]

omit [Module.Finite ℚ V] in
private theorem PeriodDomainGeometryDist_hodgeForm_add_left (G : d1b_Flag V)
    (x x' y : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q G (x + x') y = d1b_hodgeForm n Q G x y + d1b_hodgeForm n Q G x' y := by
  simp [d1b_hodgeForm]

omit [Module.Finite ℚ V] in
private theorem PeriodDomainGeometryDist_hodgeForm_add_right (G : d1b_Flag V)
    (x y y' : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q G x (y + y') = d1b_hodgeForm n Q G x y + d1b_hodgeForm n Q G x y' := by
  simp [d1b_hodgeForm]

private theorem PeriodDomainGeometryDist_hodgeForm_conj_of_mem {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) {p r : ℤ} {x y : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) (hy : y ∈ d1_hodgePiece n G (r, n - r)) :
    starRingEnd ℂ (d1b_hodgeForm n Q G x y) = d1b_hodgeForm n Q G y x := by
  by_cases hpr : p = r
  · subst r
    unfold d1b_hodgeForm
    rw [PeriodDomainGeometryAlg2_weil_apply_of_mem n Q f hG p hx,
      PeriodDomainGeometryAlg2_weil_apply_of_mem n Q f hG p hy]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
    rw [← d1hs_baseChange_sigmaQ, sigmaQ_involutive, PeriodDomainGeometryDist_conj_Iexp,
      d1hs_baseChange_symm hG.1.symm (sigmaQ V x) y]
    have h1 : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by rw [← mul_zpow]; norm_num
    linear_combination (Iexp (2 * p - n) * (Q.baseChange ℂ) y (sigmaQ V x)) * h1
  · rw [PeriodDomainGeometryAlg2_hodgeForm_eq_zero_of_mem_ne n Q f hG hpr hx hy,
      PeriodDomainGeometryAlg2_hodgeForm_eq_zero_of_mem_ne n Q f hG (Ne.symm hpr) hy hx, map_zero]

/-- The Hodge inner product is Hermitian: `h(y, x) = conj h(x, y)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Voisin, *Hodge Theory I*, §6.3. -/
theorem PeriodDomainGeometryDist_hodgeForm_conj {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (x y : ℂ ⊗[ℚ] V) :
    starRingEnd ℂ (d1b_hodgeForm n Q G x y) = d1b_hodgeForm n Q G y x := by
  have htop := (d1_hodgePiece_isInternal hG.1.hodge).submodule_iSup_eq_top
  have hmem (z : ℂ ⊗[ℚ] V) : z ∈ ⨆ i, d1_hodgePiece n G i := by
    rw [htop]; exact Submodule.mem_top
  have hpiece {i : ℤ × ℤ} {z : ℂ ⊗[ℚ] V} (hz : z ∈ d1_hodgePiece n G i) :
      z = 0 ∨ ∃ p, z ∈ d1_hodgePiece n G (p, n - p) := by
    by_cases hi : i.1 + i.2 = n
    · obtain ⟨p, q⟩ := i
      have hq : q = n - p := by simp at hi; omega
      subst hq
      exact Or.inr ⟨p, hz⟩
    · left
      rw [d1_hodgePiece_supported n G i hi] at hz
      exact (Submodule.mem_bot ℂ).mp hz
  refine Submodule.iSup_induction _
    (motive := fun x ↦ ∀ y, starRingEnd ℂ (d1b_hodgeForm n Q G x y) = d1b_hodgeForm n Q G y x)
    (hmem x) ?_ ?_ ?_ y
  · intro i x hx y
    refine Submodule.iSup_induction _
      (motive := fun y ↦ starRingEnd ℂ (d1b_hodgeForm n Q G x y) = d1b_hodgeForm n Q G y x)
      (hmem y) ?_ ?_ ?_
    · intro j y hy
      rcases hpiece hx with rfl | ⟨p, hx⟩
      · simp [d1b_hodgeForm]
      rcases hpiece hy with rfl | ⟨r, hy⟩
      · simp [d1b_hodgeForm]
      exact PeriodDomainGeometryDist_hodgeForm_conj_of_mem n Q f hG hx hy
    · simp [d1b_hodgeForm]
    · intro y y' h h'
      rw [PeriodDomainGeometryDist_hodgeForm_add_right, map_add, h, h',
        PeriodDomainGeometryDist_hodgeForm_add_left]
  · intro y; simp [d1b_hodgeForm]
  · intro x x' h h' y
    rw [PeriodDomainGeometryDist_hodgeForm_add_left, map_add, h, h',
      PeriodDomainGeometryDist_hodgeForm_add_right]

open scoped Matrix ComplexOrder in
/-- The Gram matrix of the Hodge inner product is positive definite.
Source: Griffiths, Amer. J. Math. 90 (1968), §2; Horn--Johnson, *Matrix Analysis*, §7.2. -/
theorem PeriodDomainGeometryDist_gram_posDef {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) : (d1b_gram n Q G).PosDef := by
  set b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, d1b_gram, Matrix.of_apply]
    exact PeriodDomainGeometryDist_hodgeForm_conj n Q f hG _ _
  · intro x hx
    set w : ℂ ⊗[ℚ] V := ∑ i, starRingEnd ℂ (x i) • b i
    have hw : w ≠ 0 := by
      intro h0
      apply hx
      funext i
      have := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h0 i
      simpa using this
    have hval : star x ⬝ᵥ (d1b_gram n Q G *ᵥ x) = d1b_hodgeForm n Q G w w := by
      simp only [w, d1b_hodgeForm, dotProduct, Matrix.mulVec, d1b_gram, Matrix.of_apply,
        map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, Pi.star_apply, RCLike.star_def, Complex.conj_conj, RingHom.id_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hval]
    have hre := d1b_hodgeNormSq_pos_aux n Q f hG hw
    have him : (d1b_hodgeForm n Q G w w).im = 0 :=
      Complex.conj_eq_iff_im.mp (PeriodDomainGeometryDist_hodgeForm_conj n Q f hG w w)
    refine Complex.lt_def.mpr ⟨?_, ?_⟩
    · simpa [d1b_hodgeNormSq] using hre
    · simp [him]

/-- `G_ℝ` preserves the Hodge inner product: `h_{gG}(g x, g y) = h_G(x, y)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §§2--3 (invariance of the Hodge metric under
`G_ℝ`). -/
theorem PeriodDomainGeometryDist_hodgeForm_act {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x y : ℂ ⊗[ℚ] V) :
    d1b_hodgeForm n Q (d1b_act g G) (g x) (g y) = d1b_hodgeForm n Q G x y := by
  have hG' := d1b_act_mem_aux n Q f hg hG
  have hre (H : d1b_Flag V) (hH : H ∈ d1_PeriodDomain n Q f) (u v : ℂ ⊗[ℚ] V) :
      (d1b_hodgeForm n Q H u v).re = (d1b_hodgeNormSq n Q H (u + v) -
        d1b_hodgeNormSq n Q H u - d1b_hodgeNormSq n Q H v) / 2 := by
    unfold d1b_hodgeNormSq
    rw [PeriodDomainGeometryDist_hodgeForm_add_left, PeriodDomainGeometryDist_hodgeForm_add_right,
      PeriodDomainGeometryDist_hodgeForm_add_right,
      ← PeriodDomainGeometryDist_hodgeForm_conj n Q f hH u v]
    simp only [Complex.add_re, Complex.conj_re]
    ring
  have hsmul (H : d1b_Flag V) (u v : ℂ ⊗[ℚ] V) :
      d1b_hodgeForm n Q H u (Complex.I • v) = -Complex.I * d1b_hodgeForm n Q H u v := by
    simp [d1b_hodgeForm, map_smulₛₗ]
  have hreal (u v : ℂ ⊗[ℚ] V) :
      (d1b_hodgeForm n Q (d1b_act g G) (g u) (g v)).re = (d1b_hodgeForm n Q G u v).re := by
    rw [hre _ hG', hre _ hG, ← map_add, d1b_hodgeNormSq_act_aux n Q f hg hG,
      d1b_hodgeNormSq_act_aux n Q f hg hG, d1b_hodgeNormSq_act_aux n Q f hg hG]
  apply Complex.ext (hreal x y)
  have h := hreal x (Complex.I • y)
  rw [map_smul, hsmul, hsmul] at h
  simpa using h

open scoped ComplexOrder in
theorem d1b_gsNormSq_pos_aux {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ≠ 0) : 0 < d1b_gsNormSq n Q G X := by
  have hA : LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _) X ≠ 0 := by
    rwa [Ne, LinearEquiv.map_eq_zero_iff]
  exact PeriodDomainGeometryDist_trace_pos
    (PeriodDomainGeometryDist_gram_posDef n Q f hG).transpose hA

open scoped Matrix in
theorem d1b_gsNormSq_act_aux {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    d1b_gsNormSq n Q (d1b_act g G) (g.conj X) = d1b_gsNormSq n Q G X := by
  set b := Module.finBasis ℂ (ℂ ⊗[ℚ] V)
  set P := LinearMap.toMatrix b b g.toLinearMap
  set R := LinearMap.toMatrix b b g.symm.toLinearMap
  have hRP : R * P = 1 := by
    rw [← LinearMap.toMatrix_comp]
    · rw [show g.symm.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id by ext x; simp]
      exact LinearMap.toMatrix_id b
  have hPR : P * R = 1 := by
    rw [← LinearMap.toMatrix_comp]
    · rw [show g.toLinearMap ∘ₗ g.symm.toLinearMap = LinearMap.id by ext x; simp]
      exact LinearMap.toMatrix_id b
  have hA : LinearMap.toMatrix b b (g.conj X) =
      P * LinearMap.toMatrix b b X * R := by
    rw [LinearEquiv.conj_apply, LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      Matrix.mul_assoc]
  have hexp (y : ℂ ⊗[ℚ] V) : y = ∑ l, b.repr y l • b l := (b.sum_repr y).symm
  have hN : (d1b_gram n Q (d1b_act g G))ᵀ = Rᴴ * (d1b_gram n Q G)ᵀ * R := by
    ext i j
    simp only [Matrix.transpose_apply, d1b_gram, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    have hi : b i = g (g.symm (b i)) := by simp
    have hj : b j = g (g.symm (b j)) := by simp
    rw [hj, hi, PeriodDomainGeometryDist_hodgeForm_act n Q f hg hG,
      hexp (g.symm (b j)), hexp (g.symm (b i))]
    simp only [R, LinearMap.toMatrix_apply, LinearEquiv.coe_coe, d1b_hodgeForm, map_sum,
      map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, RCLike.star_def, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  unfold d1b_gsNormSq
  simp only
  rw [hN, hA, PeriodDomainGeometryDist_trace_congr _ _ _ _ hRP hPR]

/-! ### Curvature -/

theorem d1b_speedSq_contDiffOn_aux (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    ContDiffOn ℝ 2 (d1b_speedSq n Q Φ) U :=
  PeriodDomainGeometryGeo_speedSq_contDiffOn Φ hU hΦ hD

theorem d1b_curvature_horizontal_aux :
    ∃ c : ℝ, 0 < c ∧ ∀ (Φ : ℂ → d1b_Flag V) (U : Set ℂ), IsOpen U →
      (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) →
      d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) U →
      (∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) →
      ∀ z ∈ U, 0 < d1b_speedSq n Q Φ z →
        c * d1b_speedSq n Q Φ z ≤ Δ (fun w ↦ Real.log (d1b_speedSq n Q Φ w)) z := by
  exact PeriodDomainGeometryScaf_laplacian_log_speed n Q f

/-! ### Ahlfors--Schwarz--Pick -/

omit [Module.Finite ℚ V] in
theorem d1b_ahlfors_lemma_aux {c : ℝ} (hc : 0 < c) (lam : ℂ → ℝ)
    (hreg : ContDiffOn ℝ 2 lam {z | 0 < z.im}) (hnn : ∀ z : ℂ, 0 < z.im → 0 ≤ lam z)
    (hcurv : ∀ z : ℂ, 0 < z.im → 0 < lam z → c * lam z ≤ Δ (fun w ↦ Real.log (lam w)) z) :
    ∀ z : ℂ, 0 < z.im → lam z ≤ 2 / (c * z.im ^ 2) :=
  PeriodDomainGeometryDist_ahlfors hc lam hreg hnn hcurv

theorem d1b_speedSq_le_horizontal_aux :
    ∃ A : ℝ, 0 < A ∧ ∀ Φ : ℂ → d1b_Flag V,
      (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) {z | 0 < z.im}) →
      d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) {z | 0 < z.im} →
      (∀ z : ℂ, 0 < z.im → Φ z ∈ d1_PeriodDomain n Q f) →
      ∀ z : ℂ, 0 < z.im → d1b_speedSq n Q Φ z ≤ A / z.im ^ 2 := by
  obtain ⟨c, hc, hcurv⟩ := d1b_curvature_horizontal_aux n Q f
  refine ⟨2 / c, by positivity, fun Φ hΦ hhor hD z hz ↦ ?_⟩
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hnn : ∀ w : ℂ, 0 < w.im → 0 ≤ d1b_speedSq n Q Φ w := by
    intro w hw
    by_cases hX : d1b_tangent Q Φ w = 0
    · simp [d1b_speedSq, hX, d1b_gsNormSq]
    · exact (d1b_gsNormSq_pos_aux n Q f (hD w hw) hX).le
  have h := d1b_ahlfors_lemma_aux hc (d1b_speedSq n Q Φ)
    (d1b_speedSq_contDiffOn_aux n Q f Φ hUo hΦ hD) hnn
    (fun w hw hpos ↦ hcurv Φ _ hUo hΦ hhor hD w hw hpos) z hz
  rwa [div_div]

/-! ### The induced distance -/

theorem d1b_dist_comm_aux (G₁ G₂ : d1b_Flag V) : d1b_dist n Q f G₁ G₂ = d1b_dist n Q f G₂ G₁ := by
  open scoped Pointwise in
    have hmap : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have hrev (G₁ G₂ : d1b_Flag V) (γ : ℝ → d1b_Flag V)
        (hγ : d1b_IsAdmissible n Q f γ ∧ γ 0 = G₂ ∧ γ 1 = G₁) :
        d1b_IsAdmissible n Q f (fun t ↦ γ (1 - t)) ∧
          (fun t ↦ γ (1 - t)) 0 = G₁ ∧ (fun t ↦ γ (1 - t)) 1 = G₂ := by
      refine ⟨⟨?_, hγ.1.2.1.comp (continuous_const.sub continuous_id).continuousOn hmap, ?_⟩, ?_, ?_⟩
      · intro t ht
        exact hγ.1.1 _ (hmap ht)
      · intro t ht
        have hc := hγ.1.2.2 (1 - t) (hmap ht)
        have ha : ContDiffWithinAt ℝ 1 (fun s : ℝ ↦ 1 - s) (Icc 0 1) t :=
          (contDiff_const.sub contDiff_id).contDiffWithinAt
        exact hc.comp t ha hmap
      · simpa using hγ.2.2
      · simpa using hγ.2.1
    have hle (A B : d1b_Flag V) : d1b_dist n Q f A B ≤ d1b_dist n Q f B A := by
      simp only [d1b_dist, le_iInf_iff]
      intro γ hγ
      let δ : ℝ → d1b_Flag V := fun t ↦ γ (1 - t)
      refine iInf_le_of_le δ (iInf_le_of_le (hrev A B γ hγ) ?_)
      apply le_of_eq
      apply congrArg ENNReal.ofReal
      change (∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q (fun s ↦ γ (1 - s)) t) = _
      have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
          d1b_curveSpeed n Q (fun s ↦ γ (1 - s)) t = d1b_curveSpeed n Q γ (1 - t) := by
        intro t ht
        unfold d1b_curveSpeed
        have hset : ((1 : ℝ) +ᵥ (-(Icc (0 : ℝ) 1) : Set ℝ)) = Icc 0 1 := by
          ext u
          simp
        have hd := derivWithin_comp_const_sub
          (f := fun s ↦ (d1b_chartInv Q (γ (1 - t)) (d1b_conj (γ (1 - t))) (γ s)).1)
          (s := Icc (0 : ℝ) 1) (x := t) (a := 1)
        rw [hset] at hd
        rw [hd]
        simp [d1b_gsNormSq]
      calc
        _ = ∫ t in (0 : ℝ)..1, d1b_curveSpeed n Q γ (1 - t) :=
          intervalIntegral.integral_congr (fun t ht ↦ hspeed t (by simpa using ht))
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_left (fun t ↦ d1b_curveSpeed n Q γ t) 1]
          norm_num
    exact le_antisymm (hle G₁ G₂) (hle G₂ G₁)

theorem d1b_dist_triangle_aux (G₁ G₂ G₃ : d1b_Flag V) :
    d1b_dist n Q f G₁ G₃ ≤ d1b_dist n Q f G₁ G₂ + d1b_dist n Q f G₂ G₃ :=
  PeriodDomainGeometryDist_dist_triangle n Q f G₁ G₂ G₃

theorem d1b_dist_pos_aux {G₁ G₂ : d1b_Flag V} (h : G₁ ≠ G₂) : 0 < d1b_dist n Q f G₁ G₂ :=
  PeriodDomainGeometryGeo_dist_pos n Q f (fun _ hG _ hX ↦ d1b_gsNormSq_pos_aux n Q f hG hX) h

theorem d1b_dist_act_aux {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)} (hg : e1bor_IsRealIsometry Q g)
    (G₁ G₂ : d1b_Flag V) :
    d1b_dist n Q f (d1b_act g G₁) (d1b_act g G₂) = d1b_dist n Q f G₁ G₂ := by
  have hsub := d1b_periodDomain_subset_compactDual_aux n Q f
  have hemb (G : d1b_Flag V) (hG : G ∈ d1_PeriodDomain n Q f) :
      IsEmbedding (fun Y : d1b_nilCoord Q (d1b_conj G) ↦ d1b_cell G (Y : _)) :=
    d1b_isEmbedding_cell_aux n Q f hG.1.nondegenerate hG.1.symm (hsub hG)
      (d1b_conj_mem_aux n Q f hG).1 (d1b_conj_mem_aux n Q f hG).2
  have hrange (G : d1b_Flag V) (hG : G ∈ d1_PeriodDomain n Q f) :
      ∀ᶠ H : d1b_Flag V in 𝓝 G, H ∈ d1_PeriodDomain n Q f →
        H ∈ range (fun Y : d1b_nilCoord Q (d1b_conj G) ↦ d1b_cell G (Y : _)) := by
    have hC := d1b_conj_mem_aux n Q f hG
    have hR := d1b_range_cell_aux n Q f hG.1.nondegenerate hG.1.symm (hsub hG) hC.1 hC.2
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp (d1b_isOpen_opposite_aux n Q f (d1b_conj G))
    have hGU : G ∈ U := by
      have : (⟨G, hsub hG⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]; exact hC.2
      exact this
    filter_upwards [hU.mem_nhds hGU] with H hH hHD
    rw [hR]
    refine ⟨hsub hHD, ?_⟩
    have : (⟨H, hsub hHD⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' U := hH
    rw [hUeq] at this
    exact this
  have key (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) (hg : e1bor_IsRealIsometry Q g)
      (G₁ G₂ : d1b_Flag V) :
      d1b_dist n Q f (d1b_act g G₁) (d1b_act g G₂) ≤ d1b_dist n Q f G₁ G₂ :=
    PeriodDomainGeometryDist_dist_act_le n Q f hg (fun G hG ↦ d1b_act_mem_aux n Q f hg hG)
      (fun G hG X ↦ d1b_gsNormSq_act_aux n Q f hg hG X) hemb hrange G₁ G₂
  have hback (G : d1b_Flag V) : d1b_act g.symm (d1b_act g G) = G := by
    funext p
    simp only [d1b_act, Submodule.map_comp]
    ext x
    simp
  refine le_antisymm (key g hg G₁ G₂) ?_
  have := key g.symm hg.symm (d1b_act g G₁) (d1b_act g G₂)
  rwa [hback, hback] at this

theorem d1b_dist_le_integral_aux (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U)
    (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) {c : ℝ → ℂ} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) :
    d1b_dist n Q f (Φ (c 0)) (Φ (c 1)) ≤ ENNReal.ofReal
      (∫ t in (0 : ℝ)..1, Real.sqrt (d1b_speedSq n Q Φ (c t)) * ‖derivWithin c (Icc 0 1) t‖) := by
  have hsub := d1b_periodDomain_subset_compactDual_aux n Q f
  have hcont := PeriodDomainGeometryDist_continuousOn_of_holomorphic Φ hΦ
  refine PeriodDomainGeometryDist_dist_le_integral n Q f Φ hU hΦ hD
    ((d1b_holomorphic_iff_chart_aux n Q f Φ hU hcont hD).mp hΦ) ?_ ?_ ?_
    (fun G hG ↦ (d1b_conj_mem_aux n Q f hG).2) hc hcU
  · intro G₀ G₁ h₀ h₁
    exact d1b_analyticOnNhd_transition_aux n Q f h₀.1.nondegenerate h₀.1.symm (hsub h₁)
      (d1b_conj_mem_aux n Q f h₁).1 (hsub h₀) (d1b_conj_mem_aux n Q f h₀).1
      (d1b_conj_mem_aux n Q f h₁).2 (d1b_conj_mem_aux n Q f h₀).2
  · intro G H hG hH hopp
    rw [d1b_range_cell_aux n Q f hG.1.nondegenerate hG.1.symm (hsub hG)
      (d1b_conj_mem_aux n Q f hG).1 (d1b_conj_mem_aux n Q f hG).2]
    exact ⟨hsub hH, hopp⟩
  · intro C H₀ hH₀ ho
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (d1b_isOpen_opposite_aux n Q f C)
    have hH₀O : H₀ ∈ O := by
      have : (⟨H₀, hsub hH₀⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' O := by
        rw [hOeq]; exact ho
      exact this
    filter_upwards [hO.mem_nhds hH₀O] with H hH hHD
    have : (⟨H, hsub hHD⟩ : d1b_CompactDual n Q f) ∈ Subtype.val ⁻¹' O := hH
    rw [hOeq] at this
    exact this

omit [Module.Finite ℚ V] in
theorem d1b_exists_hyperbolic_curve_aux (z₁ z₂ : ℍ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = z₁ ∧ c 1 = z₂ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im) ∧
      ∫ t in (0 : ℝ)..1, ‖derivWithin c (Icc 0 1) t‖ / (c t).im = dist z₁ z₂ :=
  PeriodDomainGeometryDist_exists_geodesic z₁ z₂

theorem d1b_dist_le_horizontal_aux :
    ∃ A : ℝ, 0 < A ∧ ∀ Φ : ℂ → d1b_Flag V,
      (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) {z | 0 < z.im}) →
      d1_IsHorizontalOn ℂ (Φ : ℂ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) {z | 0 < z.im} →
      (∀ z : ℂ, 0 < z.im → Φ z ∈ d1_PeriodDomain n Q f) →
      ∀ z₁ z₂ : ℍ, d1b_dist n Q f (Φ z₁) (Φ z₂) ≤ ENNReal.ofReal (A * dist z₁ z₂) := by
  obtain ⟨A, hA, hsp⟩ := d1b_speedSq_le_horizontal_aux n Q f
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA, fun Φ hΦ hhor hD z₁ z₂ ↦ ?_⟩
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨c, hc, hc0, hc1, hcim, hlen⟩ := d1b_exists_hyperbolic_curve_aux z₁ z₂
  have h := d1b_dist_le_integral_aux n Q f Φ hUo hΦ hD hc hcim
  rw [hc0, hc1] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcc : ContinuousOn c (Icc 0 1) := hc.continuousOn
  have hdc : ContinuousOn (fun t ↦ ‖derivWithin c (Icc 0 1) t‖) (Icc 0 1) :=
    (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  have hsc : ContinuousOn (d1b_speedSq n Q Φ) {z : ℂ | 0 < z.im} :=
    (d1b_speedSq_contDiffOn_aux n Q f Φ hUo hΦ hD).continuousOn
  have hint1 : IntervalIntegrable (fun t ↦ Real.sqrt (d1b_speedSq n Q Φ (c t)) *
      ‖derivWithin c (Icc 0 1) t‖) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((hsc.comp hcc fun t ht ↦ hcim t ht).sqrt).mul hdc
  have hint2 : IntervalIntegrable (fun t ↦ Real.sqrt A * (‖derivWithin c (Icc 0 1) t‖ /
      (c t).im)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hdc.div (Complex.continuous_im.comp_continuousOn hcc)
      fun t ht ↦ (hcim t ht).ne')
  rw [← hlen, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
  have hy := hcim t ht
  have h1 : Real.sqrt (d1b_speedSq n Q Φ (c t)) ≤ Real.sqrt A / (c t).im := by
    calc Real.sqrt (d1b_speedSq n Q Φ (c t)) ≤ Real.sqrt (A / (c t).im ^ 2) :=
          Real.sqrt_le_sqrt (hsp Φ hΦ hhor hD (c t) hy)
      _ = Real.sqrt A / (c t).im := by
          rw [Real.sqrt_div' A (sq_nonneg _), Real.sqrt_sq hy.le]
  calc Real.sqrt (d1b_speedSq n Q Φ (c t)) * ‖derivWithin c (Icc 0 1) t‖ ≤
        Real.sqrt A / (c t).im * ‖derivWithin c (Icc 0 1) t‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = Real.sqrt A * (‖derivWithin c (Icc 0 1) t‖ / (c t).im) := by ring

theorem d1b_hodgeNormSq_le_exp_dist_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ G₁ G₂ : d1b_Flag V, G₁ ∈ d1_PeriodDomain n Q f →
      G₂ ∈ d1_PeriodDomain n Q f → ∀ r : ℝ, 0 ≤ r →
      d1b_dist n Q f G₁ G₂ ≤ ENNReal.ofReal r → ∀ x : ℂ ⊗[ℚ] V,
        d1b_hodgeNormSq n Q G₂ x ≤ Real.exp (C * r) * d1b_hodgeNormSq n Q G₁ x :=
  PeriodDomainGeometryGeo_hodgeNormSq_le_exp_dist n Q f

theorem d1b_borel_monodromy_eigenvalue_norm_aux
    (W : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((e1_T W z₀).baseChange ℂ) μ → ‖μ‖ = 1 := by
  obtain ⟨A, hA, hd⟩ := d1b_dist_le_horizontal_aux W.weight (W.Q (e1_cover z₀))
    (d1_hodgeNumbers W (e1_cover z₀))
  refine PeriodDomainGeometryGeo_borel W z₀ (fun z ↦ d1b_vhsPeriodMap_mem_aux W z₀ z.im_pos)
    (d1b_vhsPeriodMap_vadd_aux W z₀) ⟨A, hA, hd (d1b_vhsPeriodMap W z₀)
      (d1b_vhsPeriodMap_holomorphic_aux W z₀) (d1b_vhsPeriodMap_horizontal_aux W z₀)
      (fun z hz ↦ d1b_vhsPeriodMap_mem_aux W z₀ hz)⟩
    (d1b_hodgeNormSq_le_exp_dist_aux W.weight (W.Q (e1_cover z₀))
      (d1_hodgeNumbers W (e1_cover z₀)))

end HodgeLean.Foundations.Program
