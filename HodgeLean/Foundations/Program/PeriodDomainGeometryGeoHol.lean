module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoTrans
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoOpenD

@[expose] public section

/-!
# Holomorphic maps into the period domain

D1's holomorphic families are the maps whose chart coordinates are complex differentiable. A
holomorphic frame `F(z)` of a step gives the projection along a fixed complement as
`F(z) (Λ F(z))⁻¹ Λ`, with `Λ` vanishing exactly on the complement; conversely, chart coordinates
that are differentiable at every centre are holomorphic, by the holomorphy of chart transitions,
and the exponential of the coordinates carries a basis of the central step to a holomorphic
frame.
-/

noncomputable section

open Module Set Topology
open scoped TensorProduct ComplexConjugate

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

section Basic

/-- The period domain lies in the compact dual. -/
theorem PeriodDomainGeometryGeo_mem_compactDual {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) : G ∈ d1b_CompactDual n Q f := by
  refine ⟨⟨hG.1.hodge.antitone, hG.1.hodge.exhaustive, hG.1.hodge.separated, fun p ↦ ?_⟩, hG.2⟩
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    exact hG.1.riemann_first p y hy x hx
  · rw [LinearMap.BilinForm.finrank_orthogonal (e1bor_nondegenerate_baseChange hG.1.nondegenerate)]
    have hc := Submodule.finrank_add_eq_of_isCompl (hG.1.hodge.isCompl p)
    rw [WeilAction.finrank_map_sigmaQ] at hc
    omega

/-- The conjugate of a point of the period domain is an opposite flag of the compact dual. -/
theorem PeriodDomainGeometryGeo_conj_mem {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    d1b_conj G ∈ d1b_CompactDual n Q f ∧ d1b_IsOpposite n G (d1b_conj G) := by
  have hfin (p : ℤ) : finrank ℂ (d1b_conj G p) = finrank ℂ (G p) :=
    WeilAction.finrank_map_sigmaQ (G p)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, hG.1.hodge.isCompl⟩
  · intro p q hpq
    exact d1hs_map_sigmaQ_mono (hG.1.hodge.antitone hpq)
  · obtain ⟨a, ha⟩ := hG.1.hodge.exhaustive
    exact ⟨a, by rw [d1b_conj, ha, d1_map_sigmaQ_top]⟩
  · obtain ⟨c, hc⟩ := hG.1.hodge.separated
    exact ⟨c, by rw [d1b_conj, hc, Submodule.map_bot]⟩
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
    · rw [LinearMap.BilinForm.finrank_orthogonal
        (e1bor_nondegenerate_baseChange hG.1.nondegenerate)]
      have hc := Submodule.finrank_add_eq_of_isCompl (hG.1.hodge.isCompl p)
      rw [hfin, hfin]
      change finrank ℂ (G p) + finrank ℂ ((G (n - p + 1)).map (sigmaQ V)) = _ at hc
      rw [WeilAction.finrank_map_sigmaQ] at hc
      omega
  · intro p
    rw [hfin]
    exact hG.2 p

variable {G₀ C : d1b_Flag V}

/-- The cell through `G₀` recovers a flag from its chart coordinates. -/
theorem PeriodDomainGeometryGeo_cell_chart (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {a : ℤ} {L : ℕ}
    (ha : G₀ a = ⊤) (hcL : G₀ (a + L) = ⊥) (G : PeriodDomainGeometryGeo_oppSet n Q f C) :
    d1b_cell G₀ ((PeriodDomainGeometryGeo_chart hC h₀ ho ha hcL G : d1b_nilCoord Q C) : MatV) = G := by
  obtain ⟨-, hexp, -, hmap⟩ := PeriodDomainGeometryGeo_cellMap_spec hC h₀ ho G.2.1 G.2.2 ha hcL
  funext p
  show (G₀ p).map (e1_expNil ((d1b_endCoord V).symm (d1b_endCoord V
    (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho G.2.2 a L))))) = (G : d1b_Flag V) p
  rw [LinearEquiv.symm_apply_apply, hexp, hmap]

/-- On the flags opposite to `C`, the inverse of the cell map chosen by `invFun` is the chart. -/
theorem PeriodDomainGeometryGeo_chartInv_eq (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {a : ℤ} {L : ℕ}
    (ha : G₀ a = ⊤) (hcL : G₀ (a + L) = ⊥) (G : PeriodDomainGeometryGeo_oppSet n Q f C) :
    d1b_chartInv Q G₀ C G = PeriodDomainGeometryGeo_chart hC h₀ ho ha hcL G := by
  have hinj := (PeriodDomainGeometryGeo_isEmbedding_cell hC h₀ ho).injective
  unfold d1b_chartInv
  conv_lhs => rw [← PeriodDomainGeometryGeo_cell_chart hC h₀ ho ha hcL G]
  exact Function.leftInverse_invFun hinj _

/-- The chart takes the value `0` at its centre. -/
theorem PeriodDomainGeometryGeo_chart_center (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {a : ℤ} {L : ℕ}
    (ha : G₀ a = ⊤) (hcL : G₀ (a + L) = ⊥) :
    PeriodDomainGeometryGeo_chart hC h₀ ho ha hcL ⟨G₀, h₀, ho⟩ = 0 := by
  have hinj := (PeriodDomainGeometryGeo_isEmbedding_cell hC h₀ ho).injective
  apply hinj
  show d1b_cell G₀ ((PeriodDomainGeometryGeo_chart hC h₀ ho ha hcL ⟨G₀, h₀, ho⟩ :
    d1b_nilCoord Q C) : MatV) = d1b_cell G₀ ((0 : d1b_nilCoord Q C) : MatV)
  rw [PeriodDomainGeometryGeo_cell_chart]
  funext p
  show G₀ p = (G₀ p).map (e1_expNil ((d1b_endCoord V).symm 0))
  rw [map_zero, PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id, Submodule.map_id]

/-- Along a continuous map into the compact dual, being opposite to a fixed flag is open. -/
theorem PeriodDomainGeometryGeo_isOpen_opp_preimage (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn Φ U) (hD : ∀ z ∈ U, Φ z ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (C : d1b_Flag V) :
    IsOpen {z | z ∈ U ∧ d1b_IsOpposite n (Φ z) C} := by
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc'⟩ := h₀.1.separated
  have hst : ∀ z ∈ U, ∀ p, p ∉ Finset.Ico a c → Φ z p = G₀ p := by
    intro z hz p hp
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
    rcases hp with hp | hp
    · rw [PeriodDomainGeometryGeo_eq_top_of_le h₀ (hD z hz) ha hp.le,
        PeriodDomainGeometryGeo_eq_top_of_le h₀ h₀ ha hp.le]
    · rw [PeriodDomainGeometryGeo_eq_bot_of_le h₀ (hD z hz) hc' hp,
        PeriodDomainGeometryGeo_eq_bot_of_le h₀ h₀ hc' hp]
  have hO : ∀ p, IsOpen {G : d1b_Flag V | IsCompl (G p) (C (n - p + 1))} := by
    intro p
    have h := (PeriodDomainGeometryGeo_isOpen_isCompl
      ((C (n - p + 1)).map (d1b_euclid V).toLinearMap)).preimage
      (PeriodDomainGeometryGeo_continuous_proj (V := V) p)
    convert h using 1
    ext G
    exact PeriodDomainGeometryGeo_isCompl_iff_proj _ _
  by_cases hout : ∀ p, p ∉ Finset.Ico a c → IsCompl (G₀ p) (C (n - p + 1))
  · have hset : {z | z ∈ U ∧ d1b_IsOpposite n (Φ z) C} =
        U ∩ ⋂ p ∈ Finset.Ico a c, (U ∩ Φ ⁻¹' {G | IsCompl (G p) (C (n - p + 1))}) := by
      ext z
      simp only [mem_setOf_eq, mem_iInter, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hz, hopp⟩
        exact ⟨hz, fun p _ ↦ ⟨hz, hopp p⟩⟩
      · rintro ⟨hz, h⟩
        refine ⟨hz, fun p ↦ ?_⟩
        by_cases hp : p ∈ Finset.Ico a c
        · exact (h p hp).2
        · rw [hst z hz p hp]; exact hout p hp
    rw [hset]
    exact hU.inter (isOpen_biInter_finset fun p _ ↦ hc.isOpen_inter_preimage hU (hO p))
  · convert isOpen_empty using 1
    ext z
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro hz hopp
    apply hout
    intro p hp
    rw [← hst z hz p hp]
    exact hopp p

end Basic

section Backward

/-- The polynomial map `Y ↦ exp(Y) v` in coordinates is analytic. -/
theorem PeriodDomainGeometryGeo_analyticAt_expNil_apply (v : ℂ ⊗[ℚ] V) (Y₀ : MatV) :
    AnalyticAt ℂ (fun Y : MatV ↦ d1_coord (ℂ ⊗[ℚ] V) (e1_expNil ((d1b_endCoord V).symm Y) v)) Y₀ := by
  have hX : AnalyticAt ℂ (fun Y : MatV ↦ PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm Y)) Y₀ :=
    (LinearMap.toContinuousLinearMap ((PeriodDomainGeometryGeo_theta V).toLinearMap ∘ₗ
      (d1b_endCoord V).symm.toLinearMap)).analyticAt _
  have hE := PeriodDomainGeometryGeo_analyticAt_theta_expNil hX
  have hev : AnalyticAt ℂ (fun Y : MatV ↦
      PeriodDomainGeometryGeo_theta V (e1_expNil ((d1b_endCoord V).symm Y)) (d1b_euclid V v)) Y₀ :=
    (ContinuousLinearMap.apply ℂ EV (d1b_euclid V v)).analyticAt _ |>.comp hE
  have hc := (LinearMap.toContinuousLinearMap ((d1_coord (ℂ ⊗[ℚ] V)).toLinearMap ∘ₗ
    (d1b_euclid V).symm.toLinearMap)).analyticAt _ |>.comp hev
  convert hc using 2 with Y
  simp [PeriodDomainGeometryGeo_theta_apply]

/-- **Chart coordinates differentiable at every centre give holomorphic families.** -/
theorem PeriodDomainGeometryGeo_holomorphic_of_chart (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn Φ U) (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f)
    (hdiff : ∀ z₀ ∈ U, DifferentiableAt ℂ
      (fun z ↦ (d1b_chartInv Q (Φ z₀) (d1b_conj (Φ z₀)) (Φ z)).1) z₀) (p : ℤ) :
    d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U := by
  have hDc : ∀ z ∈ U, Φ z ∈ d1b_CompactDual n Q f := fun z hz ↦
    PeriodDomainGeometryGeo_mem_compactDual (hD z hz)
  intro b₁ hb₁
  set G₀ := Φ b₁
  have h₀ := hDc b₁ hb₁
  obtain ⟨hC, ho⟩ := PeriodDomainGeometryGeo_conj_mem (hD b₁ hb₁)
  set C := d1b_conj G₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc'⟩ := h₀.1.separated
  have hcL : G₀ (a + (c - a).toNat) = ⊥ := eq_bot_iff.mpr (hc' ▸ h₀.1.antitone (by omega))
  set N := {z | z ∈ U ∧ d1b_IsOpposite n (Φ z) C}
  have hN : IsOpen N := PeriodDomainGeometryGeo_isOpen_opp_preimage Φ hU hc hDc h₀ C
  have hb₁N : b₁ ∈ N := ⟨hb₁, ho⟩
  have hΦS : ∀ z ∈ N, Φ z ∈ PeriodDomainGeometryGeo_oppSet n Q f C := fun z hz ↦
    ⟨hDc z hz.1, hz.2⟩
  set F₀ : ℂ → MatV := fun z ↦ (d1b_chartInv Q G₀ C (Φ z) : MatV)
  -- `F₀` is differentiable on `N`
  have hdiffN : DifferentiableOn ℂ F₀ N := by
    intro z₁ hz₁
    apply DifferentiableAt.differentiableWithinAt
    set G₁ := Φ z₁
    have h₁ := hDc z₁ hz₁.1
    obtain ⟨hC₁, ho₁⟩ := PeriodDomainGeometryGeo_conj_mem (hD z₁ hz₁.1)
    set C₁ := d1b_conj G₁
    obtain ⟨a₁, ha₁⟩ := h₁.1.exhaustive
    obtain ⟨c₁, hc₁⟩ := h₁.1.separated
    have hcL₁ : G₁ (a₁ + (c₁ - a₁).toNat) = ⊥ := eq_bot_iff.mpr (hc₁ ▸ h₁.1.antitone (by omega))
    set N₁ := {z | z ∈ U ∧ d1b_IsOpposite n (Φ z) C₁}
    have hN₁ : IsOpen N₁ := PeriodDomainGeometryGeo_isOpen_opp_preimage Φ hU hc hDc h₁ C₁
    have hz₁N₁ : z₁ ∈ N₁ := ⟨hz₁.1, ho₁⟩
    set F₁ : ℂ → MatV := fun z ↦ (d1b_chartInv Q G₁ C₁ (Φ z) : MatV)
    have hF₁ : DifferentiableAt ℂ F₁ z₁ := hdiff z₁ hz₁.1
    obtain ⟨pr, hpr⟩ := PeriodDomainGeometryGeo_exists_proj (d1b_nilCoord Q C₁)
    set T : d1b_nilCoord Q C₁ → d1b_nilCoord Q C := fun Y ↦ d1b_chartInv Q G₀ C (d1b_cell G₁ (Y : _))
    have hcenter : pr (F₁ z₁) = 0 := by
      have e1 : pr (F₁ z₁) = d1b_chartInv Q G₁ C₁ (Φ z₁) := hpr _
      rw [e1]
      have := PeriodDomainGeometryGeo_chartInv_eq hC₁ h₁ ho₁ ha₁ hcL₁ ⟨G₁, h₁, ho₁⟩
      exact this.trans (PeriodDomainGeometryGeo_chart_center hC₁ h₁ ho₁ ha₁ hcL₁)
    have hT : AnalyticAt ℂ T (pr (F₁ z₁)) := by
      refine PeriodDomainGeometryGeo_analyticOnNhd_transition h₁ hC₁ h₀ hC ho (pr (F₁ z₁)) ?_
      rw [hcenter]
      show d1b_IsOpposite n (d1b_cell G₁ ((0 : d1b_nilCoord Q C₁) : MatV)) C
      have : d1b_cell G₁ ((0 : d1b_nilCoord Q C₁) : MatV) = G₁ := by
        funext q
        show (G₁ q).map (e1_expNil ((d1b_endCoord V).symm 0)) = G₁ q
        rw [map_zero, PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id, Submodule.map_id]
      rw [this]
      exact hz₁.2
    have heq : (fun z ↦ ((T (pr (F₁ z)) : d1b_nilCoord Q C) : MatV)) =ᶠ[𝓝 z₁] F₀ := by
      filter_upwards [(hN.inter hN₁).mem_nhds ⟨hz₁, hz₁N₁⟩] with z hz
      have e1 : pr (F₁ z) = d1b_chartInv Q G₁ C₁ (Φ z) := hpr _
      simp only [T, e1, F₀]
      congr 2
      have h2 := PeriodDomainGeometryGeo_chartInv_eq hC₁ h₁ ho₁ ha₁ hcL₁ ⟨Φ z, hDc z hz.2.1, hz.2.2⟩
      have h3 := PeriodDomainGeometryGeo_cell_chart hC₁ h₁ ho₁ ha₁ hcL₁ ⟨Φ z, hDc z hz.2.1, hz.2.2⟩
      simp only at h2 h3
      rw [h2, h3]
    have hd1 : DifferentiableAt ℂ (fun z ↦ pr (F₁ z)) z₁ := pr.differentiableAt.comp z₁ hF₁
    have hd2 : DifferentiableAt ℂ (T ∘ fun z ↦ pr (F₁ z)) z₁ :=
      DifferentiableAt.comp (g := T) z₁ hT.differentiableAt hd1
    have hd3 := (Submodule.subtypeL (d1b_nilCoord Q C)).differentiableAt.comp z₁ hd2
    exact hd3.congr_of_eventuallyEq heq.symm
  have han : AnalyticOnNhd ℂ F₀ N := hdiffN.analyticOnNhd hN
  -- the frame
  have hcellF : ∀ z ∈ N, d1b_cell G₀ (F₀ z) = Φ z := by
    intro z hz
    have h2 := PeriodDomainGeometryGeo_chartInv_eq hC h₀ ho ha hcL ⟨Φ z, hΦS z hz⟩
    have h3 := PeriodDomainGeometryGeo_cell_chart hC h₀ ho ha hcL ⟨Φ z, hΦS z hz⟩
    show d1b_cell G₀ ((d1b_chartInv Q G₀ C (Φ z) : d1b_nilCoord Q C) : MatV) = Φ z
    rw [show d1b_chartInv Q G₀ C (Φ z) = _ from h2]
    exact h3
  have hnilF : ∀ z, IsNilpotent ((d1b_endCoord V).symm (F₀ z)) := by
    intro z
    obtain ⟨X, hX, hXY⟩ := (d1b_chartInv Q G₀ C (Φ z)).property
    have : (d1b_endCoord V).symm (F₀ z) = X := by simp only [F₀, ← hXY]; simp
    rw [this]
    exact PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX.2
  set b := Module.finBasis ℂ (G₀ p)
  refine ⟨N, hN, hb₁N, fun z hz ↦ hz.1, finrank ℂ (G₀ p),
    fun i z ↦ e1_expNil ((d1b_endCoord V).symm (F₀ z)) (b i), fun i ↦ ?_, fun z hz ↦ ⟨?_, ?_⟩⟩
  · show ContMDiffOn _ _ _ _ N
    rw [contMDiffOn_iff_contDiffOn]
    refine AnalyticOnNhd.contDiffOn_of_completeSpace fun z hz ↦ ?_
    exact (PeriodDomainGeometryGeo_analyticAt_expNil_apply (b i : ℂ ⊗[ℚ] V) (F₀ z)).comp (han z hz)
  · have hunit := LimitMixedHodgeTop2.expNil_isUnit (hnilF z)
    have hinj : Function.Injective (e1_expNil ((d1b_endCoord V).symm (F₀ z))) :=
      ((Module.End.isUnit_iff _).mp hunit).1
    exact (b.linearIndependent.map' _ (Submodule.ker_subtype _)).map' _ (LinearMap.ker_eq_bot.mpr hinj)
  · show _ = Φ z p
    rw [← hcellF z hz]
    show Submodule.span ℂ (range fun i ↦ e1_expNil ((d1b_endCoord V).symm (F₀ z)) (b i)) =
      (G₀ p).map (e1_expNil ((d1b_endCoord V).symm (F₀ z)))
    calc Submodule.span ℂ (range fun i ↦ e1_expNil ((d1b_endCoord V).symm (F₀ z)) (b i))
        = (Submodule.span ℂ (range fun i ↦ (b i : ℂ ⊗[ℚ] V))).map
            (e1_expNil ((d1b_endCoord V).symm (F₀ z))) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = ((Submodule.span ℂ (range b)).map (G₀ p).subtype).map
            (e1_expNil ((d1b_endCoord V).symm (F₀ z))) := by
          congr 1
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = _ := by rw [b.span_eq, Submodule.map_top, Submodule.range_subtype]

end Backward

section Forward

/-- The projection along a subspace from a frame `F` of the image and a map `Λ` with kernel the
subspace. -/
theorem PeriodDomainGeometryGeo_projection_eq_frame {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup X] [NormedSpace ℂ X] {U K : Submodule ℂ E}
    (h : IsCompl U K) (F : X →L[ℂ] E) (Λ : E →L[ℂ] X)
    (hF : LinearMap.range (F : X →ₗ[ℂ] E) = U) (hΛ : LinearMap.ker (Λ : E →ₗ[ℂ] X) = K)
    (hu : IsUnit (Λ.comp F)) (x : E) :
    U.projection K h x = F (Ring.inverse (Λ.comp F) (Λ x)) := by
  obtain ⟨u, hu⟩ := hu
  set y := F (Ring.inverse (Λ.comp F) (Λ x))
  have hy : y ∈ U := hF ▸ LinearMap.mem_range_self _ _
  have hxy : x - y ∈ K := by
    rw [← hΛ, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have : Λ y = (Λ.comp F) (Ring.inverse (Λ.comp F) (Λ x)) := rfl
    rw [this, ← hu, Ring.inverse_unit, ← ContinuousLinearMap.mul_apply, Units.mul_inv,
      ContinuousLinearMap.one_apply, sub_self]
  have hdec : x = y + (x - y) := by abel
  conv_lhs => rw [hdec]
  rw [map_add, Submodule.projection_apply_of_mem_left h hy,
    Submodule.projection_apply_of_mem_right h hxy, add_zero]

/-- The operator `c ↦ Σ c_i v_i` attached to a family of vectors.
Source: Bourbaki, *Algèbre*, ch. II, §1.11 (linear maps out of a free module). -/
def PeriodDomainGeometryGeo_frameOp {m : ℕ} : (Fin m → EV) →L[ℂ] (EuclideanSpace ℂ (Fin m) →L[ℂ] EV) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).smulRight (v i)
      map_add' := fun v w ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext c
        simp [smul_add]
      map_smul' := fun a v ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext c
        simp [smul_comm (c i) a] }

example (v : Fin 2 → EV) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EV := PeriodDomainGeometryGeo_frameOp v

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryGeo_frameOp_apply {m : ℕ} (v : Fin m → EV) (c : EuclideanSpace ℂ (Fin m)) :
    PeriodDomainGeometryGeo_frameOp v c = ∑ i, c i • v i := by
  simp [PeriodDomainGeometryGeo_frameOp]

set_option maxHeartbeats 400000 in
/-- **Projections onto the steps of a holomorphic family are holomorphic.** Near `z₀`, the
projection onto `Φ(z)^r` along a fixed complement is given by a function of `z` differentiable
at `z₀`. -/
theorem PeriodDomainGeometryGeo_oblique_frame (Φ : ℂ → d1b_Flag V) {U : Set ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) {r : ℤ} {K : Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hfam : d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z r) U) (hK : IsCompl (Φ z₀ r) K) :
    ∃ E : ℂ → (EV →L[ℂ] EV), (∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ E z) ∧ (∀ᶠ z in 𝓝 z₀,
      ∀ h : IsCompl (Φ z r) K, PeriodDomainGeometryGeo_theta V ((Φ z r).projection K h) = E z) ∧
      ∀ᶠ z in 𝓝 z₀, E z * E z = E z ∧
        LinearMap.range (E z : EV →ₗ[ℂ] EV) = (Φ z r).map (d1b_euclid V).toLinearMap := by
  obtain ⟨W, hW, hz₀W, -, m, s, hs, hspan⟩ := hfam z₀ hz₀
  set vec : ℂ → Fin m → EV := fun z i ↦ d1b_euclid V (s i z)
  have he : ∀ x, d1b_euclid V x = (WithLp.linearEquiv 2 ℂ _).symm (d1_coord (ℂ ⊗[ℚ] V) x) :=
    fun _ ↦ rfl
  have hvecW : ∀ z ∈ W, DifferentiableAt ℂ vec z := by
    intro z hz
    refine differentiableAt_pi.mpr fun i ↦ ?_
    have h1 : DifferentiableAt ℂ (d1_coord (ℂ ⊗[ℚ] V) ∘ s i) z := by
      have := ((hs i).contMDiffAt (hW.mem_nhds hz))
      rw [contMDiffAt_iff_contDiffAt] at this
      exact this.differentiableAt (by simp)
    have h2 := (LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ)).symm.toLinearMap)).differentiableAt.comp
      z h1
    simpa [Function.comp_def, vec, he] using h2
  set Fop : ℂ → (EuclideanSpace ℂ (Fin m) →L[ℂ] EV) := fun z ↦ PeriodDomainGeometryGeo_frameOp (vec z)
  have hFopW : ∀ z ∈ W, DifferentiableAt ℂ Fop z := fun z hz ↦
    PeriodDomainGeometryGeo_frameOp.differentiableAt.comp z (hvecW z hz)
  have hFop : DifferentiableAt ℂ Fop z₀ := hFopW z₀ hz₀W
  have hFapp : ∀ z c, Fop z c = d1b_euclid V (∑ i, c i • s i z) := fun z c ↦ by
    simp [Fop, PeriodDomainGeometryGeo_frameOp_apply, vec, map_sum, map_smul]
  have hrange : ∀ z ∈ W, LinearMap.range (Fop z : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) =
      (Φ z r).map (d1b_euclid V).toLinearMap := by
    intro z hz
    have hsp := (hspan z hz).2
    simp only at hsp
    rw [← hsp]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨∑ i, c i • s i z, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), (hFapp z c).symm⟩
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      change Fop z (EuclideanSpace.single i 1) = _
      rw [hFapp]
      have hsum : ∑ j, (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin m)) j • s j z =
          s i z := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp
      rw [hsum]
      rfl
  have hinj : Function.Injective (Fop z₀) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hFapp, map_eq_zero_iff _ (d1b_euclid V).injective] at hc
    have := Fintype.linearIndependent_iff.mp (hspan z₀ hz₀W).1 (fun i ↦ c i) hc
    ext i
    simpa using this i
  set U₀ := (Φ z₀ r).map (d1b_euclid V).toLinearMap
  set K' := K.map (d1b_euclid V).toLinearMap
  have hK' : IsCompl U₀ K' := Submodule.isCompl_map (d1b_euclid V) hK
  set J := LinearEquiv.ofInjective (Fop z₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) hinj
  have hmem : ∀ v, U₀.projection K' hK' v ∈ LinearMap.range (Fop z₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) :=
    fun v ↦ by rw [hrange z₀ hz₀W]; exact Submodule.projection_apply_mem _ _
  set Λlin : EV →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun v ↦ J.symm ⟨U₀.projection K' hK' v, hmem v⟩
      map_add' := fun v w ↦ by rw [← map_add]; congr 1; ext; simp
      map_smul' := fun a v ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1; ext; simp }
  set Λ : EV →L[ℂ] EuclideanSpace ℂ (Fin m) := LinearMap.toContinuousLinearMap Λlin
  have hΛF : Λ.comp (Fop z₀) = 1 := by
    ext1 c
    show J.symm ⟨U₀.projection K' hK' (Fop z₀ c), hmem _⟩ = c
    have hc : Fop z₀ c ∈ U₀ := by
      show Fop z₀ c ∈ (Φ z₀ r).map (d1b_euclid V).toLinearMap
      rw [← hrange z₀ hz₀W]; exact LinearMap.mem_range_self _ c
    have : (⟨U₀.projection K' hK' (Fop z₀ c), hmem _⟩ :
        LinearMap.range (Fop z₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV)) = J c := by
      ext; simp [J, Submodule.projection_apply_of_mem_left hK' hc]
    rw [this, LinearEquiv.symm_apply_apply]
  have hker : LinearMap.ker (Λ : EV →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) = K' := by
    ext v
    rw [LinearMap.mem_ker]
    show J.symm ⟨U₀.projection K' hK' v, hmem v⟩ = 0 ↔ v ∈ K'
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mk_eq_zero, Submodule.projection_apply_eq_zero_iff]
  set E : ℂ → (EV →L[ℂ] EV) := fun z ↦ (Fop z).comp ((Ring.inverse (Λ.comp (Fop z))).comp Λ)
  have hMW : ∀ z ∈ W, DifferentiableAt ℂ (fun z ↦ Λ.comp (Fop z)) z := fun z hz ↦
    (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin m)) EV (EuclideanSpace ℂ (Fin m)) Λ).differentiableAt.comp
      z (hFopW z hz)
  have hM : DifferentiableAt ℂ (fun z ↦ Λ.comp (Fop z)) z₀ := hMW z₀ hz₀W
  have hunits : ∀ᶠ z in 𝓝 z₀, IsUnit (Λ.comp (Fop z)) :=
    hM.continuousAt.eventually_mem (PeriodDomainGeometryGeo_isOpen_isUnit.mem_nhds
      (by rw [hΛF]; exact isUnit_one))
  refine ⟨E, ?_, ?_, ?_⟩
  · filter_upwards [hW.mem_nhds hz₀W, hunits] with z hz hu
    obtain ⟨u, hu⟩ := hu
    have hI : DifferentiableAt ℂ (fun z ↦ Ring.inverse (Λ.comp (Fop z))) z := by
      have h1 : AnalyticAt ℂ Ring.inverse (Λ.comp (Fop z)) := by
        rw [← hu]
        exact PeriodDomainGeometryGeo_analyticAt_inverse u
      change DifferentiableAt ℂ (Ring.inverse ∘ (fun w ↦ Λ.comp (Fop w))) z
      exact h1.differentiableAt.comp z (hMW z hz)
    exact (hFopW z hz).clm_comp (hI.clm_comp (differentiableAt_const _))
  · filter_upwards [hW.mem_nhds hz₀W, hunits] with z hz hu h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [PeriodDomainGeometryGeo_theta_projection_apply,
      PeriodDomainGeometryGeo_projection_eq_frame _ (Fop z) Λ (hrange z hz) hker hu]
    rfl
  · filter_upwards [hW.mem_nhds hz₀W, hunits] with z hz hu
    obtain ⟨u, hu⟩ := hu
    have hinv : (Λ.comp (Fop z)).comp (Ring.inverse (Λ.comp (Fop z))) = 1 := by
      rw [← hu, Ring.inverse_unit]; exact u.mul_inv
    have hinv' : (Ring.inverse (Λ.comp (Fop z))).comp (Λ.comp (Fop z)) = 1 := by
      rw [← hu, Ring.inverse_unit]; exact u.inv_mul
    have hEF : (E z).comp (Fop z) = Fop z := by
      ext1 c
      have : Ring.inverse (Λ.comp (Fop z)) (Λ (Fop z c)) = c := by
        have := congrArg (fun T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) ↦ T c) hinv'
        simpa using this
      simp only [E, ContinuousLinearMap.comp_apply, this]
    refine ⟨?_, ?_⟩
    · show (E z).comp (E z) = E z
      conv_lhs => rw [show E z = (Fop z).comp ((Ring.inverse (Λ.comp (Fop z))).comp Λ) from rfl]
      rw [← ContinuousLinearMap.comp_assoc, hEF]
    · apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [← hrange z hz]
        exact ⟨_, rfl⟩
      · rw [← hrange z hz]
        rintro _ ⟨c, rfl⟩
        exact ⟨Fop z c, by
          change (E z).comp (Fop z) c = Fop z c
          rw [hEF]⟩

/-- **Holomorphic families have chart coordinates differentiable near each centre.** -/
theorem PeriodDomainGeometryGeo_chart_eventually_of_holomorphic (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn Φ U) (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ᶠ z₁ in 𝓝 z₀, DifferentiableAt ℂ
      (fun z ↦ (d1b_chartInv Q (Φ z₀) (d1b_conj (Φ z₀)) (Φ z)).1) z₁ := by
  have hDc : ∀ z ∈ U, Φ z ∈ d1b_CompactDual n Q f := fun z hz ↦
    PeriodDomainGeometryGeo_mem_compactDual (hD z hz)
  set G₀ := Φ z₀
  have h₀ := hDc z₀ hz₀
  obtain ⟨hC, ho⟩ := PeriodDomainGeometryGeo_conj_mem (hD z₀ hz₀)
  set C := d1b_conj G₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc'⟩ := h₀.1.separated
  set L := (c - a).toNat
  have hcL : G₀ (a + L) = ⊥ := eq_bot_iff.mpr (hc' ▸ h₀.1.antitone (by omega))
  set N := {z | z ∈ U ∧ d1b_IsOpposite n (Φ z) C}
  have hN : IsOpen N := PeriodDomainGeometryGeo_isOpen_opp_preimage Φ hU hc hDc h₀ C
  have hz₀N : z₀ ∈ N := ⟨hz₀, ho⟩
  have hE : ∀ k : ℕ, ∃ E : ℂ → (EV →L[ℂ] EV), (∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ E z) ∧
      (∀ᶠ z in 𝓝 z₀,
      ∀ h : IsCompl (Φ z (a + k)) (C (n - (a + k) + 1)),
        PeriodDomainGeometryGeo_theta V ((Φ z (a + k)).projection (C (n - (a + k) + 1)) h) = E z) ∧
      ∀ᶠ z in 𝓝 z₀, E z * E z = E z ∧
        LinearMap.range (E z : EV →ₗ[ℂ] EV) = (Φ z (a + k)).map (d1b_euclid V).toLinearMap :=
    fun k ↦ PeriodDomainGeometryGeo_oblique_frame Φ hz₀ (hΦ (a + k)) (ho (a + k))
  choose E hEd' hEev _ using hE
  set M : ℂ → MatV := fun z ↦ d1b_endCoord V ((PeriodDomainGeometryGeo_theta V).symm
    (PeriodDomainGeometryGeo_logPoly (∑ k ∈ Finset.range L,
      E k z * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)))))
  have hMd : ∀ z₁, (∀ k ∈ Finset.range L, DifferentiableAt ℂ (E k) z₁) →
      DifferentiableAt ℂ M z₁ := by
    intro z₀ hEd
    have hsum : DifferentiableAt ℂ (fun z ↦ ∑ k ∈ Finset.range L,
        E k z * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k))) z₀ :=
      DifferentiableAt.fun_sum fun k hk ↦ (hEd k hk).mul (differentiableAt_const _)
    have hlog : DifferentiableAt ℂ (fun z ↦ PeriodDomainGeometryGeo_logPoly (∑ k ∈ Finset.range L,
        E k z * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)))) z₀ := by
      unfold PeriodDomainGeometryGeo_logPoly
      exact DifferentiableAt.fun_sum fun j _ ↦
        DifferentiableAt.const_smul (c := ((-1 : ℂ) ^ j / (j + 1)))
          ((hsum.sub (differentiableAt_const (1 : EV →L[ℂ] EV))).pow (j + 1))
    exact (LinearMap.toContinuousLinearMap ((d1b_endCoord V).toLinearMap ∘ₗ
      (PeriodDomainGeometryGeo_theta V).symm.toLinearMap)).differentiableAt.comp z₀ hlog
  have heq : ∀ᶠ z in 𝓝 z₀, (fun z ↦ (d1b_chartInv Q (Φ z₀) (d1b_conj (Φ z₀)) (Φ z)).1) z = M z := by
    filter_upwards [hN.mem_nhds hz₀N, (Filter.eventually_all_finset (Finset.range L)).mpr
      fun k _ ↦ hEev k] with z hz hzE
    have hS : Φ z ∈ PeriodDomainGeometryGeo_oppSet n Q f C := ⟨hDc z hz.1, hz.2⟩
    have h2 := PeriodDomainGeometryGeo_chartInv_eq hC h₀ ho ha hcL ⟨Φ z, hS⟩
    show ((d1b_chartInv Q G₀ C (Φ z) : d1b_nilCoord Q C) : MatV) = M z
    rw [show d1b_chartInv Q G₀ C (Φ z) = _ from h2]
    show d1b_endCoord V (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho hz.2 a L)) = M z
    apply congrArg (d1b_endCoord V)
    apply (PeriodDomainGeometryGeo_theta V).injective
    rw [AlgEquiv.apply_symm_apply, PeriodDomainGeometryGeo_theta_logUnipotent,
      PeriodDomainGeometryGeo_theta_cellMap]
    have hE' : ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_theta V
        (PeriodDomainGeometryGeo_oppProj hz.2 (a + k)) *
          PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)) =
        ∑ k ∈ Finset.range L, E k z *
          PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [PeriodDomainGeometryGeo_oppProj, hzE k hk]
    rw [hE']
    rfl
  filter_upwards [heq.eventually_nhds, (Filter.eventually_all_finset (Finset.range L)).mpr
    fun k _ ↦ hEd' k] with z₁ hz₁ hEz₁
  exact (hMd z₁ hEz₁).congr_of_eventuallyEq hz₁

theorem PeriodDomainGeometryGeo_chart_of_holomorphic (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn Φ U) (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) :
    ∀ z₀ ∈ U, DifferentiableAt ℂ
      (fun z ↦ (d1b_chartInv Q (Φ z₀) (d1b_conj (Φ z₀)) (Φ z)).1) z₀ := fun z₀ hz₀ ↦
  (PeriodDomainGeometryGeo_chart_eventually_of_holomorphic Φ hU hc hD hΦ hz₀).self_of_nhds

/-- **Holomorphy through charts.** -/
theorem PeriodDomainGeometryGeo_holomorphic_iff_chart (Φ : ℂ → d1b_Flag V) {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn Φ U) (hD : ∀ z ∈ U, Φ z ∈ d1_PeriodDomain n Q f) :
    (∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) ↔
      ∀ z₀ ∈ U, DifferentiableAt ℂ
        (fun z ↦ (d1b_chartInv Q (Φ z₀) (d1b_conj (Φ z₀)) (Φ z)).1) z₀ :=
  ⟨PeriodDomainGeometryGeo_chart_of_holomorphic Φ hU hc hD,
    fun h p ↦ PeriodDomainGeometryGeo_holomorphic_of_chart Φ hU hc hD h p⟩

end Forward

end HodgeLean.Foundations.Program
