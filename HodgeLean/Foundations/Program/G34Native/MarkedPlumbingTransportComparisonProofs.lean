module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers

import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricConnected
import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationEquiv
import HodgeLean.Foundations.Program.ComponentTransportNormalizedPathWord
import HodgeLean.Foundations.Program.CoverAnalyticThree
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cCover

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

namespace MarkedPlumbingTransportComparisonProofs

set_option maxHeartbeats 400000 in
/-- Compare based punctured covers over a chart from their generator monodromy.
Source: `b6m_based_cover_equivariant_homeomorph`. -/
theorem comparison_over_chart {G : Type} [Group G] [Finite G] {r n : ℕ}
    (C D : GaloisCurveCover G r) (E : C.puncturedBase ≃ₜ D.puncturedBase)
    (y : C.puncturedBase) (x : C.puncturedMap ⁻¹' {y}) (z : D.puncturedMap ⁻¹' {E y})
    (γ : Fin n → FundamentalGroup C.puncturedBase y)
    (hp : (List.ofFn γ).prod = 1)
    (hu : ∀ (K : Type) [Group K] (v : Fin n → K), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup C.puncturedBase y →* K, ∀ j, φ (γ j) = v j)
    (hm : ∀ j, C.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite z
        (FundamentalGroup.map ⟨E, E.continuous⟩ y (γ j))) :
    ∃ A : C.puncturedSurface ≃ₜ D.puncturedSurface,
      (∀ u, D.puncturedMap (A u) = E (C.puncturedMap u)) ∧
      ∀ g : G, ∀ u, A (g • u) = g • A u := by
  let q := D.puncturedMap_isQuotientCoveringMap.homeomorph_comp E.symm
  let z' : (E.symm ∘ D.puncturedMap) ⁻¹' {y} :=
    ⟨z, (congrArg E.symm z.property).trans (E.symm_apply_apply y)⟩
  have hmap (u : D.puncturedSurface) : D.puncturedMap u = E ((E.symm ∘ D.puncturedMap) u) :=
    (E.apply_symm_apply _).symm
  obtain ⟨hp', hu'⟩ := based_presentation_reverse γ hp hu
  have heq : C.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x =
      q.fundamentalGroupToMulOpposite z' :=
    peripheral_presentation_hom_ext (fun j ↦ γ j.rev) hp' hu' _ _ fun j ↦
      (hm j.rev).trans (caf_fundamentalGroupToMulOpposite_map
        D.puncturedMap_isQuotientCoveringMap q id ⟨E, E.continuous⟩ continuous_id
        (fun _ _ ↦ rfl) hmap z' z rfl (γ j.rev)).symm
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI : LocallyPathConnectedSpace (OnePoint ℂ) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  letI : LocallyPathConnectedSpace C.puncturedBase :=
    (Set.finite_range C.branch).isClosed.isOpen_compl.locallyPathConnectedSpace
  letI := C.puncturedSurface_pathConnected x.val
  letI := D.puncturedSurface_pathConnected z.val
  obtain ⟨A, _, hA, hAG, _⟩ :=
    b6m_based_cover_equivariant_homeomorph C.puncturedMap_isQuotientCoveringMap q x z' heq
  exact ⟨A, fun u ↦ (hmap (A u)).trans (congrArg E (hA u)), hAG⟩

end MarkedPlumbingTransportComparisonProofs

set_option maxHeartbeats 400000 in
theorem marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy_aux (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    let F := markedPlumbingTransportedFamily e he
    let D := markedPlumbingSelectedCover e he
    (∀ t, ∃ A : (F t).puncturedSurface ≃ₜ (D t).puncturedSurface,
      (∀ z, ((D t).puncturedMap (A z)).val = ((F t).puncturedMap z).val) ∧
      ∀ (g : PrintedReflectionGroup) z, A (g • z) = g • A z) ↔
      MarkedPlumbingSimultaneousConjugacy e he := by
  let F := markedPlumbingTransportedFamily e he
  let D := markedPlumbingSelectedCover e he
  let b₀ := markedPlumbingSlitReference e he
  let T := markedPlumbingPositiveChart e he
  change (∀ t, ∃ A : (F t).puncturedSurface ≃ₜ (D t).puncturedSurface,
    (∀ z, ((D t).puncturedMap (A z)).val = ((F t).puncturedMap z).val) ∧
    ∀ (g : PrintedReflectionGroup) z, A (g • z) = g • A z) ↔
    MarkedPlumbingSimultaneousConjugacy e he
  constructor
  · intro h
    have href : markedPlumbingSlitIndex e he b₀ = printedCoverBase :=
      marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property
    have hdata := markedPrintedGeometricPrymFamily_slit_presentation
    rw [← href] at hdata
    obtain ⟨y, _, γ, hp, hu, _, _, hs⟩ := hdata
    obtain ⟨_, _, hb, _⟩ := markedPlumbingTransportedFamily_marking e he
    refine ⟨y, γ, hs, hp, hu, fun t ↦ ?_⟩
    let J : (D t).puncturedBase ≃ₜ (F t).puncturedBase :=
      Homeomorph.setCongr (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) (hb t))
    let E := (T.move t).trans J
    obtain ⟨A, hA, hAG⟩ := h t
    obtain ⟨w, hw⟩ := (F t).surjective (E y).val
    let v : (F t).puncturedMap ⁻¹' {E y} :=
      ⟨⟨w, fun hmem ↦ (E y).property (hw ▸ hmem)⟩, Subtype.ext hw⟩
    have hcomm (w : (F t).puncturedSurface) :
        (D t).puncturedMap (A w) = J.symm ((F t).puncturedMap w) :=
      Subtype.ext (hA w)
    let u : (D t).puncturedMap ⁻¹' {T.move t y} :=
      ⟨A v, (hcomm v).trans ((congrArg J.symm v.property).trans (J.symm_apply_apply _))⟩
    refine ⟨hb t, u, v, 1, fun j ↦ ?_⟩
    have hnat := caf_fundamentalGroupToMulOpposite_map
      (D t).puncturedMap_isQuotientCoveringMap (F t).puncturedMap_isQuotientCoveringMap
      A ⟨J.symm, J.symm.continuous⟩ A.continuous hAG hcomm v u rfl
      (FundamentalGroup.map ⟨E, E.continuous⟩ y (γ j))
    have hcomp : (⟨J.symm, J.symm.continuous⟩ : C(_, _)).comp ⟨E, E.continuous⟩ =
        ⟨T.move t, (T.move t).continuous⟩ :=
      ContinuousMap.ext fun p ↦ J.symm_apply_apply (T.move t p)
    have hfun (f g : C((D b₀).puncturedBase, (D t).puncturedBase)) (h : f = g) :
        HEq (FundamentalGroup.map f y (γ j)) (FundamentalGroup.map g y (γ j)) := by
      subst g
      rfl
    have hloop := (rtc_map_comp ⟨E, E.continuous⟩ ⟨J.symm, J.symm.continuous⟩ y (γ j)).symm.trans
      (eq_of_heq (hfun _ _ hcomp))
    have hnat' := hnat.trans
      (congrArg ((D t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u) hloop)
    have hone (a : PrintedReflectionGroup) : a = 1 * a * (1 : PrintedReflectionGroup)⁻¹ := by
      simp only [inv_one, one_mul, mul_one]
    exact (congrArg (fun a : MulOpposite PrintedReflectionGroup ↦ a.unop) hnat').trans (hone _)
  · rintro ⟨y, γ, _, hp, hu, h⟩ t
    obtain ⟨hb, u, v, g, hg⟩ := h t
    let J : (D t).puncturedBase ≃ₜ (F t).puncturedBase :=
      Homeomorph.setCongr (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) hb)
    let E := (T.move t).trans J
    let p := (D t).puncturedMap_isQuotientCoveringMap
    let u' := p.toPermFiber (T.move t y) g u
    let S := T.move t
    let q := p.homeomorph_comp S.symm
    let x : (S.symm ∘ (D t).puncturedMap) ⁻¹' {y} :=
      ⟨u', (congrArg S.symm u'.property).trans (S.symm_apply_apply _)⟩
    let q' := (F t).puncturedMap_isQuotientCoveringMap.homeomorph_comp E.symm
    let z : (E.symm ∘ (F t).puncturedMap) ⁻¹' {y} :=
      ⟨v, (congrArg E.symm v.property).trans (E.symm_apply_apply _)⟩
    obtain ⟨hp', hu'⟩ := based_presentation_reverse γ hp hu
    have hq : q.fundamentalGroupToMulOpposite x = q'.fundamentalGroupToMulOpposite z := by
      apply peripheral_presentation_hom_ext (fun j ↦ γ j.rev) hp' hu'
      intro j
      rw [caf_fundamentalGroupToMulOpposite_map p q id
        ⟨S, S.continuous⟩ continuous_id (fun _ _ ↦ rfl)
        (fun w ↦ (S.apply_symm_apply ((D t).puncturedMap w)).symm) x u' rfl]
      rw [caf_fundamentalGroupToMulOpposite_map (F t).puncturedMap_isQuotientCoveringMap q' id
        ⟨E, E.continuous⟩ continuous_id (fun _ _ ↦ rfl)
        (fun w ↦ (E.apply_symm_apply ((F t).puncturedMap w)).symm) z v rfl]
      apply MulOpposite.unop_injective
      change (p.fundamentalGroupToMulOpposite (p.toPermFiber (T.move t y) g u) _).unop = _
      rw [p.fundamentalGroupToMulOpposite_toPermFiber]
      exact (hg j.rev).symm
    letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
    letI : LocallyPathConnectedSpace (OnePoint ℂ) :=
      ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
    letI : LocallyPathConnectedSpace (D b₀).puncturedBase :=
      (Set.finite_range (D b₀).branch).isClosed.isOpen_compl.locallyPathConnectedSpace
    letI := (D t).puncturedSurface_pathConnected u.val
    letI := (F t).puncturedSurface_pathConnected v.val
    obtain ⟨A, _, hA, hAG, _⟩ := b6m_based_cover_equivariant_homeomorph q' q z x hq.symm
    refine ⟨A, fun w ↦ ?_, hAG⟩
    have hw := congrArg E (hA w)
    change J (S (S.symm ((D t).puncturedMap (A w)))) =
      E (E.symm ((F t).puncturedMap w)) at hw
    rw [S.apply_symm_apply, E.apply_symm_apply] at hw
    exact congrArg Subtype.val hw

set_option maxHeartbeats 400000 in
/-- The transported reference marking and simultaneous conjugacy give the fibre maps
over the chart required by the marked slit comparison.
Source: `b6m_based_cover_equivariant_homeomorph` and
`marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy_aux`. -/
theorem marked_plumbing_old_fibre_maps_of_simultaneous_conjugacy
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (hconj : MarkedPlumbingSimultaneousConjugacy e he) :
    let D := markedPlumbingSelectedCover e he
    let b₀ := markedPlumbingSlitReference e he
    let T := markedPlumbingPositiveChart e he
    ∀ t, ∃ Φ : C((D b₀).puncturedSurface, (D t).puncturedSurface),
      (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (D t).puncturedMap (Φ z) = T.move t ((D b₀).puncturedMap z) := by
  let D := markedPlumbingSelectedCover e he
  let F := markedPlumbingTransportedFamily e he
  let b₀ := markedPlumbingSlitReference e he
  let T := markedPlumbingPositiveChart e he
  obtain ⟨href, _, hb, U, hU, y, x, γ, hp, hu, _, _, hmatch⟩ :=
    markedPlumbingTransportedFamily_marking e he
  obtain ⟨I, hIG, hI⟩ := reference_surface_identification href
  change ∀ t : ↥(Slit e), ∃ Φ : C((D b₀).puncturedSurface, (D t).puncturedSurface),
    (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
    ∀ z, (D t).puncturedMap (Φ z) = T.move t ((D b₀).puncturedMap z)
  intro t
  obtain ⟨v, hv⟩ := hmatch t
  obtain ⟨P, hP, hPG⟩ := MarkedPlumbingTransportComparisonProofs.comparison_over_chart (F b₀) (F t) (U.move t)
    y x v γ hp hu (fun j ↦ (hv j).symm)
  obtain ⟨A, hA, hAG⟩ :=
    (marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy_aux e he).mpr hconj t
  let E := I.trans (P.trans A)
  refine ⟨⟨E, E.continuous⟩, ?_, ?_⟩
  · intro g z
    change A (P (I (g • z))) = g • A (P (I z))
    rw [hIG, hPG, hAG]
  · intro z
    apply Subtype.ext
    change ((D t).puncturedMap (A (P (I z)))).val = _
    have hz : Homeomorph.setCongr
        (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) (hb b₀).symm)
        ((F b₀).puncturedMap (I z)) = (D b₀).puncturedMap z :=
      Subtype.ext (hI z)
    calc
      _ = ((F t).puncturedMap (P (I z))).val := hA _
      _ = (U.move t ((F b₀).puncturedMap (I z))).val :=
        congrArg (fun q : (F t).puncturedBase ↦ q.val) (hP (I z))
      _ = _ := (hU t ((F b₀).puncturedMap (I z))).trans
        (congrArg (fun q : (D b₀).puncturedBase ↦ (T.move t q).val) hz)

end HodgeLean.Foundations.Program.G34Native
