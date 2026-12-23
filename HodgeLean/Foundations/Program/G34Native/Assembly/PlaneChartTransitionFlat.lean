module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneChartTransitionActual
public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopScalar

/-! # The local plane transition from a locally fixed rational reading (exploratory)

The transported Hodge plane of the slit VHS at `u / r` (`boundary_lifted … 1`) is read in the model
through `Ψ_ρ = ρ_ℂ ∘ homologyEquiv` for the rational identification
`ρ(u) = τ_u ∘ compare_b⁻¹ ∘ mark_t` (`top_transported_eq_model_isometric`). Top's `mark` is a
pointwise choice, so `ρ(u)` need not be locally constant. This file takes the flat case as its input
and derives the fixed-`g` chart transition from it:

* `FlatReading slitPin seed period germ hscale u`: near `u`, one rational `ρ₀` reads the transported
  plane, `boundary_lifted … 1 = Ψ_ρ₀ (weil_period_F (period t))`, and `Ψ_ρ₀⁻¹ ∘ L ∘ chart⁻¹` lands
  in one eigenspace of the model (`EigenHalf`: eigen coordinates `(·, 0)` or `(0, ·)`).
* `graph_le_of_flatReading`: under the §2.2 plane equation, the paper graph of `limitPeriod t`,
  read through the fixed map `eigenCoords ∘ Ψ_ρ₀⁻¹ ∘ L ∘ chart⁻¹`, lies in the model plane of
  `Z = period t` (`q = Z p`, `r = Zᵀ s`; from `top_frame_comp_eq`, `top_untwist_injective`,
  `eigenCoords_mem`).
* `localPlaneTransition_of_flatReading`: hence one fixed chart transition near `u` (dimension
  count): `graphOf (limitPeriod t) = (graphOf (period t)).map (Φ⁻¹ ∘ swap)` in the `−1` case and
  `(graphOf (period t)ᵀ).map Φ₊⁻¹` in the `+1` case.
* `lifted_eq_of_flatRetainedMark`, `amended_completion_of_S2_of_flatRetainedMark`: a flat retained
  marking (`FlatRetainedMark`: `mark = compare ∘ τ⁻¹ ∘ m₀`) reads the plane through `m₀`, so Top's
  binders, S2, `FlatRetainedMark` and `EigenHalf m₀` give `AmendedTopBinders`.
* `amended_completion_of_S2_of_flatReading`: Top's model-side binders, S2 and the flat reading give
  `AmendedTopBinders`. S1 and S3 are not hypotheses.

Open: `EigenHalf m₀` from `hJ` and the flat quadratic action (F2), and
`FlatRetainedMark` for the supplied marking `jointRetainedMarkScaled` (F4).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat

open MarkedReferencePrymEndpoint (boundaryAnchor index marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "E" => (marked_diagonal_operator D).eigenspace root
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j
local notation "Block" => (Fin 4 → ℂ)

local notation "Braid" =>
  FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)

open G34TwoChart G34TwoChartTop
open G34PlaneChartTransition (graphOf)
open G34PlaneChartTransitionActual (LocalPlaneTransition)
open G34PlaneCompletionActual (VhsPlaneEq)



variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)

/-- The model reading `Ψ_ρ = ρ_ℂ ∘ homologyEquiv` of a rational identification `ρ` of the seed's
first cohomology with the reference fibre. -/
def psi (seed : wtr_Domain 4)
    (ρ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) :
    (ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] (D).variation.L.fiber ref) :=
  (weil_period_homologyEquiv 3 1 (by norm_num) seed).trans (LinearEquiv.baseChange ℚ ℂ _ _ ρ)

/-- The paper chart `L ∘ chart⁻¹`, read back through `Ψ_ρ₀`, lands in one eigenspace of the model:
its `+1` eigen coordinates vanish (the `−1` case) or its `−1` eigen coordinates vanish (the `+1`
case). Which case occurs at Top's constants is fixed by `hJ` and the root `2ω + 1`; both are allowed
here. -/
def EigenHalf (appendixPin : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (ρ₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) : Prop :=
  (∀ v : Block × Block, (eigenCoords ((psi slitPin seed ρ₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)))).2 = 0) ∨
  (∀ v : Block × Block, (eigenCoords ((psi slitPin seed ρ₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)))).1 = 0)

/-- **A locally fixed rational reading near `u`.** One rational `ρ₀` reads the transported Hodge
plane at every `t ∈ V ∩ germ` near `u` (`boundary_lifted … 1 = Ψ_ρ₀ (weil_period_F (period t))`),
and the paper chart `L ∘ chart⁻¹`, read back through `Ψ_ρ₀`, lands in one eigenspace of the
model (`EigenHalf`). For the pointwise `ρ(t)` of
`top_transported_eq_model_isometric` this says that `ρ(t)` is constant near `u`. -/
def FlatReading (appendixPin : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (period : Base → Period) (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (u : Base) : Prop :=
  ∃ ρ₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref,
    EigenHalf slitPin curvePin appendixPin seed ρ₀ ∧
    ∀ᶠ t in 𝓝 u, ∀ ht : t ∈ V ∩ (germ : Set Base),
      boundary_lifted (D).variation (fun _ ↦ (D).reference)
          (boundary_principalLift ⟨_, hscale t ht⟩) 1 =
        (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map (psi slitPin seed ρ₀).toLinearMap

/-- The fixed comparison map `Φ = (eigenCoords ∘ Ψ_ρ₀⁻¹ ∘ L ∘ chart⁻¹).1` (the `−1` eigen
coordinates). -/
def phiMap (appendixPin : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (ρ₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) :
    (Block × Block) →ₗ[ℂ] (Block × Block) :=
  LinearMap.fst ℂ _ _ ∘ₗ eigenCoords ∘ₗ (psi slitPin seed ρ₀).symm.toLinearMap ∘ₗ
    appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap

set_option maxHeartbeats 400000 in
/-- Under the eigenspace condition, `Φ` is injective. -/
theorem phiMap_injective (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (seed : wtr_Domain 4)
    (ρ₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (hhalf : ∀ v : Block × Block, (eigenCoords ((psi slitPin seed ρ₀).symm
        (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)))).2 = 0) :
    Function.Injective (phiMap slitPin curvePin appendixPin seed ρ₀) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : eigenCoords ((psi slitPin seed ρ₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v))) = 0 :=
    Prod.ext hv (hhalf v)
  have h1 := (LinearEquiv.map_eq_zero_iff (psi slitPin seed ρ₀).symm).1 (eigenCoords_eq_zero h0)
  have hinj : Function.Injective appendixPin.leftEmbed := by
    intro x y hxy
    exact appendixPin.leftMark.injective (Subtype.ext hxy)
  have h2 : (marked_root_limit_chart true).symm v = 0 := hinj (h1.trans (map_zero _).symm)
  exact (LinearEquiv.map_eq_zero_iff _).1 h2

/-- The fixed comparison map in the `+1` case: the `+1` eigen coordinates. -/
def phiMapPlus (appendixPin : G34PhiAppendixCellPin slitPin curvePin) (seed : wtr_Domain 4)
    (ρ₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) :
    (Block × Block) →ₗ[ℂ] (Block × Block) :=
  LinearMap.snd ℂ _ _ ∘ₗ eigenCoords ∘ₗ (psi slitPin seed ρ₀).symm.toLinearMap ∘ₗ
    appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap

set_option maxHeartbeats 400000 in
/-- In the `+1` case, `phiMapPlus` is injective. -/
theorem phiMapPlus_injective (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (seed : wtr_Domain 4)
    (ρ₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (hhalf : ∀ v : Block × Block, (eigenCoords ((psi slitPin seed ρ₀).symm
        (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)))).1 = 0) :
    Function.Injective (phiMapPlus slitPin curvePin appendixPin seed ρ₀) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : eigenCoords ((psi slitPin seed ρ₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v))) = 0 :=
    Prod.ext (hhalf v) hv
  have h1 := (LinearEquiv.map_eq_zero_iff (psi slitPin seed ρ₀).symm).1 (eigenCoords_eq_zero h0)
  have hinj : Function.Injective appendixPin.leftEmbed := by
    intro x y hxy
    exact appendixPin.leftMark.injective (Subtype.ext hxy)
  have h2 : (marked_root_limit_chart true).symm v = 0 := hinj (h1.trans (map_zero _).symm)
  exact (LinearEquiv.map_eq_zero_iff _).1 h2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The paper graph lands in the model graph through the fixed map.** At a point `t ∈ V ∩ germ`
where the §2.2 plane equation holds for `limitPeriod` and the transported plane is read through
`ρ₀`, every `(Y y, y)` (`Y = limitPeriod t`), read in the model through `Ψ_ρ₀⁻¹ ∘ L ∘ chart⁻¹`,
has eigen coordinates `((p, q), (r, s))` with `q = Z p` and `r = Zᵀ s`, `Z = period t`.
Source: `top_frame_comp_eq`, `top_untwist_injective`, `eigenCoords_mem`. -/
theorem graph_le_of_flatReading (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4)
    (period : Base → Period) (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (limitPeriod : Base → Period)
    (hL : VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod)
    (ρ₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (t : Base) (ht : t ∈ V ∩ (germ : Set Base))
    (hlift : boundary_lifted (D).variation (fun _ ↦ (D).reference)
          (boundary_principalLift ⟨_, hscale t ht⟩) 1 =
        (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map (psi slitPin seed ρ₀).toLinearMap)
    (v : Block × Block) (hv : v ∈ graphOf (wtr_toMat 4 (limitPeriod t))) :
    modelPlaneRel (wtr_toMat 4 (period t)) (eigenCoords ((psi slitPin seed ρ₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)))) := by
  classical
  have hb : (fun j ↦ t j / ((D).radius : ℂ)) ∈ boundary_punctured 17 := hscale t ht
  have hbre : ∀ j, 0 < ((⟨_, hb⟩ : boundary_punctured 17).val j).re :=
    fun j ↦ slit_scaled_re_pos slitPin ht.1 j
  have hvhs := hL t ht hbre
  have hmem : appendixPin.leftEmbed ((marked_root_limit_chart true).symm
      (MarkedFullSlitMarking.printedUntwist 1 c t v)) ∈
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hb⟩) 1 ⊓ E := by
    rw [← hvhs]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv)
  have hfix := top_frame_comp_eq slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension t hb v
  have hinjX := top_untwist_injective slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension (fun j ↦ ((boundary_principalLift ⟨_, hb⟩ j : ℍ) : ℂ))
  obtain ⟨w', hw', hwX⟩ := Submodule.mem_map.1 hmem.1
  have hww : w' = appendixPin.leftEmbed ((marked_root_limit_chart true).symm v) :=
    hinjX (hwX.trans hfix)
  rw [hww, hlift] at hw'
  obtain ⟨a, ha, haw⟩ := Submodule.mem_map.1 hw'
  have hsymm : (psi slitPin seed ρ₀).symm
      (appendixPin.leftEmbed ((marked_root_limit_chart true).symm v)) = a := by
    rw [← haw]
    exact (psi slitPin seed ρ₀).symm_apply_apply a
  have hrel := eigenCoords_mem (wtr_toMat 4 (period t)) ha
  rw [← hsymm] at hrel
  exact hrel

/-- A graph has dimension `n`. -/
theorem finrank_graphOf (Z : Matrix (Fin 4) (Fin 4) ℂ) :
    Module.finrank ℂ (graphOf Z) = 4 := by
  have hinj : Function.Injective ((Matrix.toLin' Z).prod (LinearMap.id : Block →ₗ[ℂ] Block)) := by
    intro x y hxy
    exact congrArg Prod.snd hxy
  rw [graphOf, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The transpose as a continuous linear automorphism of the matrix space (the model-side chart
change of the `+1` case). -/
def transposeCLE : Matrix (Fin 4) (Fin 4) ℂ ≃L[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toContinuousLinearEquiv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The local plane transition from a flat reading.** If the §2.2 plane equation holds for
`limitPeriod` and the reading is flat near every point of `V ∩ germ`, then `limitPeriod` and
`period` are related by one fixed chart transition near every point: in the `−1` case
`g = Φ⁻¹ ∘ swap`, `σ = id`; in the `+1` case `g = Φ⁻¹`, `σ = transpose`.
Source: `graph_le_of_flatReading`, `phiMap_injective`, `finrank_graphOf`,
`Submodule.eq_of_le_of_finrank_eq`. -/
theorem localPlaneTransition_of_flatReading (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4)
    (period : Base → Period) (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (limitPeriod : Base → Period)
    (hL : VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod)
    (hflat : ∀ u ∈ V ∩ (germ : Set Base),
      FlatReading slitPin curvePin appendixPin seed period germ hscale u) :
    LocalPlaneTransition period limitPeriod (V ∩ (germ : Set Base)) := by
  intro u hu
  obtain ⟨ρ₀, hhalf, hev⟩ := hflat u hu
  have hopen : (V ∩ (germ : Set Base)) ∈ 𝓝 u :=
    ((marked_smoothing_domain W).isOpen.inter germ.isOpen).mem_nhds hu
  rcases hhalf with hm | hp
  · let Φ := phiMap slitPin curvePin appendixPin seed ρ₀
    have hΦ : Function.Injective Φ := phiMap_injective slitPin curvePin appendixPin seed ρ₀ hm
    let e : (Block × Block) ≃ₗ[ℂ] (Block × Block) := LinearEquiv.ofInjectiveEndo Φ hΦ
    let g : (Block × Block) ≃ₗ[ℂ] (Block × Block) :=
      (LinearEquiv.prodComm ℂ Block Block).trans e.symm
    refine ⟨g, ContinuousLinearEquiv.refl ℂ _, ?_⟩
    filter_upwards [hev, hopen] with t htev ht
    have hle : graphOf (wtr_toMat 4 (limitPeriod t)) ≤
        (graphOf (wtr_toMat 4 (period t))).map g.toLinearMap := by
      intro v hv
      have hrel := graph_le_of_flatReading slitPin curvePin appendixPin winding hWinding hdual
        hperiod hframe_compat_scalarExtension seed period germ hscale limitPeriod hL ρ₀ t ht
        (htev ht) v hv
      refine ⟨((Φ v).2, (Φ v).1), ?_, ?_⟩
      · exact (G34PlaneChartTransition.mem_graphOf _ _).2 hrel.1
      · change e.symm ((Φ v).1, (Φ v).2) = v
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
    show graphOf (wtr_toMat 4 (limitPeriod t)) =
      (graphOf (wtr_toMat 4 (period t))).map g.toLinearMap
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearEquiv.finrank_map_eq, finrank_graphOf, finrank_graphOf]
  · let Φ := phiMapPlus slitPin curvePin appendixPin seed ρ₀
    have hΦ : Function.Injective Φ := phiMapPlus_injective slitPin curvePin appendixPin seed ρ₀ hp
    let e : (Block × Block) ≃ₗ[ℂ] (Block × Block) := LinearEquiv.ofInjectiveEndo Φ hΦ
    refine ⟨e.symm, transposeCLE, ?_⟩
    filter_upwards [hev, hopen] with t htev ht
    have hle : graphOf (wtr_toMat 4 (limitPeriod t)) ≤
        (graphOf (wtr_toMat 4 (period t))ᵀ).map e.symm.toLinearMap := by
      intro v hv
      have hrel := graph_le_of_flatReading slitPin curvePin appendixPin winding hWinding hdual
        hperiod hframe_compat_scalarExtension seed period germ hscale limitPeriod hL ρ₀ t ht
        (htev ht) v hv
      refine ⟨Φ v, ?_, ?_⟩
      · exact (G34PlaneChartTransition.mem_graphOf _ _).2 hrel.2
      · change e.symm (e v) = v
        exact e.symm_apply_apply v
    show graphOf (wtr_toMat 4 (limitPeriod t)) =
      (graphOf (wtr_toMat 4 (period t))ᵀ).map e.symm.toLinearMap
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearEquiv.finrank_map_eq, finrank_graphOf, finrank_graphOf]

/-! ### A flat retained marking gives the flat reading -/

/-- The transport of the slit local system from the fibre at the principal lift of `b` to the
reference fibre, along the projection of a path in `ℍ¹⁷` (the transport inside `boundary_lifted`). -/
def principalTransport (b : boundary_punctured 17) :
    (D).variation.L.fiber (boundary_cover 17 (boundary_principalLift b)) ≃ₗ[ℚ]
      (D).variation.L.fiber ref :=
  (D).variation.L.transport (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath (boundary_principalLift b) (fun _ ↦ (D).reference)).map
      (boundary_cover 17).continuous))

/-- **A flat retained marking.** At every point `t` of `V ∩ germ` (read at the slit point
`r · b'`, `b'` the principal-lift point of `t / r`), the retained marking is one fixed reference
marking `m₀` of the reference fibre, transported to `b'` along the principal-lift path and then
compared with the Prym fibre: `mark = compare_{b'} ∘ τ⁻¹ ∘ m₀`. This is the parallel transport of
one marking along the flat structure; the pointwise binder `mark` of Top need not have it. -/
def FlatRetainedMark (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (m₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref) : Prop :=
  ∀ t (ht : t ∈ V ∩ (germ : Set Base))
    (hb : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift ⟨_, hscale t ht⟩)).val j).re),
    mark ⟨_, (D).chart_mem _ hb⟩ =
      (m₀.trans (principalTransport slitPin ⟨_, hscale t ht⟩).symm).trans ((D).compare _ hb)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **A flat marking reads the transported plane through `m₀`.** Under `filtration_eq`, at every
`t ∈ V ∩ germ` the transported Hodge plane is `Ψ_m₀ (weil_period_F (period t))`: the pointwise
`ρ(t) = τ_t ∘ compare⁻¹ ∘ mark` of `top_transported_eq_model_isometric` is `m₀`.
Source: `MarkedDiagonalIntegralDataOf.compare_filtration`, `RespectsFiltration`,
`slit_radius_eq_one`, `boundary_cover_principalLift` (the route of
`top_transported_eq_model_isometric` with `ρ` explicit). -/
theorem lifted_eq_of_flatRetainedMark (seed : wtr_Domain 4)
    (mark : G34RetainedPeriodPin.Marking seed) (period : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (m₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (hflat : FlatRetainedMark slitPin seed mark germ hscale m₀)
    (t : Base) (ht : t ∈ V ∩ (germ : Set Base)) :
    boundary_lifted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale t ht⟩) 1 =
      (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map
        (psi slitPin seed m₀).toLinearMap := by
  let b : boundary_punctured 17 := ⟨_, hscale t ht⟩
  have hbb : boundary_cover 17 (boundary_principalLift b) = b := boundary_cover_principalLift b
  have hbre : ∀ j, 0 < (b.val j).re := fun j ↦ slit_scaled_re_pos slitPin ht.1 j
  have hb' : ∀ j, 0 < ((boundary_cover 17 (boundary_principalLift b)).val j).re := by
    rw [hbb]
    exact hbre
  let b' := boundary_cover 17 (boundary_principalLift b)
  let tb : marked_smoothing_domain W := ⟨_, (D).chart_mem b' hb'⟩
  let C := (D).compare b' hb'
  let τ := principalTransport slitPin b
  have hF := (D).compare_filtration b' hb'
  have hM := filtration_eq tb
  have hmk : mark tb = (m₀.trans τ.symm).trans C := hflat t ht hb'
  have hCC : (C.symm.toLinearMap.baseChange ℂ) ∘ₗ (C.toLinearMap.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, LinearEquiv.symm_comp, LinearMap.baseChange_id]
  have hFb : (D).variation.F 1 b' =
      (((D).variation.F 1 b').map (C.toLinearMap.baseChange ℂ)).map
        (C.symm.toLinearMap.baseChange ℂ) := by
    rw [← Submodule.map_comp, hCC, Submodule.map_id]
  have kQ : τ.toLinearMap ∘ₗ C.symm.toLinearMap ∘ₗ (mark tb).toLinearMap = m₀.toLinearMap := by
    rw [hmk]
    ext x
    change τ (C.symm (C (τ.symm (m₀ x)))) = m₀ x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have kC : ∀ y, τ.toLinearMap.baseChange ℂ (C.symm.toLinearMap.baseChange ℂ
      ((mark tb).toLinearMap.baseChange ℂ y)) = m₀.toLinearMap.baseChange ℂ y := by
    intro y
    have h1 := LinearMap.congr_fun
      (LinearMap.baseChange_comp (A := ℂ) (mark tb).toLinearMap C.symm.toLinearMap) y
    have h2 := LinearMap.congr_fun (LinearMap.baseChange_comp (A := ℂ)
      (C.symm.toLinearMap ∘ₗ (mark tb).toLinearMap) τ.toLinearMap) y
    calc τ.toLinearMap.baseChange ℂ (C.symm.toLinearMap.baseChange ℂ
          ((mark tb).toLinearMap.baseChange ℂ y))
        = τ.toLinearMap.baseChange ℂ
          ((C.symm.toLinearMap ∘ₗ (mark tb).toLinearMap).baseChange ℂ y) :=
          congrArg _ h1.symm
      _ = (τ.toLinearMap ∘ₗ (C.symm.toLinearMap ∘ₗ (mark tb).toLinearMap)).baseChange ℂ y :=
          h2.symm
      _ = m₀.toLinearMap.baseChange ℂ y := by rw [kQ]
  have htb : (fun j ↦ ((D).radius : ℂ) * b'.val j) = t := by
    funext j
    change ((D).radius : ℂ) * (boundary_cover 17 (boundary_principalLift b)).val j = t j
    rw [hbb]
    change ((D).radius : ℂ) * (t j / ((D).radius : ℂ)) = t j
    rw [slit_radius_eq_one slitPin, one_mul, div_one]
  have hper : period tb = period t := congrArg period htb
  change ((D).variation.F 1 b').map (τ.toLinearMap.baseChange ℂ) = _
  rw [hFb, hF]
  change ((b60c_F (retainedPrymFibre tb)).map (C.symm.toLinearMap.baseChange ℂ)).map
      (τ.toLinearMap.baseChange ℂ) = _
  rw [← hM, hper]
  have kpt : ∀ x, τ.toLinearMap.baseChange ℂ (C.symm.toLinearMap.baseChange ℂ
      (((mark tb).toLinearMap.baseChange ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) x)) =
      (psi slitPin seed m₀).toLinearMap x :=
    fun x ↦ kC ((weil_period_homologyEquiv 3 1 (by norm_num) seed) x)
  ext z
  constructor
  · rintro ⟨a, ⟨b₀, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, (kpt x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, kpt x⟩

/-- A flat retained marking whose reference marking `m₀` sends the paper chart's eigenspace to one
eigenspace of the model gives the flat reading at every point of `V ∩ germ`.
Source: `lifted_eq_of_flatRetainedMark`. -/
theorem flatReading_of_flatRetainedMark (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed) (period : Base → Period)
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (m₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (hhalf : EigenHalf slitPin curvePin appendixPin seed m₀)
    (hflat : FlatRetainedMark slitPin seed mark germ hscale m₀) (u : Base) :
    FlatReading slitPin curvePin appendixPin seed period germ hscale u :=
  ⟨m₀, hhalf, Filter.Eventually.of_forall fun t ht ↦
    lifted_eq_of_flatRetainedMark slitPin seed mark period filtration_eq germ hscale m₀ hflat t ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **(B) from S2 and a flat reading, at Top's constants.** Hypotheses: Top's model-side binders as
written (those of `amended_completion_of_suppliers`), the supplier S2, and a locally fixed rational
reading of the transported Hodge plane at every point of `V ∩ germ` (`FlatReading`). S1 and S3
are not hypotheses: the flat reading gives one fixed chart transition between `period` and the
§2.2 `limitPeriod` near each point (`localPlaneTransition_of_flatReading`), and `han` does the
rest (`suppliers_S1_S3_of_transition`). Conclusion: `AmendedTopBinders`.
Source: `G34PlaneChartTransitionActual.amended_completion_of_S2_of_transition`,
`localPlaneTransition_of_flatReading`. -/
theorem amended_completion_of_S2_of_flatReading (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hS2 : ∀ limitPeriod : Base → Period,
      VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (germ : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)))
    (hflat : ∀ u ∈ V ∩ (germ : Set Base),
      FlatReading slitPin curvePin appendixPin seed period germ hscale u) :
    ∃ (limitPeriod : Base → Period)
      (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders slitPin curvePin appendixPin winding seed mark
        period limitPeriod positiveMark principalPath germ chart ψ columns e :=
  G34PlaneChartTransitionActual.amended_completion_of_S2_of_transition slitPin curvePin
    appendixPin winding hWinding hdual hperiod hframe_compat_scalarExtension seed mark hJ hpol
    period mapsTo filtration_eq positiveMark principalPath germ hgerm hCor47 han hscale
    hperiod_compat_marking hS2 fun L hL ↦
      localPlaneTransition_of_flatReading slitPin curvePin appendixPin winding hWinding hdual
        hperiod hframe_compat_scalarExtension seed period germ hscale L hL hflat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **(B) from S2 and a flat retained marking, at Top's constants.** Hypotheses: Top's model-side
binders as written, the supplier S2, and that Top's retained `mark` is flat on `V ∩ germ`
(`FlatRetainedMark`: the transport of one reference marking `m₀` along the principal-lift paths,
then compared) with `m₀` sending the paper chart's eigenspace to one eigenspace of the model (`EigenHalf`).
S1 and S3 are not hypotheses. Conclusion: `AmendedTopBinders`.
Source: `amended_completion_of_S2_of_flatReading`, `flatReading_of_flatRetainedMark`. -/
theorem amended_completion_of_S2_of_flatRetainedMark
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (hJ : G34RetainedPeriodPin.RespectsQuadraticAction mark)
    (hpol : G34RetainedPeriodPin.RespectsPolarization mark)
    (period : Base → Period)
    (mapsTo : MapsTo period V (wtr_Domain 4 : Set Period))
    (filtration_eq : G34RetainedPeriodPin.RespectsFiltration mark period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base) (hgerm : (0 : Base) ∈ germ)
    (hCor47 : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (han : AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)))
    (hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17)
    (hperiod_compat_marking : ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb))
    (hS2 : ∀ limitPeriod : Base → Period,
      VhsPlaneEq slitPin curvePin appendixPin germ hscale limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (germ : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)))
    (m₀ : HQ (retainedSeedFibre seed).X 1 ≃ₗ[ℚ] (D).variation.L.fiber ref)
    (hhalf : EigenHalf slitPin curvePin appendixPin seed m₀)
    (hflat : FlatRetainedMark slitPin seed mark germ hscale m₀) :
    ∃ (limitPeriod : Base → Period)
      (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders slitPin curvePin appendixPin winding seed mark
        period limitPeriod positiveMark principalPath germ chart ψ columns e :=
  amended_completion_of_S2_of_flatReading slitPin curvePin appendixPin winding hWinding hdual
    hperiod hframe_compat_scalarExtension seed mark hJ hpol period mapsTo filtration_eq
    positiveMark principalPath germ hgerm hCor47 han hscale hperiod_compat_marking hS2
    fun u _ ↦ flatReading_of_flatRetainedMark slitPin curvePin appendixPin seed mark period
      filtration_eq germ hscale m₀ hhalf hflat u

end HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat

#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.phiMap_injective
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.phiMapPlus_injective
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.graph_le_of_flatReading
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.finrank_graphOf
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.localPlaneTransition_of_flatReading
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.amended_completion_of_S2_of_flatReading
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.lifted_eq_of_flatRetainedMark
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.flatReading_of_flatRetainedMark
#print axioms HodgeLean.Foundations.Program.G34Native.G34PlaneChartTransitionFlat.amended_completion_of_S2_of_flatRetainedMark
