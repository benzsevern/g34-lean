module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiNamedProofs

/-! Implication from same-frame and meridian comparison data on the marked
plumbing chart. The retained period, transported frame and diagonal
comparison refer to the same marking. -/

@[expose] public section

noncomputable section
open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)

set_option maxHeartbeats 400000 in
/-- Transport the reference rational marking to each retained positive-slit period.
Source: MarkedPeriodMarkingsChecks, retained-period consumer example; weil_hodge_marking_at_graph_period. -/
theorem marked_positive_slit_hodge_markings
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre 3 1 (by norm_num) υ).X)
        (weil_period_fibre 3 1 (by norm_num) υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X)
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).pol)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hdom : MapsTo period (marked_smoothing_domain W : Set (Fin 17 → ℂ))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hframe : ∀ t : marked_smoothing_domain W,
      (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map
        ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ
          (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap) =
        b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t))) :
    ∀ u (hu : u ∈ (W : Set Base) ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))),
      ∃ s, ∃ e : HQ (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X 1 ≃ₗ[ℚ]
          HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X 1,
        (∀ x, e ((weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).W.J x) =
          (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.J (e x)) ∧
        (b60c_F (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩)).map
          (e.toLinearMap.baseChange ℂ) = b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s) ∧
        exteriorPower.map 2 e.toLinearMap
          (polarizationVec (torusCohomology_cupProductOf
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X)
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).pol) =
          polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X) (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).pol :=
  marked_positive_slit_hodge_markings_aux W s υ e₀ hJ hpol period hdom hframe

set_option maxHeartbeats 400000 in
example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre 3 1 (by norm_num) υ).X)
        (weil_period_fibre 3 1 (by norm_num) υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X)
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).pol)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hdom : MapsTo period (marked_smoothing_domain W : Set (Fin 17 → ℂ))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hframe : ∀ t : marked_smoothing_domain W,
      (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (period t))).map
        ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ
          (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap) =
        b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t))) :
    ∀ u (hu : u ∈ (W : Set Base) ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))),
      ∃ s, ∃ e : HQ (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X 1 ≃ₗ[ℚ]
          HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X 1,
        (∀ x, e ((weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).W.J x) =
          (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.J (e x)) ∧
        (b60c_F (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩)).map
          (e.toLinearMap.baseChange ℂ) = b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s) ∧
        exteriorPower.map 2 e.toLinearMap
          (polarizationVec (torusCohomology_cupProductOf
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X)
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).pol) =
          polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X) (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).pol :=
  marked_positive_slit_hodge_markings W s υ e₀ hJ hpol period hdom hframe

set_option maxHeartbeats 400000 in
/-- Construct the limit chart, columns and inverse-action germs from the retained slit frame.
Source: MarkedBoundaryLimitChartChecks, marked printed family consumer example; G34 v1.5, Proposition 8.5. -/
theorem marked_positive_slit_limit_coordinates
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ)
    (c : Fin 17 → ℕ)
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ))
    (e : Ambient ≃L[ℂ] Block × Block)
    (t : Base → Block →L[ℂ] Ambient) (ht : ContinuousOn t W)
    (hhead : ∀ u ∈ W, IsUnit (((ContinuousLinearMap.fst ℂ Block Block).comp
      e.toContinuousLinearMap).comp (t u)))
    (hF : F₀ = LinearMap.range (t 0).toLinearMap)
    (ψ : Base → Period)
    (hψgraph : ∀ u ∈ W,
      ψ u = (boundary_periodHomEquiv 4).symm (boundary_frameGraph
        ((ContinuousLinearMap.fst ℂ Block Block).comp e.toContinuousLinearMap)
        ((ContinuousLinearMap.snd ℂ Block Block).comp e.toContinuousLinearMap) (t u)))
    (hgraph : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set Base),
      (boundary_periodPlane (period u)).map (marked_limit_untwist ι ε c u) =
        LinearMap.range (t u).toLinearMap) :
    ∃ chart : (F₀ →ₗ[ℂ] (Fin 4 ⊕ Fin 4 → ℂ) ⧸ F₀) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ),
    ∃ A : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
    (∀ j, ContinuousAt (A j) 0) ∧
    (∀ j, A j 0 = chart (g34b_tangentMap (g34b_Mlog ι ε c) F₀
      (Pi.single j 1))) ∧
    ∃ (χ θ : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ),
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), DifferentiableAt ℂ (χ u) (period u)) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      DifferentiableAt ℂ (θ u) (χ u (period u))) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((θ u) ∘ (χ u)) =ᶠ[𝓝 (period u)] id) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((χ u) ∘ (θ u)) =ᶠ[𝓝 (χ u (period u))] id) ∧
    ∃ act : (Fin 17 → ℂ) → Fin 17 → ℂ × (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ,
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      HasFDerivAt (act u j)
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (4 ^ 2) → ℂ)).smulRight (A j u) +
          ContinuousLinearMap.snd ℂ ℂ (Fin (4 ^ 2) → ℂ)) (0, ψ u)) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      (fun s ↦ χ u (period (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))
        =ᶠ[𝓝 0] (fun s ↦ act u j
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) :=
  marked_positive_slit_limit_coordinates_aux W hW hW0 period ι ε c F₀ e t ht hhead hF ψ hψgraph hgraph

set_option maxHeartbeats 400000 in
example
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ)
    (c : Fin 17 → ℕ)
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ))
    (e : Ambient ≃L[ℂ] Block × Block)
    (t : Base → Block →L[ℂ] Ambient) (ht : ContinuousOn t W)
    (hhead : ∀ u ∈ W, IsUnit (((ContinuousLinearMap.fst ℂ Block Block).comp
      e.toContinuousLinearMap).comp (t u)))
    (hF : F₀ = LinearMap.range (t 0).toLinearMap)
    (ψ : Base → Period)
    (hψgraph : ∀ u ∈ W,
      ψ u = (boundary_periodHomEquiv 4).symm (boundary_frameGraph
        ((ContinuousLinearMap.fst ℂ Block Block).comp e.toContinuousLinearMap)
        ((ContinuousLinearMap.snd ℂ Block Block).comp e.toContinuousLinearMap) (t u)))
    (hgraph : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set Base),
      (boundary_periodPlane (period u)).map (marked_limit_untwist ι ε c u) =
        LinearMap.range (t u).toLinearMap) :
    ∃ chart : (F₀ →ₗ[ℂ] (Fin 4 ⊕ Fin 4 → ℂ) ⧸ F₀) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ),
    ∃ A : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
    (∀ j, ContinuousAt (A j) 0) ∧
    (∀ j, A j 0 = chart (g34b_tangentMap (g34b_Mlog ι ε c) F₀
      (Pi.single j 1))) ∧
    ∃ (χ θ : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ),
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), DifferentiableAt ℂ (χ u) (period u)) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      DifferentiableAt ℂ (θ u) (χ u (period u))) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((θ u) ∘ (χ u)) =ᶠ[𝓝 (period u)] id) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((χ u) ∘ (θ u)) =ᶠ[𝓝 (χ u (period u))] id) ∧
    ∃ act : (Fin 17 → ℂ) → Fin 17 → ℂ × (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ,
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      HasFDerivAt (act u j)
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (4 ^ 2) → ℂ)).smulRight (A j u) +
          ContinuousLinearMap.snd ℂ ℂ (Fin (4 ^ 2) → ℂ)) (0, ψ u)) ∧
    (∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      (fun s ↦ χ u (period (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))
        =ᶠ[𝓝 0] (fun s ↦ act u j
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) :=
  marked_positive_slit_limit_coordinates W hW hW0 period ι ε c F₀ e t ht hhead hF ψ hψgraph hgraph

set_option maxHeartbeats 400000 in
/-- Assemble the boundary period map on the power-rescaled marked plumbing chart.
Source: MarkedBoundaryLimitChartChecks and MarkedPeriodMarkingsChecks; G34 v1.5, Proposition 8.5. -/
theorem marked_positive_slit_phi_assembly
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j) (rev : Bool)
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood c) →
      PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre 3 1 (by norm_num) υ).X)
        (weil_period_fibre 3 1 (by norm_num) υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X)
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).pol)
    (han : AnalyticOnNhd ℂ
      (marked_normalized_positive_slit_period (smoothing_power_neighborhood marked_plumbing_neighborhood c) s υ e₀ hJ hpol).val
      (marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood c) :
        Set Base))
    (F₀ : Submodule ℂ Ambient)
    (e : Ambient ≃L[ℂ] Block × Block)
    (t : Base → Block →L[ℂ] Ambient)
    (ht : ContinuousOn t (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base))
    (hhead : ∀ u ∈ (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base),
      IsUnit (((ContinuousLinearMap.fst ℂ Block Block).comp
        e.toContinuousLinearMap).comp (t u)))
    (hF : F₀ = LinearMap.range (t 0).toLinearMap)
    (ψ : Base → Period)
    (hψ : AnalyticOnNhd ℂ ψ
      (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base))
    (hψgraph : ∀ u ∈ (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base),
      ψ u = (boundary_periodHomEquiv 4).symm (boundary_frameGraph
        ((ContinuousLinearMap.fst ℂ Block Block).comp e.toContinuousLinearMap)
        ((ContinuousLinearMap.snd ℂ Block Block).comp e.toContinuousLinearMap) (t u)))
    (hgraph : ∀ u ∈ (marked_smoothing_domain
        (smoothing_power_neighborhood marked_plumbing_neighborhood c) : Set Base),
      (boundary_periodPlane ((marked_normalized_positive_slit_period
        (smoothing_power_neighborhood marked_plumbing_neighborhood c) s υ e₀ hJ hpol).val u)).map
        (marked_limit_untwist hp_embed
        (if rev then -1 else 1) c u) = LinearMap.range (t u).toLinearMap)
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (A : Module.End ℂ (V.L.cFiber (e1_cover z₀))) (a₂ : ℂ) (hne : 2 * hp_embed g34b_ω + 1 ≠ a₂)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace (2 * hp_embed g34b_ω + 1))
    (σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → V.L.cFiber (e1_cover z₀))
    (hσ : ∀ k, ContinuousAt (fun t ↦ d1_coord _ (σ k t)) 0)
    (hli : LinearIndependent ℂ (fun k ↦ σ k 0))
    (hleft : ∀ k, σ (Sum.inl k) 0 =
      i (e.toLinearEquiv.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 (ψ 0)) (Pi.single k 1))))
    (hright : ∀ k, A (σ (Sum.inr k) 0) = a₂ • σ (Sum.inr k) 0)
    (u : ℍ → Fin 17 → ℂ) (hu : Tendsto u UpperHalfPlane.atImInfty (𝓝 0))
    (hN : (LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog hp_embed (if rev then -1 else 1) c j))).map
      ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) ≤
      LinearMap.range ((e1_N V z₀).baseChange ℂ))
    (hdiag : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V z₀ z 1 =
      Submodule.span ℂ (Set.range fun k ↦ σ k (u z)))
    (hselected : F₀ = (e1_limitHodge V z₀ 1).comap ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap)) :
    Nonempty (MarkedPrintedBoundaryPeriodMap boundary_g34_universalFamily) :=
  marked_positive_slit_phi_assembly_aux c hc rev s υ e₀ hJ hpol han F₀ e t ht hhead hF ψ hψ hψgraph hgraph V z₀ hw h0 hΛ A a₂ hne i σ hσ hli hleft hright u hu hN hdiag hselected

set_option maxHeartbeats 400000 in
example
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j) (rev : Bool)
    (s : marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood c) →
      PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ] HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre 3 1 (by norm_num) υ).X)
        (weil_period_fibre 3 1 (by norm_num) υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X)
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).pol)
    (han : AnalyticOnNhd ℂ
      (marked_normalized_positive_slit_period (smoothing_power_neighborhood marked_plumbing_neighborhood c) s υ e₀ hJ hpol).val
      (marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood c) :
        Set Base))
    (F₀ : Submodule ℂ Ambient)
    (e : Ambient ≃L[ℂ] Block × Block)
    (t : Base → Block →L[ℂ] Ambient)
    (ht : ContinuousOn t (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base))
    (hhead : ∀ u ∈ (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base),
      IsUnit (((ContinuousLinearMap.fst ℂ Block Block).comp
        e.toContinuousLinearMap).comp (t u)))
    (hF : F₀ = LinearMap.range (t 0).toLinearMap)
    (ψ : Base → Period)
    (hψ : AnalyticOnNhd ℂ ψ
      (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base))
    (hψgraph : ∀ u ∈ (smoothing_power_neighborhood marked_plumbing_neighborhood c : Set Base),
      ψ u = (boundary_periodHomEquiv 4).symm (boundary_frameGraph
        ((ContinuousLinearMap.fst ℂ Block Block).comp e.toContinuousLinearMap)
        ((ContinuousLinearMap.snd ℂ Block Block).comp e.toContinuousLinearMap) (t u)))
    (hgraph : ∀ u ∈ (marked_smoothing_domain
        (smoothing_power_neighborhood marked_plumbing_neighborhood c) : Set Base),
      (boundary_periodPlane ((marked_normalized_positive_slit_period
        (smoothing_power_neighborhood marked_plumbing_neighborhood c) s υ e₀ hJ hpol).val u)).map
        (marked_limit_untwist hp_embed
        (if rev then -1 else 1) c u) = LinearMap.range (t u).toLinearMap)
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (A : Module.End ℂ (V.L.cFiber (e1_cover z₀))) (a₂ : ℂ) (hne : 2 * hp_embed g34b_ω + 1 ≠ a₂)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace (2 * hp_embed g34b_ω + 1))
    (σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → V.L.cFiber (e1_cover z₀))
    (hσ : ∀ k, ContinuousAt (fun t ↦ d1_coord _ (σ k t)) 0)
    (hli : LinearIndependent ℂ (fun k ↦ σ k 0))
    (hleft : ∀ k, σ (Sum.inl k) 0 =
      i (e.toLinearEquiv.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 (ψ 0)) (Pi.single k 1))))
    (hright : ∀ k, A (σ (Sum.inr k) 0) = a₂ • σ (Sum.inr k) 0)
    (u : ℍ → Fin 17 → ℂ) (hu : Tendsto u UpperHalfPlane.atImInfty (𝓝 0))
    (hN : (LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog hp_embed (if rev then -1 else 1) c j))).map
      ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) ≤
      LinearMap.range ((e1_N V z₀).baseChange ℂ))
    (hdiag : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V z₀ z 1 =
      Submodule.span ℂ (Set.range fun k ↦ σ k (u z)))
    (hselected : F₀ = (e1_limitHodge V z₀ 1).comap ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap)) :
    MarkedPrintedBoundaryPeriodMap boundary_g34_universalFamily :=
  Classical.choice (marked_positive_slit_phi_assembly c hc rev s υ e₀ hJ hpol han F₀ e t ht hhead hF ψ hψ hψgraph hgraph V z₀ hw h0 hΛ A a₂ hne i σ hσ hli hleft hright u hu hN hdiag hselected)

end HodgeLean.Foundations.Program.G34Native
