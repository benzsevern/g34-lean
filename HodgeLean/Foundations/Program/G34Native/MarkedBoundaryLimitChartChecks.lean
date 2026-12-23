module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLimitChartNormalization
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLogarithmicGraph
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodInverseCoordinateStep
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySquareZeroCoordinateTransport
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySquareZeroTransport
public import HodgeLean.Foundations.Program.G34Native.BoundaryMarkedRecordOnPositiveSlit
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverConsumers
public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistedLimitDefs

/-! # Limit-row consumer at the marked printed family -/

noncomputable section
open Filter Topology Set
open scoped Matrix
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

private abbrev Ambient := Fin 4 ⊕ Fin 4 → ℂ
private abbrev Block := Fin 4 → ℂ
private abbrev Base := Fin 17 → ℂ
private abbrev Period := Fin (4 ^ 2) → ℂ

set_option maxHeartbeats 400000 in
example
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (han : AnalyticOnNhd ℂ period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))))
    (hdom : MapsTo period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hmarkings : ∀ u (hu : u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))),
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
          polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X) (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).pol)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j)
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ)) (hF₀ : Module.finrank ℂ F₀ = 4)
    (hTate : F₀ ⊓ LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j)) = ⊥)
    (e : Ambient ≃L[ℂ] Block × Block)
    (t : Base → Block →L[ℂ] Ambient) (ht : ContinuousOn t W)
    (hhead : ∀ u ∈ W, IsUnit (((ContinuousLinearMap.fst ℂ Block Block).comp
      e.toContinuousLinearMap).comp (t u)))
    (hF : F₀ = LinearMap.range (t 0).toLinearMap)
    (ψ : Base → Period) (hψ : AnalyticOnNhd ℂ ψ W)
    (hψgraph : ∀ u ∈ W,
      ψ u = (boundary_periodHomEquiv 4).symm (boundary_frameGraph
        ((ContinuousLinearMap.fst ℂ Block Block).comp e.toContinuousLinearMap)
        ((ContinuousLinearMap.snd ℂ Block Block).comp e.toContinuousLinearMap) (t u)))
    (hN : ∀ j k, Matrix.toLin' (g34b_Mlog ι ε c j) *
      Matrix.toLin' (g34b_Mlog ι ε c k) = 0)
    (hgraph : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set Base),
      (boundary_periodPlane (period u)).map (marked_limit_untwist ι ε c u) =
        LinearMap.range (t u).toLinearMap) :
    MarkedPrintedBoundaryPeriodMap boundary_g34_universalFamily := by
  classical
  let b := (boundary_periodHomEquiv 4).symm
  let a : ℂ := 2 * Real.pi * Complex.I
  let N : Fin 17 → Module.End ℂ Ambient := fun j ↦ Matrix.toLin' (g34b_Mlog ι ε c j)
  let M := fun j ↦ LinearMap.toContinuousLinearMap (N j)
  let D : Base → Module.End ℂ Ambient := fun u ↦
    ∑ k, (Complex.log (u k) / a) • N k
  have hD (u : Base) : D u * D u = 0 := boundary_pairwise_zero_sum N hN _
  let H : Base → Ambient ≃L[ℂ] Ambient := fun u ↦
    (boundary_finiteExponentialEquiv (D u) ⟨2, by
      simpa only [pow_two] using hD u⟩).toContinuousLinearEquiv
  have hU (u : Base) : marked_limit_untwist ι ε c u = LinearMap.id - D u := by
    unfold marked_limit_untwist D a
    simp only [N, map_sum, map_smul]
  have hH (u : Base) : (H u).symm.toLinearMap = marked_limit_untwist ι ε c u := by
    change e1_expNil (-D u) = marked_limit_untwist ι ε c u
    rw [boundary_exp_squareZero _ (by simpa only [neg_mul_neg] using hD u), hU, sub_eq_add_neg] <;> rfl
  let p := (ContinuousLinearMap.fst ℂ Block Block).comp e.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℂ Block Block).comp e.toContinuousLinearMap
  let X := fun u ↦ boundary_frameGraph p q (t u)
  let A := fun j u ↦ b ((q - (X u).comp p).comp
    ((M j).comp ((t u).comp (Ring.inverse (p.comp (t u))))))
  let χ := fun u ↦ boundary_inversePeriodCoordinates e b (H u)
  let act := fun u j ↦ boundary_splitCoordinateAction e b (X u) (M j)
  let V := W ∩ (boundary_positiveSlit 17 : Set Base)
  have hV : IsOpen V := hW.inter (boundary_positiveSlit 17).isOpen
  have hinv (u : Base) (hu : u ∈ V) :
      DifferentiableAt ℂ (χ u) (period u) ∧
        ∃ θ : Period → Period, DifferentiableAt ℂ θ (χ u (period u)) ∧
          (θ ∘ χ u) =ᶠ[𝓝 (period u)] id ∧
          (χ u ∘ θ) =ᶠ[𝓝 (χ u (period u))] id := by
    have hr := congrArg (fun F : Submodule ℂ Ambient ↦ F.map (H u).toLinearMap) (hgraph u hu)
    change ((boundary_periodPlane (period u)).map (marked_limit_untwist ι ε c u)).map
      (H u).toLinearMap = (LinearMap.range (t u).toLinearMap).map (H u).toLinearMap at hr
    have hcomp : (H u).toLinearMap.comp (H u).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext (H u).apply_symm_apply
    rw [← hH, ← Submodule.map_comp, hcomp, Submodule.map_id] at hr
    have huW := Set.mem_of_mem_inter_left hu
    exact boundary_period_inverse_coordinates_aux e b (H u) (t u) (period u)
      (by simpa only [ContinuousLinearMap.comp_assoc] using hhead u huW)
      (hr.symm.trans (boundary_standardPeriodFrame_range (period u)).symm)
  let θ := fun u ↦ if hu : u ∈ V then (hinv u hu).2.choose else id
  have hθ (u : Base) (hu : u ∈ V) :
      DifferentiableAt ℂ (θ u) (χ u (period u)) ∧
        (θ u ∘ χ u) =ᶠ[𝓝 (period u)] id ∧
        (χ u ∘ θ u) =ᶠ[𝓝 (χ u (period u))] id := by
    simpa only [θ, dif_pos hu] using (hinv u hu).2.choose_spec
  have hchart := boundary_limit_graph_tangent_chart e b (t 0) (hhead 0 hW0) F₀ hF
  let chart := hchart.choose
  refine boundary_g34_record_on_positive_slit_marked_identity
    markedPrintedGeometricPrymFamily.toPrymFamily.fiber W hW hW0 period han hdom hmarkings
    ι ε hε c hc F₀ hF₀ hTate chart ψ hψ A ?_ ?_ χ θ
    (fun u hu ↦ (hinv u hu).1) (fun u hu ↦ (hθ u hu).1)
    (fun u hu ↦ (hθ u hu).2.1) (fun u hu ↦ (hθ u hu).2.2) act ?_ ?_
  · intro j
    exact boundary_normalized_scalar_column_continuous e b t 0
      (ht.continuousAt (hW.mem_nhds hW0)) (hhead 0 hW0) (M j)
  · intro j
    have hsingle : g34b_tangentMap (g34b_Mlog ι ε c) F₀ (Pi.single j 1) =
        F₀.mkQ ∘ₗ (N j) ∘ₗ F₀.subtype := by
      simp [g34b_tangentMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, Pi.single_apply, N]
    rw [hsingle]
    exact (hchart.choose_spec (M j)).symm
  · intro u hu j
    have huW := Set.mem_of_mem_inter_left hu
    rw [hψgraph u huW]
    exact boundary_splitCoordinateAction_derivative e b (t u) (M j)
      (by simpa only [ContinuousLinearMap.comp_assoc] using hhead u huW)
  · intro u hu j
    let v := boundary_logMotion a u j
    have hv0 : v 0 = u := by simp [v, boundary_logMotion]
    have hvc : ContinuousAt v 0 := (boundary_logMotion_derivative a u j).continuousAt
    have hv0V : v 0 ∈ V := hv0.symm ▸ hu
    have hv0W : v 0 ∈ W := Set.mem_of_mem_inter_left hv0V
    have hv : ∀ᶠ s in 𝓝 (0 : ℂ), v s ∈ V := hvc.eventually (hV.mem_nhds hv0V)
    have htcomp : ContinuousAt (t ∘ v) 0 := (ht.continuousAt (hW.mem_nhds hv0W)).comp hvc
    have huSlit : u ∈ (boundary_positiveSlit 17 : Set Base) := Set.mem_of_mem_inter_right hu
    have hj : 0 < (u j).re := huSlit j
    have hr := boundary_logarithmic_graph_rebase N hN
      (fun w ↦ boundary_periodPlane (period w)) u j hj
    have hplane : ∀ᶠ s in 𝓝 (0 : ℂ),
        (LinearMap.range (boundary_standardPeriodFrame 4 (period (v s))).toLinearMap).map
          (H u).symm.toLinearMap =
        (LinearMap.range (t (v s)).toLinearMap).map (LinearMap.id + s • (M j).toLinearMap) := by
      filter_upwards [hr, hv] with s hs hvs
      change (boundary_periodPlane (period (v s))).map (LinearMap.id - D u) =
        ((boundary_periodPlane (period (v s))).map (LinearMap.id - D (v s))).map
          (LinearMap.id + s • N j) at hs
      rw [boundary_standardPeriodFrame_range, hH, hU, hs, ← hU, hgraph (v s) hvs] <;> rfl
    have hid := boundary_rebased_period_graph_coordinates e b (H u) (t ∘ v) (period ∘ v)
      (M j) htcomp (hhead (v 0) hv0W) hplane
    change (fun s ↦ χ u (period (v s))) =ᶠ[𝓝 0]
      (fun s ↦ boundary_splitCoordinateAction e b (X (v 0)) (M j)
        (s, b (X (v s)))) at hid
    rw [hv0] at hid
    filter_upwards [hid, hv] with s hs hvs
    change χ u (period (v s)) = act u j (s, ψ (v s))
    rw [hψgraph (v s) (Set.mem_of_mem_inter_left hvs)]
    exact hs

end HodgeLean.Foundations.Program.G34Native
