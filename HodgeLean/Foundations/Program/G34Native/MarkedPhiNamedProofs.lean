module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedBoundaryLimitChartChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiNamedDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistedLimit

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
theorem marked_positive_slit_hodge_markings_aux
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
          polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X) (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).pol := by
  intro u hu
  let t : marked_smoothing_domain W := ⟨u, hu⟩
  let τ : wtr_Domain 4 := ⟨period u, hdom hu⟩
  exact ⟨s t, (weil_period_fibreMarking 3 1 (by norm_num) τ υ).trans (e₀ t),
    weil_hodge_marking_at_graph_period 3 1 (by norm_num) _ υ (e₀ t) (hJ t) (hpol t) τ (hframe t)⟩

set_option maxHeartbeats 400000 in
theorem marked_positive_slit_limit_coordinates_aux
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
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) := by
  classical
  let b := (boundary_periodHomEquiv 4).symm
  let a : ℂ := 2 * Real.pi * Complex.I
  let N : Fin 17 → Module.End ℂ Ambient := fun j ↦ Matrix.toLin' (g34b_Mlog ι ε c j)
  have hN (j k : Fin 17) : N j * N k = 0 := by
    have hmatrix : (g34b_N j).map ι * (g34b_N k).map ι = 0 := by
      change ι.mapMatrix (g34b_N j) * ι.mapMatrix (g34b_N k) = 0
      rw [← map_mul, g34b_h1 j k, map_zero]
    change (N j).comp (N k) = 0
    rw [show (N j).comp (N k) = Matrix.toLin' (g34b_Mlog ι ε c j * g34b_Mlog ι ε c k)
      from (Matrix.toLin'_mul _ _).symm]
    simp only [g34b_Mlog, smul_mul_assoc, mul_smul_comm, hmatrix, smul_zero, map_zero]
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
    simpa only [θ, dite_eq_left hu] using (hinv u hu).2.choose_spec
  have hchart := boundary_limit_graph_tangent_chart e b (t 0) (hhead 0 hW0) F₀ hF
  let chart := hchart.choose
  refine ⟨chart, A, ?_, ?_, χ, θ, (fun u hu ↦ (hinv u hu).1),
    (fun u hu ↦ (hθ u hu).1), (fun u hu ↦ (hθ u hu).2.1),
    (fun u hu ↦ (hθ u hu).2.2), act, ?_, ?_⟩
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

set_option maxHeartbeats 400000 in
theorem marked_positive_slit_phi_assembly_aux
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
    Nonempty (MarkedPrintedBoundaryPeriodMap boundary_g34_universalFamily) := by
  let W := smoothing_power_neighborhood marked_plumbing_neighborhood c
  let ε : ℤ := if rev then -1 else 1
  have hε : ε = 1 ∨ ε = -1 := by
    cases rev <;> simp [ε]
  have hzero : (0 : Base) ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro j
    change ‖(0 : ℂ)‖ < (1001 / 1000 : ℝ)
    norm_num
  have hW0 : (0 : Base) ∈ W :=
    (smoothing_atlas_pullback marked_plumbing_neighborhood hzero c hc
      (fun q ↦ marked_plumbing_branches q.val) marked_plumbing_distinct).1
  let normalized := marked_normalized_positive_slit_period W s υ e₀ hJ hpol
  let period := normalized.val
  have hdom := normalized.property.1
  have hmarkings :=
    marked_positive_slit_hodge_markings_aux W s υ e₀ hJ hpol period hdom normalized.property.2
  have hlimit := marked_smoothing_diagonal_limit_plane V z₀ hw h0 hΛ A
    (2 * hp_embed g34b_ω + 1) a₂ hne i e.toLinearEquiv ψ σ hσ hli hleft hright u hu hp_embed ε c hN hdiag
  have hdiagonal := hselected.trans hlimit.1
  have hF₀ : Module.finrank ℂ F₀ = 4 := by
    rw [hdiagonal]
    exact hlimit.2.1
  have hdisjoint : F₀ ⊓ LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog hp_embed ε c j)) = ⊥ := by
    rw [hdiagonal]
    exact hlimit.2.2
  obtain ⟨chart, A, hA, hA0, χ, θ, hχ, hθ, hleft, hright, act, hact, hid⟩ :=
    marked_positive_slit_limit_coordinates_aux W W.isOpen hW0 period hp_embed ε c
      F₀ e t ht hhead hF ψ hψgraph hgraph
  exact ⟨boundary_g34_record_on_positive_slit_marked_identity
    markedPrintedGeometricPrymFamily.toPrymFamily.fiber W W.isOpen hW0 period han hdom hmarkings
    hp_embed ε hε c hc F₀ hF₀ hdisjoint chart ψ hψ A hA hA0 χ θ hχ hθ hleft hright act hact hid⟩

end HodgeLean.Foundations.Program.G34Native
