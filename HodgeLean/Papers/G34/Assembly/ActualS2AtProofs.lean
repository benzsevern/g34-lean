module

public import HodgeLean.Papers.G34.Assembly.FrameOriginAt
public import HodgeLean.Papers.G34.Assembly.ActualSlitFramesAnyPin
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualS2Bridge
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFrameGraphChart

@[expose] public section

/-!
# S2 at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R4 part 2 at `Φ`): body

One `_aux` body for `G34ActualS2At.g34_actual_S2_at`: the body of
`G34ActualS2Leray.g34_actual_S2_leray_aux` with the suppliers at a variable flat isomorphism `Φ`
(`PinAt Φ`, `curvePeriodMarksAt Φ`, `jointAppendixCellsAt Φ`, W1's `g34_phi1_of_chainC Φ`,
`g34_actual_hperiod_at Φ`, `g34_hscale_unitGerm_at Φ`, `g34_actual_frame_conclusion_at Φ`,
`slit_monodromy_isNilpotent_at Φ`, `frame_origin_eq_limit_at Φ`).

Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Filter Topology Set
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34ActualS2At

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)
set_option hygiene false in
local notation "SlitPin" => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option hygiene false in
local notation "SlitAt" =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data
set_option hygiene false in
local notation "CurveAt" => G34PinCellsAt.curvePeriodMarksAt Φ
set_option hygiene false in
local notation "CellsAt" => G34PinCellsAt.jointAppendixCellsAt Φ

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Body of `g34_actual_S2_at`. -/
theorem g34_actual_S2_at_aux :
    ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq SlitPin
        CurveAt CellsAt
        g34UnitGerm (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)) := by
  intro limitPeriod hL
  obtain ⟨W, hW, h0, -, σ, -, -, -, τ, hτ, hτW, hτspan⟩ :=
    G34ActualSlitFramesAnyPin.slit_eigen_frames_of_nilpotent SlitPin
      (G34ActualFrameAt.slit_monodromy_isNilpotent_at Φ)
  have hU5a' := frame_origin_eq_limit_at Φ W hW h0 τ hτ (hτW 0 h0).1 hτspan
  -- Step 1: transport by a left inverse of `leftEmbed` and the chart.
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
    (CellsAt).leftEmbed
    (LinearMap.ker_eq_bot.mpr (G34FlatPositiveMark.leftEmbed_injective _))
  let ψ := (CellsAt).leftEmbed ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap
  have hψinj : Function.Injective ψ :=
    (G34FlatPositiveMark.leftEmbed_injective _).comp (marked_root_limit_chart true).symm.injective
  let φ := (marked_root_limit_chart true).toLinearMap ∘ₗ π
  let w : Fin 4 → Base → Block × Block := fun i s ↦ φ (τ i s)
  have hmemE : ∀ s ∈ W, ∀ i,
      τ i s ∈ LinearMap.range (CellsAt).leftEmbed := by
    intro s hs i
    rw [G34FlatPositiveMark.leftEmbed_range]
    have h1 : τ i s ∈ Submodule.span ℂ (Set.range fun i ↦ τ i s) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [(hτW s hs).2] at h1
    exact h1.2
  have hψφ : ∀ s ∈ W, ∀ i, ψ (w i s) = τ i s := by
    intro s hs i
    obtain ⟨a, ha⟩ := hmemE s hs i
    show (CellsAt).leftEmbed ((marked_root_limit_chart true).symm
      ((marked_root_limit_chart true) (π (τ i s)))) = τ i s
    rw [LinearEquiv.symm_apply_apply, ← ha]
    exact congrArg _ (LinearMap.congr_fun hπ a)
  have hspanW : ∀ s ∈ W, Submodule.span ℂ (Set.range fun i ↦ τ i s) =
      (Submodule.span ℂ (Set.range fun i ↦ w i s)).map ψ := by
    intro s hs
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun t ↦ Submodule.span ℂ (Set.range t)) ?_
    funext i
    exact (hψφ s hs i).symm
  have hli0 : LinearIndependent ℂ (fun i ↦ w i 0) := by
    apply LinearIndependent.of_comp ψ
    have h : (⇑ψ ∘ fun i ↦ w i 0) = fun i ↦ τ i 0 := funext fun i ↦ hψφ 0 h0 i
    rw [h]
    exact (hτW 0 h0).1
  -- Step 2: transversality at `0`, from U5a and the paper-graph form of `limitPullback`.
  obtain ⟨A₀, hA₀⟩ := G34PlaneCompletionActual.limitPullback_eq_paperGraph
    SlitPin CurveAt
    CellsAt G34ActualWinding.g34Winding
    G34ActualWinding.g34Winding_positive (G34PhiWire.g34_phi1_of_chainC Φ)
    (G34ActualReferenceAt.g34_actual_hperiod_at Φ)
    (fun j _ ↦ G34ActualFrameAt.g34_actual_frame_conclusion_at Φ j)
  have hw0 : Submodule.span ℂ (Set.range fun i ↦ w i 0) =
      LinearMap.range ((Matrix.toLin' A₀).prod LinearMap.id) := by
    have h1 : (Submodule.span ℂ (Set.range fun i ↦ w i 0)).map ψ =
        (LinearMap.range ((Matrix.toLin' A₀).prod LinearMap.id)).map ψ := by
      rw [← hspanW 0 h0, hU5a', ← hA₀]
      exact (Submodule.map_comp _ _ _).symm
    exact Submodule.map_injective_of_injective hψinj h1
  have htr0 : Disjoint (Submodule.span ℂ (Set.range fun i ↦ w i 0))
      (LinearMap.range (LinearMap.inl ℂ Block Block)) := by
    rw [hw0]
    exact G34PlaneAmendmentJointWitness.paperGraph_disjoint_inl (Matrix.toLin' A₀)
  -- Step 3: the coordinate from U5b at `x₀ = 0`, read at `u / radius`.
  have hw : ∀ i k, AnalyticOnNhd ℂ (fun s ↦ (w i s).1 k) W ∧
      AnalyticOnNhd ℂ (fun s ↦ (w i s).2 k) W := fun i k ↦
    ⟨G34ActualS2Bridge.analyticOnNhd_linear_of_coord (τ i) W (hτ i)
        (LinearMap.proj (R := ℂ) k ∘ₗ LinearMap.fst ℂ Block Block ∘ₗ φ),
      G34ActualS2Bridge.analyticOnNhd_linear_of_coord (τ i) W (hτ i)
        (LinearMap.proj (R := ℂ) k ∘ₗ LinearMap.snd ℂ Block Block ∘ₗ φ)⟩
  obtain ⟨Y, hY, hYspan⟩ := paperGraph_coord_analytic_of_frames w W hW 0 h0 hw hli0 htr0
  let scL : Base →L[ℂ] Base := ((SlitAt).radius : ℂ)⁻¹ • ContinuousLinearMap.id ℂ Base
  have hsc : ∀ u : Base, (fun j ↦ u j / ((SlitAt).radius : ℂ)) = scL u := by
    intro u
    funext j
    simp [scL, div_eq_inv_mul]
  refine ⟨fun u ↦ G34PlaneWitnessTop.ofMatL (Y (scL u)), ?_, ?_⟩
  · show AnalyticAt ℂ (fun u i ↦ Y (scL u) (finProdFinEquiv.symm (Fin.cast (sq 4) i)).1
      (finProdFinEquiv.symm (Fin.cast (sq 4) i)).2) 0
    refine AnalyticAt.pi fun i ↦ ?_
    exact (hY (finProdFinEquiv.symm (Fin.cast (sq 4) i)).1
      (finProdFinEquiv.symm (Fin.cast (sq 4) i)).2).comp_of_eq (scL.analyticAt 0) (map_zero scL)
  -- Step 4: identification through the plane equation.
  · have hev : ∀ᶠ s in 𝓝 (0 : Base), s ∈ W ∧ Submodule.span ℂ (Set.range fun i ↦ w i s) =
        LinearMap.range ((Matrix.toLin' (Y s)).prod LinearMap.id) :=
      Filter.Eventually.and (hW.mem_nhds h0) hYspan
    have htend : Tendsto scL (𝓝 0) (𝓝 0) := by
      have h := scL.continuous.tendsto 0
      rwa [map_zero] at h
    filter_upwards [htend.eventually hev] with u hu hmem
    obtain ⟨huW, huY⟩ := hu
    have hVu := hL u hmem
      (G34PlaneCompletionActual.scaled_pos SlitPin u hmem.1)
    rw [G34PlaneCompletionActual.printedUntwist_range] at hVu
    have hz : (boundary_cover 17
        (boundary_principalLift ⟨_, (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) u hmem⟩)).val =
          scL u :=
      (congrArg Subtype.val
        (boundary_cover_principalLift
          ⟨_, (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) u hmem⟩)).trans (hsc u)
    have hτz := hτspan
      (boundary_principalLift ⟨_, (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) u hmem⟩)
      (by rw [hz]; exact huW)
    rw [hz] at hτz
    have heq : (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u) -
          G34PlaneCompletionActual.shearMat u)).prod LinearMap.id)).map ψ =
        (LinearMap.range ((Matrix.toLin' (Y (scL u))).prod LinearMap.id)).map ψ := by
      rw [← huY, ← hspanW _ huW, hτz]
      exact hVu
    have hmat := G34PlaneCompletionActual.range_prod_injective
      (Submodule.map_injective_of_injective hψinj heq)
    show G34PlaneWitnessTop.ofMatL (Y (scL u)) = _
    rw [← hmat, map_sub, G34PlaneCompletionActual.wtr_toMat_eq_symm,
      LinearEquiv.apply_symm_apply]

end HodgeLean.Papers.G34.G34ActualS2At
