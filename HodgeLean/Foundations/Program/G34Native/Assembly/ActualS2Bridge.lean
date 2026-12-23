module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualSlitEigenFrames
public import HodgeLean.Foundations.Program.G34Native.Assembly.TopAmendedBindersChecks

/-! # S2 at Top's actual pins from U4 and the statements of U5a and U5b (bridge U5c)

The `hS2` hypothesis of `G34PlaneFlatSupply.amended_completion_actual_of_S2` is derived from

* U4, `g34_actual_slit_eigen_frames`: four analytic frames `τ` of the
  untwisted `F¹` plane meet the `root`-eigenspace `E`, in the scaled coordinate `s = u / radius`;
* the statement of U5a, `U5aStatement` (taken as a hypothesis): the frame plane at `0` is the
  limit plane `limitPullback.map leftEmbed`;
* the statement of U5b, `U5bStatement` (taken as a hypothesis): analytic frames with a
  transversal plane at `x₀` give an analytic paper-graph coordinate near `x₀`.

The route has four steps: transport the frames by a left inverse of `leftEmbed` and
the chart `marked_root_limit_chart true`; transversality at `0` from U5a,
`limitPullback_eq_paperGraph` and `paperGraph_disjoint_inl`; the coordinate from U5b at `x₀ = 0`,
read at `u / radius`; identification with `limitPeriod u − K_u` through `VhsPlaneEq`,
`printedUntwist_range`, `range_prod_injective` and `wtr_toMat_eq_symm`.

`g34_amended_rank_actual_of_units` applies `g34_amended_rank_actual_of_S2` to the bridge, so Lean
checks that the bridge's conclusion is the `hS2` binder verbatim.

`U5bStatement` is universe-polymorphic (`F : Type u`); the bridge uses it at `u = 0`
(`F := Fin 17 → ℂ`).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34ActualS2Bridge

open G34RetainedMarkNonchoice

universe u

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
set_option quotPrecheck false in
local notation "zRef" => (fun _ : Fin 17 ↦ (SlitD).reference)
local notation "bRef" => (boundary_cover 17 zRef)
local notation "root" => hp_embed QuadraticAlgebra.omega

/-- **The statement of U5a**: for U4's output shape (an open `W ∋ 0`, frames `τ` with analytic
coordinates on `W`, independent at `0`, spanning the untwisted `F¹` plane meet `E` at every punctured
point of `W`), the frame plane at `0` is the limit plane `limitPullback.map leftEmbed`. G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §8.2, Lemma 8.3 (the limit plane), citation not checked against the text.
-/
def U5aStatement : Prop :=
  ∀ (W : Set Base) (hW : IsOpen W) (h0 : (0 : Base) ∈ W)
    (τ : Fin 4 → Base → (SlitD).variation.L.cFiber bRef)
    (hτ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W)
    (hli : LinearIndependent ℂ (fun i ↦ τ i 0))
    (hspan : ∀ z, (boundary_cover 17 z).val ∈ W →
      Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
        boundary_untwisted (SlitD).variation zRef z 1 ⊓
          Module.End.eigenspace (marked_diagonal_operator SlitD) root),
    Submodule.span ℂ (Set.range fun i ↦ τ i 0) =
      G34ActualJointMark.jointAppendixCells.limitPullback.map
        G34ActualJointMark.jointAppendixCells.leftEmbed

/-- **The statement of U5b**: four frames of `Block × Block` with analytic coordinates on an open
`U ∋ x₀`, independent at `x₀`, whose plane at `x₀` misses `Block × 0`, have near `x₀` the
paper-graph form `range ((toLin' (Y s)).prod id)` with `Y` analytic at `x₀`. Universe-polymorphic in
the parameter space `F`. Source: `boundary_graph_chart_analytic`, `exists_paperGraph_of_disjoint`.
-/
def U5bStatement : Prop :=
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (w : Fin 4 → F → Block × Block) (U : Set F) (hU : IsOpen U) (x₀ : F) (hx₀ : x₀ ∈ U)
    (hw : ∀ i k, AnalyticOnNhd ℂ (fun s ↦ (w i s).1 k) U ∧
      AnalyticOnNhd ℂ (fun s ↦ (w i s).2 k) U)
    (hli : LinearIndependent ℂ (fun i ↦ w i x₀))
    (htr : Disjoint (Submodule.span ℂ (Set.range fun i ↦ w i x₀))
      (LinearMap.range (LinearMap.inl ℂ Block Block))),
    ∃ Y : F → Mat, (∀ k l, AnalyticAt ℂ (fun s ↦ Y s k l) x₀) ∧
      ∀ᶠ s in 𝓝 x₀, Submodule.span ℂ (Set.range fun i ↦ w i s) =
        LinearMap.range ((Matrix.toLin' (Y s)).prod LinearMap.id)

set_option maxHeartbeats 400000 in
/-- A linear functional of a family with analytic `d1_coord` coordinates is analytic.
Source: `ContinuousLinearMap.analyticAt`, `AnalyticAt.comp`. -/
theorem analyticOnNhd_linear_of_coord {H : Type*} [AddCommGroup H] [Module ℂ H]
    [Module.Finite ℂ H] (f : Base → H) (W : Set Base)
    (hf : AnalyticOnNhd ℂ (fun u ↦ d1_coord H (f u)) W) (ℓ : H →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun u ↦ ℓ (f u)) W := by
  intro x hx
  have h : (fun u ↦ ℓ (f u)) =
      (LinearMap.toContinuousLinearMap (ℓ ∘ₗ (d1_coord H).symm.toLinearMap)) ∘
        (fun u ↦ d1_coord H (f u)) := by
    funext u
    simp
  rw [h]
  exact ((LinearMap.toContinuousLinearMap _).analyticAt _).comp (hf x hx)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **S2 at Top's actual pins, from U4 and the statements of U5a and U5b.** The conclusion is the
`hS2` hypothesis of `G34PlaneFlatSupply.amended_completion_actual_of_S2` verbatim: for every
`limitPeriod` meeting the §2.2 plane equation `VhsPlaneEq`, `limitPeriod − K_u` agrees near `0` on
`V ∩ germ` with a function analytic at `0`. The function is `g u = ofMatL (Y (u / radius))`, with
`Y` the paper-graph coordinate of U5b for U4's frames transported to the paper chart.
Source: `g34_actual_slit_eigen_frames`, `G34PlaneCompletionActual.limitPullback_eq_paperGraph`,
`.printedUntwist_range`, `.range_prod_injective`, `.wtr_toMat_eq_symm`,
`G34PlaneAmendmentJointWitness.paperGraph_disjoint_inl`; G34 v1.5, §8.2, Proposition 8.5. -/
theorem g34_actual_S2_of_units (hU5a : U5aStatement) (hU5b : U5bStatement.{0}) :
    ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells g34UnitGerm
        g34_hscale_unitGerm limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)) := by
  intro limitPeriod hL
  obtain ⟨W, hW, h0, -, σ, -, -, -, τ, hτ, hτW, hτspan⟩ := g34_actual_slit_eigen_frames
  have hU5a' := hU5a W hW h0 τ hτ (hτW 0 h0).1 hτspan
  -- Step 1: transport by a left inverse of `leftEmbed` and the chart.
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
    G34ActualJointMark.jointAppendixCells.leftEmbed
    (LinearMap.ker_eq_bot.mpr (G34FlatPositiveMark.leftEmbed_injective _))
  let ψ := G34ActualJointMark.jointAppendixCells.leftEmbed ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap
  have hψinj : Function.Injective ψ :=
    (G34FlatPositiveMark.leftEmbed_injective _).comp (marked_root_limit_chart true).symm.injective
  let φ := (marked_root_limit_chart true).toLinearMap ∘ₗ π
  let w : Fin 4 → Base → Block × Block := fun i s ↦ φ (τ i s)
  have hmemE : ∀ s ∈ W, ∀ i,
      τ i s ∈ LinearMap.range G34ActualJointMark.jointAppendixCells.leftEmbed := by
    intro s hs i
    rw [G34FlatPositiveMark.leftEmbed_range]
    have h1 : τ i s ∈ Submodule.span ℂ (Set.range fun i ↦ τ i s) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [(hτW s hs).2] at h1
    exact h1.2
  have hψφ : ∀ s ∈ W, ∀ i, ψ (w i s) = τ i s := by
    intro s hs i
    obtain ⟨a, ha⟩ := hmemE s hs i
    show G34ActualJointMark.jointAppendixCells.leftEmbed ((marked_root_limit_chart true).symm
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
    G34ActualPins.slitComparison G34ActualPins.curvePeriodMarks
    G34ActualJointMark.jointAppendixCells G34ActualWinding.g34Winding
    G34ActualWinding.g34Winding_positive (G34PlaneWitnessActual.actual_hdual _ rfl)
    (G34PlaneWitnessActual.actual_hperiod _ _ rfl HEq.rfl)
    (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j)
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
    ⟨analyticOnNhd_linear_of_coord (τ i) W (hτ i)
        (LinearMap.proj (R := ℂ) k ∘ₗ LinearMap.fst ℂ Block Block ∘ₗ φ),
      analyticOnNhd_linear_of_coord (τ i) W (hτ i)
        (LinearMap.proj (R := ℂ) k ∘ₗ LinearMap.snd ℂ Block Block ∘ₗ φ)⟩
  obtain ⟨Y, hY, hYspan⟩ := hU5b w W hW 0 h0 hw hli0 htr0
  let scL : Base →L[ℂ] Base := ((SlitD).radius : ℂ)⁻¹ • ContinuousLinearMap.id ℂ Base
  have hsc : ∀ u : Base, (fun j ↦ u j / ((SlitD).radius : ℂ)) = scL u := by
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
      (G34PlaneCompletionActual.scaled_pos G34ActualPins.slitComparison u hmem.1)
    rw [G34PlaneCompletionActual.printedUntwist_range] at hVu
    have hz : (boundary_cover 17
        (boundary_principalLift ⟨_, g34_hscale_unitGerm u hmem⟩)).val = scL u :=
      (congrArg Subtype.val
        (boundary_cover_principalLift ⟨_, g34_hscale_unitGerm u hmem⟩)).trans (hsc u)
    have hτz := hτspan (boundary_principalLift ⟨_, g34_hscale_unitGerm u hmem⟩)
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Text check by application: amended binders and full rank from U5a and U5b.**
`G34TopAmendedBindersChecks.g34_amended_rank_actual_of_S2` applied to `g34_actual_S2_of_units`,
so Lean checks that the bridge's conclusion is exactly the `hS2` binder. Remaining hypotheses:
`principalPath`, `hCor47`, and the statements of U5a and U5b.
Source: `G34TopAmendedBindersChecks.g34_amended_rank_actual_of_S2`, `g34_actual_S2_of_units`;
G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5. -/
theorem g34_amended_rank_actual_of_units
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (hCor47 : ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (hU5a : U5aStatement) (hU5b : U5bStatement.{0}) :
    ∃ (c : ℚ) (hc : c ≠ 0) (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells c)
      (limitPeriod : Base → Period)
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed (jointRetainedMarkScaled hc)
        (G34JointPeriodScaled.jointPeriodScaled hc hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e ∧
      ∃ t ∈ V ∩ (g34UnitGerm : Set Base),
        Module.finrank ℂ (LinearMap.range
          (fderiv ℂ (G34JointPeriodScaled.jointPeriodScaled hc hcells) t : Base →ₗ[ℂ] Period)) =
          4 ^ 2 :=
  G34TopAmendedBindersChecks.g34_amended_rank_actual_of_S2 principalPath
    (g34_actual_S2_of_units hU5a hU5b) hCor47

end HodgeLean.Foundations.Program.G34Native.G34ActualS2Bridge

#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2Bridge.analyticOnNhd_linear_of_coord
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2Bridge.g34_actual_S2_of_units
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2Bridge.g34_amended_rank_actual_of_units
