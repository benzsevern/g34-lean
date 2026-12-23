module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualSlitEigenFrames
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualJointMark
public import HodgeLean.Foundations.Program.G34Native.Assembly.FlatPositiveMark
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentCompletionActual
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalMonodromy
import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliers
import HodgeLean.Foundations.Program.LimitMixedHodge

@[expose] public section

/-!
# Frame origin at any slit pin (unit G5e): proof

The `_aux` body of `G34FrameOriginGeo.frame_origin_eq_limit_of_nilpotent`. It is the body of the
U5a theorem `g34_s2_frame_origin_eq_limit` (`ActualSlitFrameOrigin.lean:78-168`) with the slit pin
made a parameter `P`, the curve pin `c` and the cells pin `p` made parameters (in place of the joint
appendix cells at the old pin), and the unipotence input `hT` made a binder (in place of unit U1).
The public wrapper is in `FrameOriginGeo`.
-/

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Papers.G34.G34FrameOriginGeo

set_option hygiene false in
local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData P.data
set_option hygiene false in
set_option quotPrecheck false in
local notation "zRef" => (fun _ : Fin 17 ↦ (SlitD).reference)
set_option hygiene false in
local notation "bRef" => (boundary_cover 17 zRef)
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option hygiene false in
local notation "limitPlane" => e1_limitHodge (marked_diagonal_variation SlitD)
  (MarkedDiagonalIntegralDataOf.reference SlitD) 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Body of `frame_origin_eq_limit_of_nilpotent`. -/
theorem frame_origin_eq_limit_of_nilpotent_aux (P : G34SlitComparisonPin)
    (c : G34CurvePeriodMarkPin P) (p : G34PhiAppendixCellPin P c)
    (hT : ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1))
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (h0 : (0 : Fin 17 → ℂ) ∈ W)
    (τ : Fin 4 → (Fin 17 → ℂ) → (SlitD).variation.L.cFiber bRef)
    (hτ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W)
    (hli : LinearIndependent ℂ (fun i ↦ τ i 0))
    (hspan : ∀ z, (boundary_cover 17 z).val ∈ W →
      Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
        boundary_untwisted (SlitD).variation zRef z 1 ⊓
          Module.End.eigenspace (marked_diagonal_operator SlitD) root) :
    Submodule.span ℂ (Set.range fun i ↦ τ i 0) =
      p.limitPullback.map p.leftEmbed := by
  classical
  -- the diagonal ray (copied from `origin_of_continuous`, without the radius factor)
  let m : ℝ → ℝ := fun s ↦ max s 1
  have hm (s : ℝ) : 0 < m s := lt_of_lt_of_le one_pos (le_max_right s 1)
  let ray : ℝ → ℍ := fun s ↦ ⟨(m s : ℂ) * Complex.I, by simpa using hm s⟩
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono (fun s ↦ le_max_left s 1) tendsto_id
  have hray : Tendsto ray atTop UpperHalfPlane.atImInfty := by
    refine tendsto_comap_iff.mpr ?_
    refine tendsto_atTop_mono (fun s ↦ ?_) hmt
    change m s ≤ ((m s : ℂ) * Complex.I).im
    simp
  let x : ℝ → ℝ := fun s ↦ Real.exp (-(2 * Real.pi * m s))
  have hq (s : ℝ) : ((e1_cover (ray s) : e1_punctured) : ℂ) = (x s : ℂ) := by
    change Function.Periodic.qParam 1 ((m s : ℂ) * Complex.I) = _
    rw [Function.Periodic.qParam, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (m s : ℂ)) * Complex.I_sq
  have hx0 : Tendsto x atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmt.const_mul_atTop (by positivity))
  let pt : ℝ → (Fin 17 → ℂ) := fun s ↦ (boundary_cover 17 (fun _ ↦ ray s)).val
  have hpt : Tendsto pt atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    have hfun : (fun s ↦ pt s j) = fun s ↦ ((x s : ℝ) : ℂ) := funext fun s ↦ hq s
    have h := (Complex.continuous_ofReal.tendsto 0).comp hx0
    rw [hfun]
    simpa [Function.comp_def] using h
  have hptW : ∀ᶠ s in atTop, pt s ∈ W := hpt.eventually (hW.mem_nhds h0)
  -- the untwisted plane along the ray is the diagonal one, which tends to `limitPlane`
  have huntw (s : ℝ) :
      boundary_untwisted (SlitD).variation zRef (fun _ ↦ ray s) 1 =
        e1_untwisted (marked_diagonal_variation SlitD) (SlitD).reference (ray s) 1 :=
    boundary_diagonal_untwisted (SlitD).variation (SlitD).weight_one (SlitD).effective
      (SlitD).reference (ray s) hT 1
  obtain ⟨hw, heff, hlat⟩ := marked_diagonal_integral_vhs SlitD
  have hT1 : e1_SubspaceTendsto
      (fun s ↦ e1_untwisted (marked_diagonal_variation SlitD) (SlitD).reference (ray s) 1) atTop
      (limitPlane) := by
    obtain ⟨r, σ, σlim, hli', hsp, hev, ht⟩ :=
      e1_limitHodge_tendsto_weightOne (marked_diagonal_variation SlitD) (SlitD).reference hw heff
        hlat 1
    exact ⟨r, fun i s ↦ σ i (ray s), σlim, hli', hsp, hray.eventually hev, fun i ↦ (ht i).comp hray⟩
  -- the frames along the ray lie in the plane and converge to the frame at `0`
  have hmemRay (i : Fin 4) : ∀ᶠ s in atTop, τ i (pt s) ∈
      boundary_untwisted (SlitD).variation zRef (fun _ ↦ ray s) 1 ⊓
        Module.End.eigenspace (marked_diagonal_operator SlitD) root := by
    filter_upwards [hptW] with s hs
    rw [← hspan (fun _ ↦ ray s) hs]
    exact Submodule.subset_span ⟨i, rfl⟩
  have htend (i : Fin 4) : Tendsto (fun s ↦ d1_coord _ (τ i (pt s))) atTop
      (𝓝 (d1_coord _ (τ i 0))) :=
    (hτ i 0 h0).continuousAt.tendsto.comp hpt
  have hlim (i : Fin 4) : τ i 0 ∈ limitPlane := by
    refine G34PlaneCompletionActual.mem_of_subspaceTendsto hT1 (fun s ↦ τ i (pt s)) (τ i 0) ?_
      (htend i)
    filter_upwards [hmemRay i] with s hs
    rw [← huntw s]
    exact hs.1
  have hE (i : Fin 4) : τ i 0 ∈ Module.End.eigenspace (marked_diagonal_operator SlitD) root := by
    let K := (Module.End.eigenspace (marked_diagonal_operator SlitD) root).map
      (d1_coord ((SlitD).variation.L.cFiber bRef)).toLinearMap
    have hK := K.closed_of_finiteDimensional
    have hmem : d1_coord ((SlitD).variation.L.cFiber bRef) (τ i 0) ∈ K := by
      refine hK.mem_of_tendsto (htend i) ?_
      filter_upwards [hmemRay i] with s hs
      exact ⟨_, hs.2, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := hmem
    rwa [(d1_coord ((SlitD).variation.L.cFiber bRef)).injective hyeq] at hy
  -- inclusion, then equal ranks
  have hle : Submodule.span ℂ (Set.range fun i ↦ τ i 0) ≤
      p.limitPullback.map
        p.leftEmbed := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [G34PhiAppendixCellPin.limitPullback, Submodule.map_comap_eq,
      G34FlatPositiveMark.leftEmbed_range]
    exact ⟨hE i, hlim i⟩
  have hrank : Module.finrank ℂ p.limitPullback = 4 :=
    G34PlaneCompletionActual.selected_limit_rank_copy P p.leftMark hT
  let emap := Submodule.equivMapOfInjective _
    (G34FlatPositiveMark.leftEmbed_injective p)
    p.limitPullback
  -- the two sides live in the slit and the diagonal fibre, which agree only up to unfolding, so
  -- the finiteness instance and the rank identity are passed by `exact` (defeq), not by search
  have hfd : FiniteDimensional ℂ ↥(p.limitPullback.map
      p.leftEmbed) :=
    LinearEquiv.finiteDimensional emap
  refine @Submodule.eq_of_le_of_finrank_eq ℂ _ _ _ _ _ _ hfd hle ?_
  rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact hrank.symm.trans emap.finrank_eq

end HodgeLean.Papers.G34.G34FrameOriginGeo
