module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBoundaryConnectors
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBoundaryApproachRegion
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardCutSliceRegions
public import HodgeLean.Foundations.Program.G34Native.PeripheralCircleSliceRegions
public import HodgeLean.Foundations.Program.G34Native.PeripheralPathTripleSlices
public import HodgeLean.Foundations.Program.G34Native.PeripheralPathTwoSlices
public import HodgeLean.Foundations.Program.G34Native.PeripheralBoundaryBigon

@[expose] public section

/-! # The geometric block-circle comparison in the full punctured sphere -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every positive circle in the gap, approached above the real punctures, gives
the literal two-cut boundary for the block. No exterior puncture is removed.
Source: Hatcher, Algebraic Topology, §1.1–1.2, path homotopies and cancellation. -/
theorem peripheral_standard_gap_boundary_comparison {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (r : ℝ) (hr : 0 < r)
    (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    let Q := (peripheralStandardExteriorBasePath n).trans
      (peripheralStandardModelApproach n a b r hr hin hout)
    (Q.trans ((peripheralStandardGapCircle n a b r hr.le hin hout).trans Q.symm)).Homotopic
      ((peripheralStandardPath n a.castSucc).trans (peripheralStandardPath n b.succ).symm) := by
  let pL := peripheralStandardPath n a.castSucc
  let pR := peripheralStandardPath n b.succ
  let c := peripheralStandardGapCircle n a b r hr.le hin hout
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let first : unitInterval := ⟨1 / 4, by norm_num⟩
  let last : unitInterval := ⟨3 / 4, by norm_num⟩
  let α := (peripheralPathSlice pL 0 half).cast pL.source.symm rfl
  let β := (peripheralPathSlice pL half 1).cast rfl pL.target.symm
  let γ := (peripheralPathSlice pR 0 half).cast pR.source.symm rfl
  let δ := (peripheralPathSlice pR half 1).cast rfl pR.target.symm
  let left := peripheralStandardBoundaryLeftConnector a b hab r hr hin hout
  let right := peripheralStandardBoundaryRightConnector a b hab r hr hin hout
  let Q := (peripheralStandardExteriorBasePath n).trans
    (peripheralStandardModelApproach n a b r hr hin hout)
  let U := (peripheralPathSlice c 0 first).cast c.source.symm rfl
  let V := peripheralPathSlice c first last
  let W := (peripheralPathSlice c last 1).cast rfl c.target.symm
  have hα : ∀ t, 0 ≤ peripheralStandardHeight n (α t) :=
    (peripheral_standard_cut_slice_regions n a.castSucc).1
  have hβ : ∀ t, peripheralStandardHeight n (β t) ≤ 0 :=
    (peripheral_standard_cut_slice_regions n a.castSucc).2
  have hγ : ∀ t, 0 ≤ peripheralStandardHeight n (γ t) :=
    (peripheral_standard_cut_slice_regions n b.succ).1
  have hδ : ∀ t, peripheralStandardHeight n (δ t) ≤ 0 :=
    (peripheral_standard_cut_slice_regions n b.succ).2
  have hq : ∀ t, 0 ≤ peripheralStandardHeight n (Q t) :=
    peripheral_standard_boundary_approach_upper n a b r hr hin hout
  have hc := peripheral_circle_slice_regions c (peripheralStandardHeight n) r hr.le
    (peripheral_standard_circle_height n a b r hr.le hin hout)
  have hU : ∀ t, 0 ≤ peripheralStandardHeight n (U t) := hc.1
  have hV : ∀ t, peripheralStandardHeight n (V t) ≤ 0 := hc.2.1
  have hW : ∀ t, 0 ≤ peripheralStandardHeight n (W t) := hc.2.2
  obtain ⟨hl, hrt⟩ := peripheral_standard_boundary_connector_heights a b hab r hr hin hout
  have hleft : (α.trans left).Homotopic (Q.trans U) := by
    apply peripheral_standard_height_paths_homotopic _ _ 1 (by norm_num)
    · intro t
      simpa only [one_mul] using
        peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
          α left hα (fun u => (hl u).ge) t
    · intro t
      simpa only [one_mul] using
        peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
          Q U hq hU t
  have hright : (γ.trans right).Homotopic (Q.trans W.symm) := by
    apply peripheral_standard_height_paths_homotopic _ _ 1 (by norm_num)
    · intro t
      simpa only [one_mul] using
        peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
          γ right hγ (fun u => (hrt u).ge) t
    · intro t
      simpa only [one_mul] using
        peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
          Q W.symm hq (fun u => hW (unitInterval.symm u)) t
  have hlower : (((left.symm.trans β).trans δ.symm).trans right).Homotopic V := by
    apply peripheral_standard_height_paths_homotopic _ _ (-1) (by norm_num)
    · intro t
      simpa only [neg_one_mul, neg_nonneg] using
        peripheral_path_region_trans (fun z => peripheralStandardHeight n z ≤ 0)
          ((left.symm.trans β).trans δ.symm) right
          (peripheral_path_region_trans (fun z => peripheralStandardHeight n z ≤ 0)
            (left.symm.trans β) δ.symm
            (peripheral_path_region_trans (fun z => peripheralStandardHeight n z ≤ 0)
              left.symm β (fun u => (hl (unitInterval.symm u)).le) hβ)
            (fun u => hδ (unitInterval.symm u)))
          (fun u => (hrt u).le) t
    · intro t
      simpa only [neg_one_mul, neg_nonneg] using hV t
  have hbigon := peripheral_boundary_bigon α β γ δ left right Q U V W hleft hlower hright
  have hcircle : (U.trans (V.trans W)).Homotopic c :=
    peripheral_path_three_slices c first last
  have hsource : (Q.trans ((U.trans (V.trans W)).trans Q.symm)).Homotopic
      (Q.trans (c.trans Q.symm)) :=
    (Path.Homotopic.refl Q).hcomp (hcircle.hcomp (Path.Homotopic.refl Q.symm))
  have htarget : ((α.trans β).trans (γ.trans δ).symm).Homotopic (pL.trans pR.symm) :=
    (peripheral_path_two_slices pL half).hcomp (peripheral_path_two_slices pR half).symm₂
  exact hsource.symm.trans (hbigon.trans htarget)

end HodgeLean.Foundations.Program.G34Native
