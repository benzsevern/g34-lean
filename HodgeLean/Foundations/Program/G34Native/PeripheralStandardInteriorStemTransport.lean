module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelRadialCrossing
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBlockPathRegions
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardSmallPointFixed
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardUpperCircleComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralFixedPathMap
public import HodgeLean.Foundations.Program.G34Native.PeripheralNestedLoopTransport

@[expose] public section

/-! # Transport of the literal interior model stem -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The three-piece interior stem acquires the actual geometric block boundary,
preceded by the same original-base transport loop as every exterior stem. -/
theorem peripheral_standard_interior_stem_transport {n : ℕ} (a b j : Fin (n + 1))
    (hab : a ≤ b) (haj : a ≤ j) (hjb : j ≤ b) :
    let k := ((peripheralStandardBlockApproach a b hab).trans
      (peripheralStandardBlockRadialPath a b hab)).trans (peripheralStandardBlockInnerConnector a b hab j)
    let t := peripheralStandardExteriorBasePath n
    ((((t.trans k).map (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
      (peripheralStandardIntervalTwist n a b).punctured_base.symm
      (peripheral_standard_small_point_fixed n a b j).symm)).Homotopic
      (((peripheralStandardModelOuterLoop n a b).trans
        (peripheralStandardTransportedModelBoundary a b hab)).trans (t.trans k)) := by
  let E := peripheralStandardIntervalTwist n a b
  let f := (⟨E.punctured, E.punctured.continuous⟩ : C(_, _))
  let a₀ := peripheralStandardBlockApproach a b hab
  let p := peripheralStandardBlockRadialPath a b hab
  let b₀ := peripheralStandardBlockInnerConnector a b hab j
  let c := peripheralStandardBlockInnerCircle a b hab
  let k := (a₀.trans p).trans b₀
  let t := peripheralStandardExteriorBasePath n
  let L := (a₀.trans p).trans (c.trans (a₀.trans p).symm)
  have ha : ∀ u, f (a₀ u) = a₀ u := by
    intro u
    apply Subtype.ext
    exact peripheral_standard_block_approach_fixed a b hab u
  have hb : ∀ u, f (b₀ u) = b₀ u := by
    intro u
    apply Subtype.ext
    exact peripheral_standard_block_inner_connector_fixed a b j hab haj hjb u
  have hv := peripheral_standard_exterior_base_punctured_fixed n a b
  have hz := peripheral_standard_small_point_fixed n a b j
  have hx : f (peripheralStandardBlockOuterPoint a b hab) = peripheralStandardBlockOuterPoint a b hab := by
    simpa only [Path.target] using ha 1
  have hy : f (peripheralStandardBlockInnerPoint a b hab) = peripheralStandardBlockInnerPoint a b hab := by
    simpa only [Path.source] using hb 0
  obtain ⟨q, hq, hc⟩ := peripheral_standard_model_radial_crossing a b hab
  have eq : q = (p.map f.continuous).cast hx.symm hy.symm := by
    apply Path.ext
    funext u
    apply Subtype.ext
    exact hq u
  have hc' : (p.trans c).Homotopic ((p.map f.continuous).cast hx.symm hy.symm) := by
    rw [← eq]
    exact hc
  have hk : ((k.map f.continuous).cast hv.symm hz.symm).Homotopic (L.trans k) := by
    change ((((a₀.trans p).trans b₀).map f.continuous).cast hv.symm hz.symm).Homotopic _
    rw [peripheral_map_stem_fixed_sides f hv hx hy hz a₀ p b₀ ha hb]
    exact peripheral_crossing_extended_stem_homotopy a₀ p _ b₀ c hc'
  have htransport := peripheral_standard_model_stem_transport n a b hz k L hk
  have ht : ∀ u, 0 ≤ peripheralStandardHeight n (t u) := by
    intro u
    rw [peripheral_standard_base_connector_height]
    have hu := u.property.1
    positivity
  have hstem := peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
    t (a₀.trans p) ht
    (peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
      a₀ p (peripheral_standard_block_approach_upper a b hab)
      (peripheral_standard_block_radial_upper a b hab))
  have hi := peripheral_standard_model_inner_radius a b hab
  have hinner : (t.trans (L.trans t.symm)).Homotopic
      ((peripheralStandardPath n a.castSucc).trans (peripheralStandardPath n b.succ).symm) :=
    (peripheral_nested_loop_transport t (a₀.trans p) c).trans
      (peripheral_standard_upper_circle_comparison a b hab _ hi.1 hi.2.1 hi.2.2
        (t.trans (a₀.trans p)) hstem)
  have ho := peripheral_standard_model_outer_radius a b hab
  have houter : (peripheralStandardTransportedModelBoundary a b hab).Homotopic
      ((peripheralStandardPath n a.castSucc).trans (peripheralStandardPath n b.succ).symm) :=
    (peripheral_nested_loop_transport t (peripheralStandardBlockApproach a b hab)
      (peripheralStandardGapCircle n a b _ ho.1.le ho.2.1 ho.2.2)).trans
      (peripheral_standard_gap_boundary_comparison a b hab _ ho.1 ho.2.1 ho.2.2)
  exact htransport.trans
    (((Path.Homotopic.refl (peripheralStandardModelOuterLoop n a b)).hcomp
      (hinner.trans houter.symm)).hcomp (Path.Homotopic.refl (t.trans k)))

end HodgeLean.Foundations.Program.G34Native
