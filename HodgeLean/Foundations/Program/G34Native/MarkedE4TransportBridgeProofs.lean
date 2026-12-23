module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometryDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks
import all HodgeLean.Foundations.Program.G34Native.OrientedTentLiftProofs
import all HodgeLean.Foundations.Program.G34Native.RetainedCoverComparisonProofs
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLocalCharts
import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredMeridian

/-! Proper cylinder extension and coordinate lemmas for the E4 supported sweep. -/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz
open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover referenceParameter)
open MarkedReferenceMeridianGeometry (liftedSweep liftedSweep_projects)
open MarkedFullBaseMeridianMotion

local notation "Dref" => centreCover referenceParameter
local notation "S" => GaloisCurveCover.puncturedSurface Dref
local notation "loopAt" j => boundary_loop (fun _ ↦ markedRootPlumbingReference) j

namespace MarkedE4TransportBridgeProofs

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

private theorem joint_fibre_finite (F : TopologicalCoverFamily centreCover)
    (K : Set F.Total) (v : boundary_punctured 17 × OnePoint ℂ) :
    ((fun z : K ↦ (F.projection z.val, F.sphere z.val)) ⁻¹' {v}).Finite := by
  classical
  let k : K → boundary_punctured 17 × OnePoint ℂ :=
    fun z ↦ (F.projection z.val, F.sphere z.val)
  change (k ⁻¹' {v}).Finite
  have hfinite := retainedCover_finiteFiber (centreCover v.1) v.2
  letI := hfinite.to_subtype
  let g (x : k ⁻¹' {v}) : (centreCover v.1).map ⁻¹' {v.2} := by
    have hx : k x.val = v := x.property
    let y : {z : F.Total // F.projection z = v.1} :=
      ⟨x.val.val, congrArg Prod.fst hx⟩
    exact ⟨(F.fibre v.1).symm y, (F.sphere_fibre v.1 _).symm.trans
      ((congrArg F.sphere (congrArg Subtype.val ((F.fibre v.1).apply_symm_apply y))).trans
        (congrArg Prod.snd hx))⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : {z : F.Total // F.projection z = v.1} ↦ z.val)
      ((F.fibre v.1).symm.injective (congrArg Subtype.val hxy))
  letI := Finite.of_injective g hginj
  exact Set.toFinite _

set_option maxHeartbeats 400000 in
public theorem extend_motion_over_path (F : TopologicalCoverFamily centreCover)
    (C₀ : GaloisCurveCover PrintedReflectionGroup 20)
    {b c : boundary_punctured 17} (p : Path b c)
    (J : C(unitInterval × C₀.puncturedSurface, F.Total))
    (s : C(unitInterval × C₀.C, OnePoint ℂ))
    (hproj : ∀ t z, F.projection (J (t, z)) = p t)
    (hs : ∀ t z, F.sphere (J (t, z)) = s (t, z.val)) :
    ∃ M : C(unitInterval × C₀.C, F.Total),
      (∀ (t : unitInterval) (z : C₀.puncturedSurface), M (t, z.val) = J (t, z)) ∧ ∀ t x, F.projection (M (t, x)) = p t := by
  let K := F.projection ⁻¹' Set.range p
  letI : CompactSpace K := isCompact_iff_compactSpace.mp
    (F.proper.isCompact_preimage (isCompact_range p.continuous))
  let J' : C(unitInterval × C₀.puncturedSurface, K) :=
    ⟨fun v ↦ ⟨J v, ⟨v.1, (hproj v.1 v.2).symm⟩⟩, J.continuous.subtype_mk _⟩
  let k : C(K, boundary_punctured 17 × OnePoint ℂ) :=
    ⟨fun z ↦ (F.projection z.val, F.sphere z.val),
      (F.continuous_projection.prodMk F.continuous_sphere).comp continuous_subtype_val⟩
  let f : C(unitInterval × C₀.C, boundary_punctured 17 × OnePoint ℂ) :=
    ⟨fun v ↦ (p v.1, s v), (p.continuous.comp continuous_fst).prodMk s.continuous⟩
  have hJ (t : unitInterval) (z : C₀.puncturedSurface) : k (J' (t, z)) = f (t, z.val) :=
    Prod.ext (hproj t z) (hs t z)
  obtain ⟨hi, hdense, hfinite⟩ := retainedCover_puncturedInclusion C₀
  obtain ⟨A, hA, hbase⟩ := OrientedTentLift.lift_cylinder_extension Subtype.val hi hdense hfinite
    (b4cov_goodPoint (Module.finrank_self ℂ)) J' f k hJ (joint_fibre_finite F K)
  exact ⟨⟨fun v ↦ (A v).val, continuous_subtype_val.comp A.continuous⟩,
    fun t z ↦ congrArg Subtype.val (hA t z), fun t x ↦ congrArg Prod.fst (hbase t x)⟩

set_option maxHeartbeats 400000 in
private theorem supported_sweep_sphere (j : Fin 17) (t : unitInterval)
    (z : (Dref).puncturedBase) :
    ((referenceSweep j).val.1 (t, z)).val.2 =
      supportedMotion (centre j) (radii j) (markedRootPlumbingExponent j) t z.val := rfl

private theorem reference_radii_order (j : Fin 17) : (radii j).1 < (radii j).2 :=
  (powered_meridian_supported_motion_tracks (centre j)
    (MarkedFullBaseChart.position referenceParameter) (moving j) (stationary j)
    (moving_nonempty j) (stationary_nonempty j) (reference_gap j)
    (markedRootPlumbingExponent j) 0).1

set_option maxHeartbeats 400000 in
public theorem lifted_coordinates (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (t : unitInterval) (z : S) :
    (F.projection (liftedSweep F hF j (t, z)).val,
      F.sphere (liftedSweep F hF j (t, z)).val) =
        ((referenceSweep j).val.1 (t, (Dref).puncturedMap z)).val :=
  liftedSweep_projects F hF j t z

set_option maxHeartbeats 400000 in
private theorem fill_projected_sweep (F : TopologicalCoverFamily centreCover)
    (C₀ : GaloisCurveCover PrintedReflectionGroup 20)
    {b : boundary_punctured 17} (q : Path b b)
    (L : C(unitInterval × C₀.puncturedSurface,
      {z : F.Total // F.sphere z ∈ (centreCover (F.projection z)).puncturedBase}))
    (k : unitInterval × C₀.puncturedBase → boundary_punctured 17 × OnePoint ℂ)
    (u : C(unitInterval × OnePoint ℂ, OnePoint ℂ))
    (hL : ∀ t z, (F.projection (L (t, z)).val, F.sphere (L (t, z)).val) =
      k (t, C₀.puncturedMap z))
    (hk : ∃ p : Path b b, p.Homotopic q ∧ ∀ t v, (k (t, v)).1 = p t)
    (hu : ∀ t v, (k (t, v)).2 = u (t, v.val)) :
    ∃ (p : Path b b) (M : C(unitInterval × C₀.C, F.Total)),
      p.Homotopic q ∧ (∀ t x, F.projection (M (t, x)) = p t) ∧
        ∀ (t : unitInterval) (z : C₀.puncturedSurface), M (t, z.val) = (L (t, z)).val := by
  obtain ⟨p, hp, hpath⟩ := hk
  let J : C(unitInterval × C₀.puncturedSurface, F.Total) :=
    ⟨fun v ↦ (L v).val, continuous_subtype_val.comp L.continuous⟩
  let s : C(unitInterval × C₀.C, OnePoint ℂ) :=
    u.comp ⟨fun v ↦ (v.1, C₀.map v.2),
      continuous_fst.prodMk (C₀.holomorphic_map.continuous.comp continuous_snd)⟩
  have hproj (t : unitInterval) (z : C₀.puncturedSurface) :
      F.projection (J (t, z)) = p t :=
    (congrArg Prod.fst (hL t z)).trans (hpath t (C₀.puncturedMap z))
  have hs (t : unitInterval) (z : C₀.puncturedSurface) :
      F.sphere (J (t, z)) = s (t, z.val) :=
    (congrArg Prod.snd (hL t z)).trans (hu t (C₀.puncturedMap z))
  obtain ⟨M, hM, hbase⟩ := extend_motion_over_path F C₀ p J s hproj hs
  exact ⟨p, M, hp, hbase, hM⟩

set_option maxHeartbeats 400000 in
private theorem sweep_representative (j : Fin 17) :
    ∃ p : Path referenceParameter referenceParameter, p.Homotopic (loopAt j) ∧
      ∀ (t : unitInterval) (v : (Dref).puncturedBase), ((referenceSweep j).val.1 (t, v)).val.1 = p t := by
  obtain ⟨p, hp, hpath, _⟩ := c42_actual_powered_sweep_path j
  exact ⟨p, hp, hpath⟩

set_option maxHeartbeats 400000 in
public theorem filled_lift_aux (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :
    ∃ (p : Path referenceParameter referenceParameter) (M : C(unitInterval × (Dref).C, F.Total)),
      p.Homotopic (loopAt j) ∧ (∀ t x, F.projection (M (t, x)) = p t) ∧
        ∀ (t : unitInterval) (z : S), M (t, z.val) = (liftedSweep F hF j (t, z)).val :=
  fill_projected_sweep F Dref (loopAt j) (liftedSweep F hF j)
    (fun v ↦ ((referenceSweep j).val.1 v).val)
    ⟨fun v ↦ supportedMotion (centre j) (radii j) (markedRootPlumbingExponent j) v.1 v.2,
      jointContinuous (centre j) (radii j) (markedRootPlumbingExponent j) (reference_radii_order j)⟩
    (lifted_coordinates F hF j) (sweep_representative j) (supported_sweep_sphere j)

#print axioms filled_lift_aux

end MarkedE4TransportBridgeProofs

end HodgeLean.Foundations.Program.G34Native
