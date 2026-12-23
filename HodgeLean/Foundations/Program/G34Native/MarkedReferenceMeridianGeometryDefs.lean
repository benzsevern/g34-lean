module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianEndpointDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransportDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiBasisCyclesDefs
public import Mathlib.Topology.Homotopy.Lifting

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotionChecks

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

open MarkedFullBaseGlobalSheet (centreCover referenceParameter includeCentre)
open MarkedFullBaseDescent (Configuration)
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)

local notation "S" => GaloisCurveCover.puncturedSurface (centreCover referenceParameter)
local notation "Cref" => GaloisCurveCover.C (centreCover referenceParameter)

open MarkedFullBaseMeridianMotion (referenceSweep)

/-- Include the punctured reference fibre in the punctured total space.
Source: `TopologicalCoverFamily.fibre` and `TopologicalCoverFamily.sphere_fibre`. -/
def start (F : TopologicalCoverFamily centreCover) :
    C(S, {z : F.Total // F.sphere z ∈ (centreCover (F.projection z)).puncturedBase}) :=
  let member (z : S) :
      F.sphere (F.fibre referenceParameter z.val).val ∈
        (centreCover (F.projection (F.fibre referenceParameter z.val).val)).puncturedBase := by
    rw [(F.fibre referenceParameter z.val).property, F.sphere_fibre]
    exact z.property
  ⟨fun z ↦ ⟨(F.fibre referenceParameter z.val).val, member z⟩,
    (continuous_subtype_val.comp ((F.fibre referenceParameter).continuous.comp
      continuous_subtype_val)).subtype_mk member⟩

example (F : TopologicalCoverFamily centreCover) (z : S) :
    (start F z).val = (F.fibre referenceParameter z.val).val := rfl

/-- Lift the supported sweep with the initial sheet specified at each reference point.
Source: Mathlib `IsCoveringMap.liftHomotopy` and `coverConfiguration_chart_path_lift`. -/
def liftedSweep (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :
    C(unitInterval × S,
      {z : F.Total // F.sphere z ∈ (centreCover (F.projection z)).puncturedBase}) := by
  let C := centreCover referenceParameter
  let member (x : Configuration) : x.val.2 ∈ (centreCover x.val.1).puncturedBase := by
    change x.val.2 ∉ Set.range (centreCover x.val.1).branch
    rw [MarkedFullBaseGlobalSheet.centre_branch]
    exact x.property
  let toPunctured : C(Configuration, PuncturedCoverConfiguration centreCover) :=
    ⟨fun x ↦ ⟨x.val, member x⟩, continuous_subtype_val.subtype_mk member⟩
  let A : C(unitInterval × S, PuncturedCoverConfiguration centreCover) :=
    toPunctured.comp ((referenceSweep j).val.1.comp
      ((ContinuousMap.id _).prodMap ⟨C.puncturedMap,
        C.puncturedMap_isQuotientCoveringMap.isCoveringMap.continuous⟩))
  have hA (z : S) : A (0, z) = puncturedConfigurationMap F (start F z) := by
    change toPunctured ((referenceSweep j).val.1 (0, C.puncturedMap z)) = _
    rw [(referenceSweep j).property.1]
    apply Subtype.ext
    exact (Prod.ext (F.fibre referenceParameter z.val).property
      (F.sphere_fibre referenceParameter z.val)).symm
  exact hF.liftHomotopy A (start F) hA

/-- The lift starts on the prescribed sheet.
Source: Mathlib `IsCoveringMap.liftHomotopy_zero`. -/
theorem liftedSweep_zero (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (z : S) :
    liftedSweep F hF j (0, z) = start F z := by
  unfold liftedSweep
  exact hF.liftHomotopy_zero _ _ _ z

/-- The covering projection of the lift is the supported sweep of the base point.
Source: Mathlib `IsCoveringMap.liftHomotopy_lifts`. -/
theorem liftedSweep_projects (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17)
    (t : unitInterval) (z : S) :
    (puncturedConfigurationMap F (liftedSweep F hF j (t, z))).val =
      ((referenceSweep j).val.1 (t, (centreCover referenceParameter).puncturedMap z)).val := by
  unfold liftedSweep
  rewrite [← Function.comp_apply (f := puncturedConfigurationMap F), hF.liftHomotopy_lifts]
  rfl

example (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) (z : S) :
    (liftedSweep F hF j (0, z)).val = (F.fibre referenceParameter z.val).val :=
  congrArg Subtype.val (liftedSweep_zero F hF j z)

/-- Compact fibre map, specified on the punctured locus by the lifted endpoint.
Source: `liftedSweep` and `compact_cover_extend_over_motion`. -/
abbrev CompactLift (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17) :=
  {E : Cref ≃ₜ Cref //
    (∀ z : S, (F.fibre referenceParameter (E z.val)).val = (liftedSweep F hF j (1, z)).val) ∧
    (∀ x, (centreCover referenceParameter).map (E x) =
      (referenceSweep j).val.2 ((centreCover referenceParameter).map x)) ∧
    ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x}

example (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F)) (j : Fin 17)
    (E : CompactLift F hF j) (z : S) :
    (F.fibre referenceParameter (E.val z.val)).val = (liftedSweep F hF j (1, z)).val :=
  E.property.1 z

open MarkedReferencePrymEndpoint (boundaryAnchor index)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)

/-- Read the inverse compact endpoint on the literal anchor cover for contragredient transport.
Source: `MarkedReferencePrymEndpoint.centre_eq` and `b2b_dualTransport_apply`. -/
def atAnchor (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    {F : TopologicalCoverFamily centreCover} {hF : IsCoveringMap (puncturedConfigurationMap F)}
    {j : Fin 17} (E : CompactLift F hF j) :
    {e : C(index D).C ≃ₜ C(index D).C //
      ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x} := by
  have hc : centreCover referenceParameter = C(index D) :=
    href ▸ MarkedReferencePrymEndpoint.centre_eq D hr
  have hinv (g : PrintedReflectionGroup) (x : Cref) :
      E.val.symm (g • x) = g • E.val.symm x := by
    apply E.val.injective
    rw [E.val.apply_symm_apply, E.property.2.2, E.val.apply_symm_apply]
  exact hc ▸ (⟨E.val.symm, hinv⟩ :
    {e : Cref ≃ₜ Cref // ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x})

example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover) (hF : IsCoveringMap (puncturedConfigurationMap F))
    (j : Fin 17) (E : CompactLift F hF j) (g : PrintedReflectionGroup) (x : C(index D).C) :
    (atAnchor D hr href E).val (g • x) = g • (atAnchor D hr href E).val x :=
  (atAnchor D hr href E).property g x

/-- Add the signed parameter increment for the six first returns of a powered meridian.
Source: `printedIntervalCycleParameterIncrement`, `markedRootPlumbingExponent` and
`powered_meridian_endpoint_interval_word`, with the inverse interval word. -/
def meridianParameters (j : Fin 17) (i : Fin 4 ⊕ Fin 4) : Fin 20 → Fin 6 → ParabolicK :=
  parabolicParameters (printedParabolicLambda i) -
    (markedRootPlumbingCenterOrder : ParabolicK) • printedIntervalCycleParameterIncrement j i

example (j : Fin 17) (i : Fin 4 ⊕ Fin 4) :
    meridianParameters j i - parabolicParameters (printedParabolicLambda i) =
      -((markedRootPlumbingCenterOrder : ParabolicK) • printedIntervalCycleParameterIncrement j i) :=
  by rw [meridianParameters, sub_sub_cancel_left]

#print axioms referenceSweep
#print axioms liftedSweep
#print axioms liftedSweep_zero
#print axioms liftedSweep_projects
#print axioms atAnchor
#print axioms meridianParameters

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
