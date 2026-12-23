module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlitDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingUnipotence
public import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsDefs
public import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyCertificate
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped UpperHalfPlane Matrix TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedPhiPoweredTransportSplit

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)

/-- Read integral data over the restricted unit slit as integral data over the
powered root plumbing chart: the restricted chart lies in the powered chart and
`MarkedPrintedUnitSlit.select` is `markedRootPlumbingSelector` on it, so every
field is kept and only the chart membership is weakened.
Source: `MarkedPrintedUnitSlit.chart` and `MarkedPrintedUnitSlit.select`. -/
def rootData
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select) :
    Data where
  radius := D.radius
  radius_pos := D.radius_pos
  chart_mem b hb := ⟨(D.chart_mem b hb).1.1, (D.chart_mem b hb).2⟩
  variation := D.variation
  weight_one := D.weight_one
  effective := D.effective
  lattice := D.lattice
  lattice_fg := D.lattice_fg
  lattice_span := D.lattice_span
  lattice_flat := D.lattice_flat
  compare := D.compare
  compare_filtration := D.compare_filtration
  compare_polarization := D.compare_polarization
  compare_integral := D.compare_integral
  reference := D.reference
  reference_pos := D.reference_pos

example
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select) :
    (rootData D).variation = D.variation ∧ (rootData D).reference = D.reference ∧
      (rootData D).radius = D.radius :=
  ⟨rfl, rfl, rfl⟩

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedFullBaseGlobalSheet (referenceParameter)
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)
local notation "I" => (Fin 4 ⊕ Fin 4)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))
local notation "appendixCoordinates" => markedReferencePrymRationalCoordinates

set_option maxHeartbeats 400000 in
/-- The assembled data sit at the reference parameter: its reference point is
`markedRootPlumbingReference` by the existence statement of the assembly.
Source: `marked_relative_prym_integral_data` (`D.reference = reference`) and
`MarkedFullBasePrymTransport.integralData`. -/
theorem integralData_anchor
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks))
    (hF : ∀ b hb, ((b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))))
    (hQ : ∀ b hb x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((PrintedPrym).fiber k).X) ((PrintedPrym).nondegenerate k)
          (compare x) (compare y)) :
    boundaryAnchor (rootData (integralData hcover hmono walks h hF hQ).val) =
      referenceParameter := by
  have href : (integralData hcover hmono walks h hF hQ).val.reference =
      markedRootPlumbingReference :=
    ((integralAssembly hcover hmono walks h).choose_spec.2 hF hQ).choose_spec.2.1
  change boundary_cover 17 (fun _ ↦ (integralData hcover hmono walks h hF hQ).val.reference) =
    boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)
  rw [href]

example
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (href : D.reference = markedRootPlumbingReference) :
    boundaryAnchor (rootData D) = referenceParameter := by
  change boundary_cover 17 (fun _ ↦ D.reference) =
    boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)
  rw [href]

open HodgeLean.Foundations.Library.Hurwitz in
open MarkedReferencePrymEndpoint (comparison index) in
open MarkedReferencePrymMotion (factorMark transport) in
open MarkedReferenceMeridianGeometry (CompactLift atAnchor) in
set_option maxHeartbeats 400000 in
/-- Route meridian transport through the rational frame of
`markedReferenceAppendixCellFamily`. The cocycle pullback in `hbraid` and the
matrix in `hlocal` refer to the same frame and the same representation `R`.
Together with the period lattice comparison they give the increment `-6 N_j`
in the marking induced by those coordinates.
Source: G34, *Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3)* v1.5 §8.1,
Lemmas 8.1–8.2 and Appendix A (checked against source).
The Lean route uses `MarkedReferencePrymMeridian.marked_reference_prym_meridian_of_comparison`
and `MarkedReferenceMeridianGeometry.meridian_character_flat_of_periods`. -/
theorem route_rational_action
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (hm : MarkedReferencePrymEndpoint.MatchingMonodromy (rootData D))
    (hr : (rootData D).radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData D) = referenceParameter)
    (F : TopologicalCoverFamily MarkedFullBaseGlobalSheet.centreCover)
    (hP : IsCoveringMap (puncturedConfigurationMap F))
    (R : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK)
    (hbraid : ∀ (j : Fin 17) (E : CompactLift F hP j) y,
      appendixCoordinates (comparison (rootData D) hm
        (transport (a := index (rootData D)) (b := index (rootData D))
          (atAnchor (rootData D) hr href E).val (atAnchor (rootData D) hr href E).property y)) =
        Matrix.toLin' (R (markedPhiReferenceTorusBraid (fun _ ↦ (rootData D).reference)
          markedRootPlumbingExponent false (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootData D).reference) j))))⁻¹)
          (appendixCoordinates (comparison (rootData D) hm y)))
    (hlocal : ∀ j, R (markedPhiReferenceTorusBraid (fun _ ↦ (rootData D).reference)
          markedRootPlumbingExponent false (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootData D).reference) j))))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (m : H.fiber (boundaryAnchor (rootData D)) ≃+
      (GeometricPrymFamily.factor markedPrintedGeometricPrymFamily (index (rootData D))).lattice
        (GeometricPrymFamily.cover markedPrintedGeometricPrymFamily (index (rootData D))))
    (e : (rootData D).variation.L.fiber (boundaryAnchor (rootData D)) ≃ₗ[ℚ]
      b2b_dual (H.fiber (boundaryAnchor (rootData D))))
    (hdual : ∀ j x, e (boundary_monodromy (rootData D).variation
        (fun _ ↦ (rootData D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootData D).reference) j)))) (e x))
    (heval : ∀ x l, CurveFactorData.h1
        (GeometricPrymFamily.cover markedPrintedGeometricPrymFamily (index (rootData D)))
        (GeometricPrymFamily.factor markedPrintedGeometricPrymFamily (index (rootData D)))
        ((rootData D).compare (boundaryAnchor (rootData D)) (rootData D).reference_pos x) (m l) =
      e x l)
    (hperiod : ∀ (j : Fin 17) (E : CompactLift F hP j) l,
      factorMark (a := index (rootData D)) (b := index (rootData D))
        (atAnchor (rootData D) hr href E).val (atAnchor (rootData D) hr href E).property (m l) =
      m ((H.transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootData D).reference) j))))).symm l))
    (j : Fin 17) (x : D.variation.L.fiber (boundary_cover 17 (fun _ ↦ D.reference))) :
    MarkedReferencePrymMeridian.marking (rootData D) hm
        (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) =
      MarkedReferencePrymMeridian.marking (rootData D) hm x +
        ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (MarkedReferencePrymMeridian.marking (rootData D) hm x) := by
  obtain ⟨Ej⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep F hP j
  have hmeridian := MarkedReferencePrymMeridian.marked_reference_prym_meridian_of_comparison
    (rootData D) hm markedRootPlumbingExponent false R j
    (atAnchor (rootData D) hr href Ej).val (atAnchor (rootData D) hr href Ej).property
    (MarkedReferenceMeridianGeometry.meridian_character_flat_of_periods (rootData D) j
      (atAnchor (rootData D) hr href Ej).val (atAnchor (rootData D) hr href Ej).property
      H m e (hdual j) heval (hperiod j Ej))
    (hbraid j Ej) x
  refine hmeridian.trans ?_
  rw [hlocal j]
  simp only [map_add, Matrix.toLin'_one, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Int.cast_neg, Int.cast_natCast]

open MarkedReferencePrymEndpoint (comparison index) in
open MarkedReferencePrymMeridian (marking) in
open MarkedReferencePrymMotion (factorMark transport) in
open MarkedReferenceMeridianGeometry (CompactLift atAnchor) in
open HodgeLean.Foundations.Library.Hurwitz in
set_option maxHeartbeats 400000 in
/-- Assemble powered reference transport in the frame of
`markedReferenceAppendixCellFamily`. The existence premise `hbraidEx` and the
local-value implication `hlocalOf` use the same rational coordinates, inverse
braid and `false` orientation. The rational-action premise of `hcomplex` uses
`MarkedReferencePrymMeridian.marking`, which uses these coordinates after the
based comparison. The complex eigensummand intertwiner is supplied by `hcomplex`.
Source: G34, *Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3)* v1.5 §8.1,
Lemmas 8.1–8.2 and Appendix A (checked against source).
The Lean assembly uses `route_rational_action` and
`marked_plumbing_monodromy_sq_zero_of_rational_comparison`. -/
theorem assemble
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData D) = referenceParameter)
    (F : TopologicalCoverFamily MarkedFullBaseGlobalSheet.centreCover)
    (hP : IsCoveringMap (puncturedConfigurationMap F))
    (hbraidEx :
          let D := rootData D
          let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
          let hr : D.radius = markedRootPlumbingRadius := hr
          let href := href
          let β := markedPhiReferenceTorusBraid (fun _ ↦ D.reference) markedRootPlumbingExponent false
          let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
          ∃ R : Braid →* Matrix I I ParabolicK, ∀ (j : Fin 17)
              (E : CompactLift (F) hP j) y,
            appendixCoordinates (comparison D hm (transport (a := index D) (b := index D)
              (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
              Matrix.toLin' (R (β (loop j))⁻¹) (appendixCoordinates (comparison D hm y)))
    (hlocalOf :
          let D := rootData D
          let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
          let hr : D.radius = markedRootPlumbingRadius := hr
          let href := href
          let β := markedPhiReferenceTorusBraid (fun _ ↦ D.reference) markedRootPlumbingExponent false
          let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
          ∀ R : Braid →* Matrix I I ParabolicK,
            (∀ (j : Fin 17) (E : CompactLift (F) hP j) y,
              appendixCoordinates (comparison D hm (transport (a := index D) (b := index D)
                (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
                Matrix.toLin' (R (β (loop j))⁻¹) (appendixCoordinates (comparison D hm y))) →
            ∀ j, R (β (loop j))⁻¹ =
              1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (hlat :
          let D := rootData D
          let hr : D.radius = markedRootPlumbingRadius := hr
          let href := href
          let vhs := fun j : Fin 17 ↦ boundary_monodromy D.variation (fun _ ↦ D.reference) j
          let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
          ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
            (m : H.fiber (boundaryAnchor D) ≃+
              (GeometricPrymFamily.factor Geo (index D)).lattice (C(index D)))
            (e : D.variation.L.fiber (boundaryAnchor D) ≃ₗ[ℚ] b2b_dual (H.fiber (boundaryAnchor D))),
            (∀ j x, e (vhs j x) =
              (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath (loop j)) (e x)) ∧
            (∀ x l, CurveFactorData.h1 (C(index D)) (GeometricPrymFamily.factor Geo (index D))
              (D.compare (boundaryAnchor D) D.reference_pos x) (m l) = e x l) ∧
            ∀ (j : Fin 17) (E : CompactLift (F) hP j) l,
              factorMark (a := index D) (b := index D)
                (atAnchor D hr href E).val (atAnchor D hr href E).property (m l) =
              m ((H.transport (FundamentalGroup.toPath (loop j))).symm l))
    (hcomplex :
          let D := D
          let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match (rootData D)
          let T := fun j : Fin 17 ↦
            (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
          let E := (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1)
          let N := fun j : Fin 17 ↦ Matrix.toLin'
            (g34b_Mlog hp_embed 1 (fun _ ↦ markedRootPlumbingCenterOrder) j)
          (∀ j x, marking (rootData D) hm
              (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) = marking (rootData D) hm x +
              ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
                Matrix.toLin' (g34b_N j) (marking (rootData D) hm x)) →
            ∃ i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] E, ∀ j,
              (T j).baseChange ℂ ∘ₗ (E.subtype ∘ₗ i.toLinearMap) =
                (E.subtype ∘ₗ i.toLinearMap) ∘ₗ (1 - N j)) :
        let D := D
    let T := fun j : Fin 17 ↦
      (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
    let E := (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1)
    let N := fun j : Fin 17 ↦ Matrix.toLin'
      (g34b_Mlog hp_embed 1 (fun _ ↦ markedRootPlumbingCenterOrder) j)
    (∀ j, (T j - 1) ^ 2 = 0) ∧
      ∃ i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] E, ∀ j,
        (T j).baseChange ℂ ∘ₗ (E.subtype ∘ₗ i.toLinearMap) =
          (E.subtype ∘ₗ i.toLinearMap) ∘ₗ (1 - N j) := by
  obtain ⟨R, hbraid⟩ := hbraidEx
  obtain ⟨H, m, e, hdual, heval, hperiod⟩ := hlat
  have hact := route_rational_action D
    (MarkedReferencePrymEndpoint.marked_reference_prym_based_match (rootData D)) hr href F hP R
    hbraid (hlocalOf R hbraid) H m e hdual heval hperiod
  exact ⟨marked_plumbing_monodromy_sq_zero_of_rational_comparison D
      (marking (rootData D) (MarkedReferencePrymEndpoint.marked_reference_prym_based_match
        (rootData D)))
      (fun _ ↦ -(markedRootPlumbingCenterOrder : ℤ)) hact, hcomplex hact⟩

#print axioms route_rational_action
#print axioms assemble

end HodgeLean.Foundations.Program.G34Native.MarkedPhiPoweredTransportSplit
