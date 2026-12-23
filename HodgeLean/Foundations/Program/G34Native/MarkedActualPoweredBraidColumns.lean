module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumnsProofs

/-! Implication from the stated radius and anchor equalities to the inverse
compact-lift braid and its local matrices in the selected Appendix A frame. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns

open MarkedFullBasePrymTransport (periods filtration form integralAssembly)
open MarkedPrintedUnitSlit (point select)
open MarkedActualDiagonal (actualD)
open MarkedPhiPoweredTransportSplit (rootData)
open MarkedReferencePrymEndpoint (boundaryAnchor)
open MarkedFullBaseGlobalSheet (referenceParameter)

local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferencePrymEndpoint (comparison index marked_reference_prym_based_match)
open MarkedReferencePrymMotion (transport)
open MarkedCompactTotal (printedCommonWindowFamily)
open HodgeLean.Foundations.Library.Hurwitz
open scoped Matrix

local notation "F" => printedCommonWindowFamily hcover hmono

open MarkedActualPoweredBraid (actual_printed_configuration_covering)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The inverse braid action and its local matrices in the selected reference frame.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3), v1.5, §8.1, Lemmas 8.1 and 8.2, and Appendix A (checked against source). -/
theorem compact_lift_powered_braid_in_selected_frame
    (D : MarkedDiagonalIntegralData
      (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) :
    let D₀ := D
    let coord := markedReferencePrymRationalCoordinates ∘
      comparison D₀ (marked_reference_prym_based_match D₀)
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D₀.reference)
      markedRootPlumbingExponent false
    let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D₀.reference) j))
    ∃ R : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
        Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK,
      (∀ (j : Fin 17) (E : CompactLift F actual_printed_configuration_covering j) y,
        let A := atAnchor D₀ hr href E
        coord (transport (a := index D₀) (b := index D₀) A.val A.property y) =
          Matrix.toLin' (R (β (loop j))⁻¹) (coord y)) ∧
      (∀ j, R (β (loop j))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j) :=
  compact_lift_powered_braid_in_selected_frame_aux D hr href

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
example
    (D : MarkedDiagonalIntegralData
      (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) :
    let D₀ := D
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D₀.reference)
      markedRootPlumbingExponent false
    let loop := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D₀.reference) 5))
    ∃ R : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
        Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK,
      R (β loop)⁻¹ = 1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 5 := by
  obtain ⟨R, _, hlocal⟩ := compact_lift_powered_braid_in_selected_frame D hr href
  exact ⟨R, hlocal 5⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- Specialize the paired inverse braid action to the actual diagonal assembly.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3), v1.5, §8.1, Lemmas 8.1 and 8.2, and Appendix A (checked against source). -/
theorem actualD_powered_braid_in_selected_frame
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks))
    (hT3 : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
        (filtration hcover hmono walks) (form hcover hmono walks) hT1_12).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))
    (hr : (rootData (actualD hT1_12 hT3)).radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData (actualD hT1_12 hT3)) = referenceParameter) :
    let D₀ := rootData (actualD hT1_12 hT3)
    let coord := markedReferencePrymRationalCoordinates ∘
      comparison D₀ (marked_reference_prym_based_match D₀)
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D₀.reference)
      markedRootPlumbingExponent false
    let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D₀.reference) j))
    ∃ R : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
        Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK,
      (∀ (j : Fin 17) (E : CompactLift F actual_printed_configuration_covering j) y,
        let A := atAnchor D₀ hr href E
        coord (transport (a := index D₀) (b := index D₀) A.val A.property y) =
          Matrix.toLin' (R (β (loop j))⁻¹) (coord y)) ∧
      (∀ j, R (β (loop j))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j) :=
  compact_lift_powered_braid_in_selected_frame (rootData (actualD hT1_12 hT3)) hr href

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
example
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks))
    (hT3 : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
        (filtration hcover hmono walks) (form hcover hmono walks) hT1_12).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))
    (hr : (rootData (actualD hT1_12 hT3)).radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData (actualD hT1_12 hT3)) = referenceParameter) :
    let D₀ := rootData (actualD hT1_12 hT3)
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D₀.reference)
      markedRootPlumbingExponent false
    let loop := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D₀.reference) 5))
    ∃ R : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
        Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK,
      R (β loop)⁻¹ = 1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 5 := by
  obtain ⟨R, _, hlocal⟩ := actualD_powered_braid_in_selected_frame hT1_12 hT3 hr href
  exact ⟨R, hlocal 5⟩

set_option maxHeartbeats 400000 in
/-- The inverse compact lift on the indexed basis vector in the selected reference frame.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3), v1.5, §8.1, Lemmas 8.1 and 8.2, and Appendix A (checked against source). -/
theorem compact_lift_column_in_selected_frame
    (D : MarkedDiagonalIntegralData
      (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (j : Fin 17) (i : Fin 4 ⊕ Fin 4)
    (E : CompactLift F actual_printed_configuration_covering j) :
    let coord := markedReferencePrymRationalCoordinates ∘
      comparison D (marked_reference_prym_based_match D)
    let y := (comparison D (marked_reference_prym_based_match D)).symm
      (markedReferencePrymRationalCoordinates.symm (Pi.basisFun ParabolicK _ i))
    let A := atAnchor D hr href E
    coord (transport (a := index D) (b := index D) A.val A.property y) =
      Matrix.toLin' (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
        (Pi.basisFun ParabolicK _ i) :=
by
  obtain ⟨R, hbraid, hlocal⟩ := compact_lift_powered_braid_in_selected_frame D hr href
  have h := hbraid j E ((comparison D (marked_reference_prym_based_match D)).symm
    (markedReferencePrymRationalCoordinates.symm (Pi.basisFun ParabolicK _ i)))
  rw [hlocal j] at h
  simpa only [Function.comp_apply, LinearEquiv.apply_symm_apply] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
example
    (D : MarkedDiagonalIntegralData
      (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) :
    let D₀ := D
    ∃ (E : CompactLift F actual_printed_configuration_covering 5),
      let cmp := comparison D₀ (marked_reference_prym_based_match D₀)
      let v := Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr 2)
      let y := cmp.symm (markedReferencePrymRationalCoordinates.symm v)
      let A := atAnchor D₀ hr href E
      (markedReferencePrymRationalCoordinates
        (cmp (transport (a := index D₀) (b := index D₀) A.val A.property y))) =
        Matrix.toLin' (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 5) v := by
  obtain ⟨E⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep F
    actual_printed_configuration_covering 5
  exact ⟨E, compact_lift_column_in_selected_frame D hr href 5 (Sum.inr 2) E⟩

set_option maxHeartbeats 400000 in
/-- The indexed inverse compact-lift column for the actual diagonal assembly.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3), v1.5, §8.1, Lemmas 8.1 and 8.2, and Appendix A (checked against source). -/
theorem actualD_powered_braid_column
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks))
    (hT3 : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
        (filtration hcover hmono walks) (form hcover hmono walks) hT1_12).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))
    (hr : (rootData (actualD hT1_12 hT3)).radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData (actualD hT1_12 hT3)) = referenceParameter)
    (j : Fin 17) (i : Fin 4 ⊕ Fin 4)
    (E : CompactLift F actual_printed_configuration_covering j) :
    let D := rootData (actualD hT1_12 hT3)
    let coord := markedReferencePrymRationalCoordinates ∘
      comparison D (marked_reference_prym_based_match D)
    let y := (comparison D (marked_reference_prym_based_match D)).symm
      (markedReferencePrymRationalCoordinates.symm (Pi.basisFun ParabolicK _ i))
    let A := atAnchor D hr href E
    coord (transport (a := index D) (b := index D) A.val A.property y) =
      Matrix.toLin' (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
        (Pi.basisFun ParabolicK _ i) :=
by
  obtain ⟨R, hbraid, hlocal⟩ := actualD_powered_braid_in_selected_frame hT1_12 hT3 hr href
  have h := hbraid j E ((comparison (rootData (actualD hT1_12 hT3)) (marked_reference_prym_based_match (rootData (actualD hT1_12 hT3)))).symm
    (markedReferencePrymRationalCoordinates.symm (Pi.basisFun ParabolicK _ i)))
  rw [hlocal j] at h
  simpa only [Function.comp_apply, LinearEquiv.apply_symm_apply] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
example
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks))
    (hT3 : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
        (filtration hcover hmono walks) (form hcover hmono walks) hT1_12).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))
    (hr : (rootData (actualD hT1_12 hT3)).radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData (actualD hT1_12 hT3)) = referenceParameter) :
    let D₀ := rootData (actualD hT1_12 hT3)
    ∃ (E : CompactLift F actual_printed_configuration_covering 5),
      let cmp := comparison D₀ (marked_reference_prym_based_match D₀)
      let v := Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr 2)
      let y := cmp.symm (markedReferencePrymRationalCoordinates.symm v)
      let A := atAnchor D₀ hr href E
      (markedReferencePrymRationalCoordinates
        (cmp (transport (a := index D₀) (b := index D₀) A.val A.property y))) =
        Matrix.toLin' (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 5) v := by
  obtain ⟨E⟩ := MarkedReferenceMeridianGeometry.compact_lift_of_sweep F
    actual_printed_configuration_covering 5
  exact ⟨E, actualD_powered_braid_column hT1_12 hT3 hr href 5 (Sum.inr 2) E⟩

#print axioms compact_lift_powered_braid_in_selected_frame
#print axioms actualD_powered_braid_in_selected_frame
#print axioms compact_lift_column_in_selected_frame
#print axioms actualD_powered_braid_column

end HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns
