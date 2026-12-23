module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrym
public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymTorus

import HodgeLean.Foundations.Program.PrymSelectedRealizationSaturationInterfaces

/-! Implication from the printed common-window continuation to flatness of the
Prym numerator on the actual cover periods. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj UpperHalfPlane
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

set_option maxHeartbeats 400000 in
/-- The printed Prym numerator commutes with path transport on the full punctured base.
Source: `compactMove_continuation_laws`, `curvePeriodContinuation_flat`, and
`GeometricPrymFamily.coefficient_fixed`. -/
theorem numerator_transport
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
    (x : (fullBasePeriods hcover hmono walks).fiber b) :
    let L := fullBasePeriods hcover hmono walks
    L.transport path (numerator hcover hmono walks b x) =
      numerator hcover hmono walks c (L.transport path x) :=
  numerator_transport_aux hcover hmono walks path x

set_option maxHeartbeats 400000 in
/-- Obtain the saturated local system and its inclusion transport law together.
Source: `latticeLocalSystem_saturatedImage`. -/
private theorem saturatedTransport
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (numerator hcover hmono walks b))),
      ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : (fullBasePeriods hcover hmono walks).fiber c) =
          (fullBasePeriods hcover hmono walks).transport path (e b x : _) :=
  latticeLocalSystem_saturatedImage (fullBasePeriods hcover hmono walks)
    (numerator hcover hmono walks) (fun p x ↦ numerator_transport hcover hmono walks p x)

/-- The full-base Prym period lattice with transport inherited from the compact curves.
Source: `latticeLocalSystem_saturatedImage` and `numerator_transport`. -/
@[no_expose] def periods
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    b2_LatticeLocalSystem (boundary_punctured 17) :=
  (saturatedTransport hcover hmono walks).choose

/-- Identify the constructed period fibre with the saturated numerator image.
Source: `latticeLocalSystem_saturatedImage`. -/
@[no_expose] def saturationMark
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) (b : boundary_punctured 17) :
    (periods hcover hmono walks).fiber b ≃+
      b63l_saturation (LinearMap.range (numerator hcover hmono walks b)) :=
  (saturatedTransport hcover hmono walks).choose_spec.choose b

set_option maxHeartbeats 400000 in
/-- The saturated mark carries path transport of the constructed periods to path transport
of the full compact-curve periods.
Source: `latticeLocalSystem_saturatedImage` (the transport law of its saturated image). -/
theorem saturationMark_transport
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
    (x : (periods hcover hmono walks).fiber b) :
    (saturationMark hcover hmono walks c ((periods hcover hmono walks).transport path x) :
        (fullBasePeriods hcover hmono walks).fiber c) =
      (fullBasePeriods hcover hmono walks).transport path
        (saturationMark hcover hmono walks b x : (fullBasePeriods hcover hmono walks).fiber b) :=
  (saturatedTransport hcover hmono walks).choose_spec.choose_spec path x

/-- The scaled projection onto the full-base Prym period fibre.
Source: `RelativePrymRetraction.retract`. -/
def retraction
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) (b : boundary_punctured 17) :
    (fullBasePeriods hcover hmono walks).fiber b →+ (periods hcover hmono walks).fiber b :=
  RelativePrymRetraction.retract (numerator hcover hmono walks b) (saturationMark hcover hmono walks b)

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
    (x : (fullBasePeriods hcover hmono walks).fiber b) :
    (periods hcover hmono walks).transport path (retraction hcover hmono walks b x) =
      retraction hcover hmono walks c ((fullBasePeriods hcover hmono walks).transport path x) :=
  RelativePrymRetraction.retract_transport _ _
    (saturationMark hcover hmono walks b) (saturationMark hcover hmono walks c)
    ((fullBasePeriods hcover hmono walks).transport path)
    ((periods hcover hmono walks).transport path)
    ((saturatedTransport hcover hmono walks).choose_spec.choose_spec path)
    (numerator_transport hcover hmono walks path) x

open MarkedPrintedUnitSlit (point select)

/-- Identify the continued periods with the actual printed cover periods on the positive chart.
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`. -/
def slitAmbientMark
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (fullBasePeriods hcover hmono walks).fiber b ≃ₗ[ℤ]
      b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (select (point b hb))).C :=
  MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb ▸
    (LinearEquiv.refl ℤ ((fullBasePeriods hcover hmono walks).fiber b) :
      (fullBasePeriods hcover hmono walks).fiber b ≃ₗ[ℤ]
        b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)

set_option maxHeartbeats 400000 in
/-- Compare the constructed full-base Prym periods with the selected printed Prym.
Source: `selectedFactorPeriodsOfAmbient` with the same saturated numerator and slit index. -/
def slitPrymMark
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (periods hcover hmono walks).fiber b ≃+
      b2_abelianLattice (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (select (point b hb))).X :=
  (saturationMark hcover hmono walks b).trans
    (selectedFactorPeriodsOfAmbient select markedRootPlumbingRadius
      (fun a ha ↦ (point a ha).property) (fullBasePeriods hcover hmono walks)
      (numerator hcover hmono walks) (slitAmbientMark hcover hmono walks)
      (fun a ha x ↦ by
        let L := fullBasePeriods hcover hmono walks
        let k := fullBaseIndex a
        have compat (k' : PrintedCoverIndex) (e : k = k') :
            let m : L.fiber a ≃ₗ[ℤ]
                b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover k').C :=
              e ▸ (LinearEquiv.refl ℤ _ : L.fiber a ≃ₗ[ℤ]
                b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover k).C)
            m (numerator hcover hmono walks a x) =
              b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor k').coefficient (m x) := by
          cases e
          rfl
        exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit a ha)) b hb)

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    :
    let b := boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)
    (periods hcover hmono walks).fiber b ≃+
      b2_abelianLattice (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (select (point b marked_root_plumbing_reference_pos))).X :=
  slitPrymMark hcover hmono walks _ marked_root_plumbing_reference_pos

/-- Include the saturated Prym periods into the full compact curve periods.
Source: `saturationMark` and the inclusion of a submodule. -/
def inclusion
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) :
    (periods hcover hmono walks).fiber b →+ (fullBasePeriods hcover hmono walks).fiber b :=
  (b63l_saturation (LinearMap.range (numerator hcover hmono walks b))).subtype.toAddMonoidHom.comp
    (saturationMark hcover hmono walks b).toAddMonoidHom

/-- Restrict the compact-curve period filtration to the saturated Prym periods.
Source: `CommonPrymVariation.filtration` and `b2_polarizedFamily_of_scaledRetraction`. -/
def filtration
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) : Submodule ℂ ((periods hcover hmono walks).cFiber b) :=
  (CommonPrymVariation.filtration fullBaseIndex b).comap (b2_cplxMap (inclusion hcover hmono walks b))

/-- Restrict the compact-curve intersection form in the same inclusion marking.
Source: `CommonPrymVariation.form` and `b2_polarizedFamily_of_scaledRetraction`. -/
def form
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) : LinearMap.BilinForm ℤ ((periods hcover hmono walks).fiber b) :=
  (CommonPrymVariation.form fullBaseIndex b).compl₁₂
    (inclusion hcover hmono walks b).toIntLinearMap (inclusion hcover hmono walks b).toIntLinearMap

section ConstructionExamples

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17)

example (hb : ∀ j, 0 < (b.val j).re) :
    slitAmbientMark hcover hmono walks b hb 0 = 0 :=
  map_zero _

example (x : (periods hcover hmono walks).fiber b) :
    inclusion hcover hmono walks b x =
      (saturationMark hcover hmono walks b x : (fullBasePeriods hcover hmono walks).fiber b) :=
  rfl

example (x : (periods hcover hmono walks).cFiber b) :
    x ∈ filtration hcover hmono walks b ↔
      b2_cplxMap (inclusion hcover hmono walks b) x ∈
        CommonPrymVariation.filtration fullBaseIndex b :=
  Iff.rfl

example (x y : (periods hcover hmono walks).fiber b) :
    form hcover hmono walks b x y =
      CommonPrymVariation.form fullBaseIndex b
        (inclusion hcover hmono walks b x) (inclusion hcover hmono walks b y) :=
  rfl

end ConstructionExamples

section IntegralAssembly

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "H" => periods hcover hmono walks
local notation "F" => filtration hcover hmono walks
local notation "Q" => form hcover hmono walks
local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "L" => fullBasePeriods hcover hmono walks
local notation "FL" => CommonPrymVariation.filtration fullBaseIndex
local notation "QL" => CommonPrymVariation.form fullBaseIndex

set_option maxHeartbeats 400000 in
/-- Restrict the polarized compact periods using the actual printed Prym numerator.
Source: `b2_polarizedFamily_of_scaledRetraction` and `CurveFactorData.projector_sq`. -/
theorem polarizedFamily_of_ambient
    (hL : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L FL QL) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q := by
  let i := inclusion hcover hmono walks
  let p := retraction hcover hmono walks
  let a := numerator hcover hmono walks
  let sat := saturationMark hcover hmono walks
  let n (b : boundary_punctured 17) :=
    (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).denominator
  have hproj (b) (x : (L).fiber b) : i b (p b x) = a b x :=
    congrArg Subtype.val ((sat b).apply_symm_apply _)
  have hsplit (b) (x : (H).fiber b) : p b (i b x) = n b • x := by
    apply (sat b).injective
    apply Subtype.ext
    change i b (p b (i b x)) = i b (n b • x)
    have hsq (z : (L).fiber b) : a b (a b z) = (n b : ℤ) • a b z :=
      ((markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).projector_sq z).trans
        (natCast_zsmul (a b z) (n b)).symm
    calc
      i b (p b (i b x)) = a b (i b x) := hproj b (i b x)
      _ = (n b : ℤ) • i b x :=
        g32y_scaled_on_saturation (a b) (n b : ℤ) hsq
          (sat b x : (L).fiber b) (sat b x).property
      _ = n b • i b x := natCast_zsmul (i b x) (n b)
      _ = i b (n b • x) := ((i b).map_nsmul (n b) x).symm
  have hmark {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
      (x : (H).fiber b) : i c ((H).transport path x) = (L).transport path (i b x) :=
    (saturatedTransport hcover hmono walks).choose_spec.choose_spec
      path x
  refine b2_polarizedFamily_of_scaledRetraction L H i FL QL p n
    (fun b ↦ (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).denominator_ne_zero)
    hsplit (fun path x ↦ (hmark path x).symm)
    (fun path x ↦ RelativePrymRetraction.retract_transport _ _ (sat _) (sat _)
      ((L).transport path) ((H).transport path) (hmark path)
      (numerator_transport hcover hmono walks path) x) hL ?_
  intro b
  rw [show (i b).comp (p b) = (a b).toAddMonoidHom from AddMonoidHom.ext (hproj b)]
  exact b4_groupEnd_periodF
    (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).holomorphic_action
    (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).coefficient

-- The primitive first summand of the integral plane, with numerator diag(2, 0).
example :
    let embed : ℤ → ℤ × ℤ := fun x ↦ (x, 0)
    let project : ℤ × ℤ → ℤ := fun x ↦ 2 * x.1
    project (embed 3) = 6 ∧ (2 : ℤ) * 3 = 6 ∧ (-2 : ℤ) * 3 = -6 := by
  decide

set_option maxHeartbeats 400000 in
/-- The period-character assembly of the concrete printed Prym local system.
Source: `marked_relative_prym_integral_data`. -/
abbrev integralAssembly
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q) :=
  marked_relative_prym_integral_data (W := MarkedPrintedUnitSlit.chart) select markedRootPlumbingRadius
    (show 0 < markedRootPlumbingRadius from zero_lt_one)
    (fun b hb ↦ (point b hb).property) H F Q h
    (slitPrymMark hcover hmono walks) markedRootPlumbingReference marked_root_plumbing_reference_pos

set_option maxHeartbeats 400000 in
/-- Assemble the marked integral data on the printed unit slit with the period-evaluation comparison.
Source: `marked_relative_prym_integral_data` with the selected saturated Prym period marking. -/
def integralData
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (hF : ∀ b hb, ((b2b_vhs (Fin 17 → ℂ) H F Q h).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))))
    (hQ : ∀ b hb x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) H F Q h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((PrintedPrym).fiber k).X) ((PrintedPrym).nondegenerate k)
          (compare x) (compare y)) :
    {D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select //
      D.radius = markedRootPlumbingRadius} :=
  let hex := (integralAssembly hcover hmono walks h).choose_spec.2 hF hQ
  ⟨hex.choose, hex.choose_spec.1⟩

set_option maxHeartbeats 400000 in
example (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((H).fiber b)) (l : (H).fiber b) :
    b63g4_periodEval ((PrintedPrym).fiber (select (point b hb))).X
      (slitPrymMark hcover hmono walks b hb l)
      ((integralAssembly hcover hmono walks h).choose b hb x) = x l :=
  (integralAssembly hcover hmono walks h).choose_spec.1 b hb x l

set_option maxHeartbeats 400000 in
example
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (hF : ∀ b hb, ((b2b_vhs (Fin 17 → ℂ) H F Q h).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))))
    (hQ : ∀ b hb x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) H F Q h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((PrintedPrym).fiber k).X) ((PrintedPrym).nondegenerate k)
          (compare x) (compare y)) :
    (integralData hcover hmono walks h hF hQ).val.radius = markedRootPlumbingRadius :=
  (integralData hcover hmono walks h hF hQ).property

end IntegralAssembly

#print axioms integralAssembly
#print axioms integralData

-- Evaluate both routes for the nonzero projector numerator of denominator two.
example :
    let a : Module.End ℤ ℤ := LinearMap.id + LinearMap.id
    let t : ℤ ≃ₗ[ℤ] ℤ := LinearEquiv.neg ℤ
    t (a 3) = -6 ∧ a (t 3) = -6 ∧ a 3 = 6 ∧ t (a 3) ≠ (-a) (t 3) := by
  decide


end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
