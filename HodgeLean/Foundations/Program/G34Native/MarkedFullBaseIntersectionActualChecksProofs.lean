module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymDataIntersection
public import HodgeLean.Foundations.Program.CurveJacobian

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks

noncomputable section
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped CategoryTheory.MonObj UpperHalfPlane TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (slitAmbientMark)

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "commonWindowWalks" =>
  printedCommonWindow_hasWalks global_projection_isCoveringMap
    printed_fibre_monodromy_agreement_actual

set_option maxHeartbeats 400000 in
/-- If the T1 marking and comparison data and the full-base polarization are supplied,
then the selected factor agrees with the resulting VHS in filtration and polarization
on the printed unit slit.
Source: the T3 application in `MarkedFullBaseIntersectionChecks`, using
`fullBaseIntersectionSlit` and `selectedFactor_vhs_comparisons_of_ambient_intersection`. -/
public theorem selectedFactor_vhs_comparisons_of_printed_fullBase_intersection_aux
    {H : b2_LatticeLocalSystem (boundary_punctured 17)}
    {F : ∀ b, Submodule ℂ (H.cFiber b)} :
    let s := select
    let hmem := fun b hb ↦ (point b hb).property
    let L := fullBasePeriods
      global_projection_isCoveringMap printed_fibre_monodromy_agreement_actual commonWindowWalks
    let ambient := slitAmbientMark
      global_projection_isCoveringMap printed_fibre_monodromy_agreement_actual commonWindowWalks
    ∀ (a : ∀ b, Module.End ℤ (L.fiber b))
    (sat : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (a b)))
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)),
    let source := CommonPrymVariation.form fullBaseIndex
    let Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b) := fun b ↦
      let inclusion := (b63l_saturation (LinearMap.range (a b))).subtype ∘ₗ
        (sat b).toIntLinearEquiv.toLinearMap
      (source b).compl₁₂ inclusion inclusion
    let mark : ∀ b hb, H.fiber b ≃+
        (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) :=
      fun b hb ↦
        let k := s ⟨_, hmem b hb⟩
        let P := Factor k
        (sat b).trans (saturatedProjectorMarkOfAmbient (a b)
          (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient)
          P.denominator P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb)).toAddEquiv
    ∀ (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (hFpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      F b = ((Factor k).filtration (Cover k)).comap (b2_cplxMap (mark b hb).toAddMonoidHom))
    (compare : ∀ b hb, b2b_dual (H.fiber b) ≃ₗ[ℚ]
      HQ ((Family).fiber (s ⟨_, hmem b hb⟩)).X 1)
    (hperiod : ∀ b hb x l,
      let k := s ⟨_, hmem b hb⟩
      (Factor k).h1 (Cover k) (compare b hb x) (mark b hb l) = x l),
    let V := b2b_vhs (Fin 17 → ℂ) H F Q h
    (∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (s ⟨_, hmem b hb⟩))) ∧
    (∀ b hb x y,
      let k := s ⟨_, hmem b hb⟩
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare b hb x) (compare b hb y)) := by
  intro s hmem L ambient a sat ha source Q mark h hFpull compare hperiod
  have hintersection := fullBaseIntersectionSlit
      global_projection_isCoveringMap printed_fibre_monodromy_agreement_actual commonWindowWalks
  exact selectedFactor_vhs_comparisons_of_ambient_intersection
    s markedRootPlumbingRadius hmem H F L a sat ambient source hintersection ha
    h hFpull compare hperiod

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection
