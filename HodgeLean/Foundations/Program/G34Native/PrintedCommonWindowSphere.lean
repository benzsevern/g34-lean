module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowSphereProofs

/-! # Common-window charts cover the centred tent move (Route E, Unit E3)

Implication from the global sheet covering `hcover` and the named vertical monodromy `hmono` to: (1) every
point in the closure of the printed window graph over the centre `a` lies over the centred tent move
`OnePoint.map (b65x_round (position a) (position b - position a) (radius a))`; (2) the parameters of the
printed common window satisfy the displacement bound `‖position b j - position a j‖ < radius a` of Unit E2;
(3) for every centre `a` there is a compact chart of `printedCommonWindowFamily` over
`printedCommonWindow a`, with fibre `(centreCover a).C`, whose inverse fibre coordinates, read in the
`centreCover` fibres through the family's `fibre`, lift that tent move; (4) the chart step of Unit E4: for
such a chart, the transition between two fibres preserves the period-marked intersection forms
`CommonPrymVariation.form fullBaseIndex`, the forms of the flatness consumer.

Not claimed: the walk statement `compactMove_pairing` (Unit E4) or the flatness consumer
`flat_of_compactMove_pairing` (Unit E5).
-/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library
open HodgeLean.Foundations.Library.Families

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover radius)
open MarkedFullBaseChart (position)

local notation "B" => boundary_punctured 17

/-- Every point in the closure of the printed window graph over `a` lies over the centred tent move.
On the graph itself the sphere value is that of the window projection (`window_based_lift`,
`window_endpoint_of_lift` in `MarkedCompactCommonWindowProofs`); both sides are continuous, so the
relation passes to the closure.
Source: Hatcher, *Algebraic Topology*, §1.3, Proposition 1.33 (lifting of maps to covering spaces);
`b65x_lift_continuous` (`BraidBridgesThreeIsotopy.lean:356`). -/
theorem printedCommonWindow_closure_sphere
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B)
    (q : Total × (B × (centreCover a).C))
    (hq : q ∈ closure (printedCommonWindowGraph hmono a)) :
    (baseMap q.1).2 =
      OnePoint.map (b65x_round (position a) (fun j ↦ position q.2.1 j - position a j) (radius a))
        ((centreCover a).map q.2.2) :=
  printedCommonWindow_closure_sphere_aux hcover hmono a q hq

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B)
    (q : Total × (B × (centreCover a).C))
    (hq : q ∈ closure (printedCommonWindowGraph hmono a)) :
    (baseMap q.1).2 =
      OnePoint.map (b65x_round (position a) (fun j ↦ position q.2.1 j - position a j) (radius a))
        ((centreCover a).map q.2.2) :=
  printedCommonWindow_closure_sphere hcover hmono a q hq

/-- The parameters of the printed common window over `a` are centred parameters at `a`: the displacement
hypothesis `‖v j‖ < R` of Unit E2 with `R = radius a`.
Source: `MarkedFullBaseCentredChart.CentredParameters` (`MarkedFullBaseCentredChartDefs.lean:18`) and
`printedCommonWindow` (`MarkedCompactCommonWindowDefs.lean:22`). -/
theorem printedCommonWindow_displacement (a : B) :
    ∀ b ∈ printedCommonWindow a, ∀ j, ‖position b j - position a j‖ < radius a :=
  printedCommonWindow_displacement_aux a

example (a : B) :
    ∀ b ∈ printedCommonWindow a, ∀ j, ‖position b j - position a j‖ < radius a :=
  printedCommonWindow_displacement a

/-- Common-window charts cover the centred tent move (Unit E3): for each centre `a` there is a compact
chart of the printed family over `printedCommonWindow a`, with fibre `(centreCover a).C`, whose inverse
fibre coordinate at `b`, read in `(centreCover b).C` through the family's `fibre`, lifts
`OnePoint.map (b65x_round (position a) (position b - position a) (radius a))` through the cover maps.
This is the hypothesis `he` of `Families.tentMove_pairing_transport` for that lift.
Source: Hatcher, *Algebraic Topology*, §1.3, Proposition 1.33; `printed_common_window_atlas` and
`openPartialHomeomorph_of_punctured_product_graph` (the chart of `printedCommonWindowFamily.local_product`). -/
theorem printedCommonWindow_sphereChart
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B) :
    ∃ chart : CompactFamilyChart (printedCommonWindowFamily hcover hmono).projection
        (printedCommonWindow a) (centreCover a).C,
      ∀ (b : printedCommonWindow a) (x : (centreCover a).C),
        (centreCover b.val).map (((printedCommonWindowFamily hcover hmono).fibre b.val).symm
          ((chart.fibreCoordinate b).symm x)) =
          OnePoint.map (b65x_round (position a) (fun j ↦ position b.val j - position a j)
            (radius a)) ((centreCover a).map x) :=
  printedCommonWindow_sphereChart_aux hcover hmono a

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B) :
    ∃ chart : CompactFamilyChart (printedCommonWindowFamily hcover hmono).projection
        (printedCommonWindow a) (centreCover a).C,
      ∀ (b : printedCommonWindow a) (x : (centreCover a).C),
        (centreCover b.val).map (((printedCommonWindowFamily hcover hmono).fibre b.val).symm
          ((chart.fibreCoordinate b).symm x)) =
          OnePoint.map (b65x_round (position a) (fun j ↦ position b.val j - position a j)
            (radius a)) ((centreCover a).map x) :=
  printedCommonWindow_sphereChart hcover hmono a

/-- Application toward Unit E4: in a chart of `printedCommonWindow_sphereChart`, with
`κᵢ = (chart.fibreCoordinate bᵢ)⁻¹ ≫ (F.fibre bᵢ)⁻¹ : (centreCover a).C ≃ₜ (centreCover bᵢ).C`, the transition
`κ₁⁻¹ ≫ κ₂` between the fibres over `b₁` and `b₂` preserves the forms `CommonPrymVariation.form
fullBaseIndex` on the period marks `CommonPrymVariation.periodMark`, the forms and marks of the flatness
consumer `flat_of_matchedCrossings` and of Unit E5.
Source: `Families.tentMove_pairing_transport_step` (Unit E2); Farb–Margalit, *A Primer on Mapping Class
Groups*, §6.1 (orientation-preserving homeomorphisms preserve the algebraic intersection form). -/
theorem printedCommonWindow_chartStep_form
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B) :
    ∃ chart : CompactFamilyChart (printedCommonWindowFamily hcover hmono).projection
        (printedCommonWindow a) (centreCover a).C,
      ∀ (b₁ b₂ : printedCommonWindow a) (x y : b6m_H1 (centreCover b₁.val).C),
        CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₂.val
            (CommonPrymVariation.periodMark (centreCover b₂.val)
              (b6m_H1Equiv (((chart.fibreCoordinate b₁).symm.trans
                ((printedCommonWindowFamily hcover hmono).fibre b₁.val).symm).symm.trans
                  ((chart.fibreCoordinate b₂).symm.trans
                    ((printedCommonWindowFamily hcover hmono).fibre b₂.val).symm)) x))
            (CommonPrymVariation.periodMark (centreCover b₂.val)
              (b6m_H1Equiv (((chart.fibreCoordinate b₁).symm.trans
                ((printedCommonWindowFamily hcover hmono).fibre b₁.val).symm).symm.trans
                  ((chart.fibreCoordinate b₂).symm.trans
                    ((printedCommonWindowFamily hcover hmono).fibre b₂.val).symm)) y)) =
          CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₁.val
            (CommonPrymVariation.periodMark (centreCover b₁.val) x)
            (CommonPrymVariation.periodMark (centreCover b₁.val) y) :=
  printedCommonWindow_chartStep_form_aux hcover hmono a

example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B) :
    ∃ chart : CompactFamilyChart (printedCommonWindowFamily hcover hmono).projection
        (printedCommonWindow a) (centreCover a).C,
      ∀ (b₁ b₂ : printedCommonWindow a) (x y : b6m_H1 (centreCover b₁.val).C),
        CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₂.val
            (CommonPrymVariation.periodMark (centreCover b₂.val)
              (b6m_H1Equiv (((chart.fibreCoordinate b₁).symm.trans
                ((printedCommonWindowFamily hcover hmono).fibre b₁.val).symm).symm.trans
                  ((chart.fibreCoordinate b₂).symm.trans
                    ((printedCommonWindowFamily hcover hmono).fibre b₂.val).symm)) x))
            (CommonPrymVariation.periodMark (centreCover b₂.val)
              (b6m_H1Equiv (((chart.fibreCoordinate b₁).symm.trans
                ((printedCommonWindowFamily hcover hmono).fibre b₁.val).symm).symm.trans
                  ((chart.fibreCoordinate b₂).symm.trans
                    ((printedCommonWindowFamily hcover hmono).fibre b₂.val).symm)) y)) =
          CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₁.val
            (CommonPrymVariation.periodMark (centreCover b₁.val) x)
            (CommonPrymVariation.periodMark (centreCover b₁.val) y) :=
  printedCommonWindow_chartStep_form hcover hmono a

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printedCommonWindow_closure_sphere
#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printedCommonWindow_displacement
#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printedCommonWindow_sphereChart
#print axioms HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printedCommonWindow_chartStep_form
