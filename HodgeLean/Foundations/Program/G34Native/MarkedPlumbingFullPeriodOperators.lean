module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingFullPeriodOperatorsProofs

/-! Implication from slit-cover identifications and deck-compatible homology continuation
to flat marked period operators on the punctured boundary, with comparison to the
printed group-ring coefficients on the positive slit. The quadratic square equation
is restricted to the marked projector lattice. -/

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor
local notation "reference" => boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)

open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open MarkedCompactTotal (printedCommonWindowFamily printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)

set_option maxHeartbeats 400000 in
/-- The actual compact boundary family carries the continued marked numerator and
quadratic period operators. The quadratic square holds on the marked projector lattice.
Source: G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3; §8.1, Lemmas 8.2–8.3; §9. -/
public theorem markedPlumbing_fullPeriodOperators_actual :
    let hmono := printed_fibre_monodromy_agreement_actual
    let F := printedCommonWindowFamily global_projection_isCoveringMap hmono
    let walks : HasWalks (compactDeck F) :=
      printedCommonWindow_hasWalks global_projection_isCoveringMap hmono
    let move : ∀ {b c : boundary_punctured 17},
        Path.Homotopic.Quotient b c → (centreCover b).C ≃ₜ (centreCover c).C :=
      fun p ↦ compactMove F walks p
    let P := fun b ↦ (b6m_period_comparison (centreCover b).C).choose
    let laws := markedPlumbingActualBoundary_endpointLaws hmono
    let L := curvePeriodContinuation centreCover P move laws.1 laws.2.1
    let s := markedPlumbingSlitIndex markedRootPlumbingExponent marked_root_transported_exponent_pos
    let hmem := marked_root_plumbing_radius_mem markedRootPlumbingExponent
    ∃ (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C)
      (a j : ∀ b, Module.End ℤ (L.fiber b)),
      (∀ b hb g x, ambient b hb (curvePeriodLinearAction (centreCover b) g x) =
        curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
          (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x)) ∧
      (∀ b hb x, a b (a b x) = (Factor (s ⟨_, hmem b hb⟩)).denominator • a b x) ∧
      (∀ b hb x, ambient b hb x ∈ (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) →
        j b (j b x) = (-3 : ℤ) • x) ∧
      (let hb := marked_root_plumbing_reference_pos
       let k := s ⟨_, hmem reference hb⟩
       ∃ x : L.fiber reference,
         ambient reference hb x ≠ 0 ∧
         ambient reference hb ((0 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x) ∧
         ambient reference hb ((1 : Module.End ℤ (L.fiber reference)) x) ≠
           b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient (ambient reference hb x)) :=
  markedPlumbing_fullPeriodOperators_actual_aux

example := markedPlumbing_fullPeriodOperators_actual

end HodgeLean.Foundations.Program.G34Native
