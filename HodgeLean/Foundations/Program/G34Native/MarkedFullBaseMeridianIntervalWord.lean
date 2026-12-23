module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianIntervalWordProofs

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianDetector
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-! # The interval word of the powered reference meridian

Implication from the explicit supported radial endpoint and transported lassos
to the conjugation word in the reference fibre. The generic transported-basis
statement and its use in descent are separate.
-/

public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseGlobalSheet (centreInfinity centreCover referenceParameter)

set_option quotPrecheck false in
local notation "Fibre" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)

open MarkedFullBaseMeridianIntervalWordProofs (poweredIntervalCollarFixes
  poweredIntervalCollarEndpoint)
open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)

/-- Narrowing the support annulus retains the based endpoint map on path classes.
Source: `supportedMotion` and the linear interpolation of its two support radii. -/
theorem powered_interval_narrowed_endpoint
    (k : Fin 17) :
    ∃ hfix : poweredIntervalCollarFixes k,
      poweredIntervalCollarEndpoint k hfix = referenceMeridianEndpoint k :=
  powered_interval_narrowed_endpoint_aux k

/-- An interior lasso uses the positive inward crossing and the reversed interval product.
Source: `peripheral_positive_crossing_inverse_conjugation` and Appendix A. -/
theorem powered_interval_interior_word
    (k : Fin 17) (hfix : poweredIntervalCollarFixes k) (j : Fin 20)
    (hj : Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j ≤ Fin.ofNat 20 (plumbingRight k - 1)) :
    let γ := poweredAppendixClasses
    let w := poweredSlitConjugator γ k j
    poweredIntervalCollarEndpoint k hfix (γ j) = w * γ j * w⁻¹ :=
  powered_interval_interior_word_aux k hfix j hj

/-- An exterior lasso can take its stem and circle outside the narrowed support.
Source: `peripheral_annulus_interpolation_outer` and Appendix A. -/
theorem powered_interval_exterior_lasso
    (k : Fin 17) (hfix : poweredIntervalCollarFixes k) (j : Fin 20)
    (hj : ¬ (Fin.ofNat 20 (plumbingLeft k - 1) ≤ j ∧ j ≤ Fin.ofNat 20 (plumbingRight k - 1))) :
    poweredIntervalCollarEndpoint k hfix (poweredAppendixClasses j) = poweredAppendixClasses j :=
  powered_interval_exterior_lasso_aux k hfix j hj

/-- The radial endpoint reads the inverse powered boundary word in the explicit
affine marking. The common conjugator for the tuple is the unit.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `peripheral_positive_crossing_inverse_conjugation`. -/
theorem powered_meridian_endpoint_interval_word
    (k : Fin 17) (j : Fin 20) :
    let w := poweredSlitConjugator poweredAppendixClasses k j
    referenceMeridianEndpoint k (poweredAppendixClasses j) =
      w * poweredAppendixClasses j * w⁻¹ :=
  powered_meridian_endpoint_interval_word_aux k j

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint)

set_option quotPrecheck false in
local notation "Fibre" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)

set_option maxHeartbeats 400000 in
/-- One detector reads the literal endpoint and the two conjugation orders in
the same reference marking.
Source: `powered_meridian_endpoint_interval_word` and
`powered_appendix_finite_word_map`, with the first Appendix A interval. -/
theorem marked_reference_label_zero_detector :
    let γ := poweredAppendixClasses
    let p := poweredSlitConjugator γ 0 0
    ∃ ρ : Fibre →* Equiv.Perm (Fin 5),
      ρ (referenceMeridianEndpoint 0 (γ 0)) 1 = 2 ∧
      ρ (p * γ 0 * p⁻¹) 1 = 2 ∧
      ρ (p⁻¹ * γ 0 * p) 1 = 1 := by
  dsimp only
  obtain ⟨ρ, hγ, hp⟩ := MarkedFullBaseMeridianDetector.label_zero_detector
  have hendpoint := MarkedFullBaseMeridianMotion.powered_meridian_endpoint_interval_word 0 0
  dsimp only at hendpoint
  rw [hendpoint]
  refine ⟨ρ, ?_⟩
  simp only [map_mul, map_inv, hγ 0 (by decide), hp]
  decide +kernel

end HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion

open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseGlobalSheet (centreInfinity centreCover referenceParameter)

set_option quotPrecheck false in
local notation "Fibre" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)

/-- The first meridian distinguishes the two interval words in the explicit marking.
The opposite signs cannot be reconciled by one change of marking across all labels.
Source: G34 v1.5, Appendix A, first interval; `peripheral_positive_crossing_inverse_conjugation`. -/
theorem powered_meridian_interval_word_sign_check
    :
    let γ := poweredAppendixClasses
    let p := poweredSlitConjugator γ 0 0
    referenceMeridianEndpoint 0 (γ 0) = p * γ 0 * p⁻¹ ∧
      referenceMeridianEndpoint 0 (γ 0) ≠ p⁻¹ * γ 0 * p ∧
      ¬ ∃ c : Fibre, ∀ j : Fin 20,
        let w := c * (poweredSlitConjugator γ 0 j)⁻¹
        referenceMeridianEndpoint 0 (γ j) = w * γ j * w⁻¹ := by
  dsimp only
  obtain ⟨ρ, hforward, _, hreverse⟩ := marked_reference_label_zero_detector
  refine ⟨powered_meridian_endpoint_interval_word 0 0, ?_,
    powered_meridian_interval_word_sign_check_aux.2.2⟩
  intro he
  have h := congrArg (fun x : Fibre ↦ ρ x 1) he
  exact (by decide : (2 : Fin 5) ≠ 1) (hforward.symm.trans (h.trans hreverse))

-- A finite detector for the two signs. The four exterior copies also
-- detect a proposed change of marking because they retain adjacent swaps.
private def signDetector (j : Fin 20) : Equiv.Perm (Fin 5) :=
  if j = 0 ∨ j = 19 then Equiv.swap 0 1 else
  if j = 1 ∨ j = 18 then Equiv.swap 1 2 else
  if j = 2 ∨ j = 17 then Equiv.swap 2 3 else
  if j = 3 ∨ j = 16 then Equiv.swap 3 4 else 1

-- Reverse label order is the ordered sphere relation for the affine tuple.
example : ∀ q : Fin 5, ((List.ofFn fun j : Fin 20 ↦ signDetector j.rev).prod) q = q := by
  intro q
  fin_cases q <;> decide +kernel

-- Read the four nonidentity cut crossings of one positive inward stem,
-- independently of the interval product definition. Repeat for the actual
-- turn count and apply the same unit change of marking to both words.
set_option maxHeartbeats 400000 in
example :
    let γ := signDetector
    let turn : Fin 5 → Fin 5 := fun q ↦
      γ 0 (γ 1 (γ 2 (γ 3 q)))
    let n := markedRootPlumbingExponent 0
    let crossing := Equiv.swap (turn^[n] 0) (turn^[n] 1)
    let c : Equiv.Perm (Fin 5) := 1
    let p := poweredSlitConjugator γ 0 0
    let w := c * p
    let v := c * p⁻¹
    γ 0 1 = 0 ∧ crossing 1 = 2 ∧
      (w * γ 0 * w⁻¹) 1 = 2 ∧ (v * γ 0 * v⁻¹) 1 = 1 := by
  decide +kernel

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianMotion
