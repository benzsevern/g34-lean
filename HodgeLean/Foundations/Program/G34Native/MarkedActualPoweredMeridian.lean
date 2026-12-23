module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredMeridianProofs

/-! Implication from the positive powered chart and the pointed compact cover to
the based meridian comparison and trivial infinity-sheet correction. -/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native

open MarkedActualPoweredMeridian (plumbingMap)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseMeridianMotion (referenceSweep)
open MarkedFullBaseDescent (infinitySection)
open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual printedCommonWindowFamily)

local notation "loopAt" j =>
  (boundary_loop (fun _ ↦ markedRootPlumbingReference) j)

set_option maxHeartbeats 400000 in
/-- Compare the compact branch chart with the powered plumbing chart and use
the radial path to base its meridians at the printed configuration.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type, v1.5, §8.1 Lemmas 8.1–8.2, §9 and Appendix A (checked against source). -/
theorem c42_actual_powered_meridian_braid :
    (∀ b, (centreCover b).branch = (marked_plumbing_configuration (plumbingMap b)).val) ∧
    ∃ stem : Path marked_plumbing_basepoint (plumbingMap referenceParameter),
      (∀ t k, (stem t).val.val k =
        (1 - (t : ℝ) : ℂ) + (t : ℝ) * (plumbingMap referenceParameter).val.val k) ∧
      ∀ j : Fin 17,
        let p := (loopAt j).map (marked_plumbing_configuration.comp plumbingMap).continuous
        let s := stem.map marked_plumbing_configuration.continuous
        Path.Homotopic.Quotient.mk ((s.trans p).trans s.symm) =
          FundamentalGroup.toPath ((markedPhiPositiveBraid j) ^ markedRootPlumbingExponent j) :=
  MarkedActualPoweredMeridianProofs.c42_actual_powered_meridian_braid_aux

set_option maxHeartbeats 400000 in
example (b : boundary_punctured 17) :
    (centreCover b).branch 0 = (marked_plumbing_configuration (plumbingMap b)).val 0 := by
  exact congrFun (c42_actual_powered_meridian_braid.1 b) 0

#print axioms c42_actual_powered_meridian_braid

set_option maxHeartbeats 400000 in
/-- Project the actual supported sweep to the compact parameter and compare it
with the boundary loop relative to both endpoints.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type, v1.5, §8.1 Lemmas 8.1–8.2, §9 and Appendix A (checked against source). -/
theorem c42_actual_powered_sweep_path
    (j : Fin 17) :
    ∃ p : Path referenceParameter referenceParameter,
      Path.Homotopic p (loopAt j) ∧
      (∀ t z, ((referenceSweep j).val.1 (t, z)).val.1 = p t) ∧
      (∀ t, (referenceSweep j).val.1 (t, centreInfinity referenceParameter) =
        infinitySection (p t)) :=
  MarkedActualPoweredMeridianProofs.c42_actual_powered_sweep_path_aux j

set_option maxHeartbeats 400000 in
example :
    ∃ p : Path referenceParameter referenceParameter, Path.Homotopic p (loopAt 2) := by
  obtain ⟨p, hp, _, _⟩ := c42_actual_powered_sweep_path 2
  exact ⟨p, hp⟩

#print axioms c42_actual_powered_sweep_path

set_option maxHeartbeats 400000 in
/-- For every reference sheet over infinity, the powered meridian has a closed
lift in the actual filled family over the fixed infinity section.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type, v1.5, §8.1 Lemmas 8.1–8.2, §9 and Appendix A (checked against source). -/
theorem c42_pointed_compact_meridian_lift
    (j : Fin 17)
    (x : (centreCover referenceParameter).C)
    (hx : (centreCover referenceParameter).map x = OnePoint.infty) :
    let F := printedCommonWindowFamily MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      printed_fibre_monodromy_agreement_actual
    let z := (F.fibre referenceParameter x).val
    ∃ lift : Path z z, ∀ t,
      F.projection (lift t) = (loopAt j) t ∧ F.sphere (lift t) = OnePoint.infty :=
  MarkedActualPoweredMeridianProofs.c42_pointed_compact_meridian_lift_aux j x hx

set_option maxHeartbeats 400000 in
example (x : (centreCover referenceParameter).C)
    (hx : (centreCover referenceParameter).map x = OnePoint.infty) :
    let F := printedCommonWindowFamily MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      printed_fibre_monodromy_agreement_actual
    let z := (F.fibre referenceParameter x).val
    ∃ lift : Path z z, F.projection (lift 0) = referenceParameter := by
  obtain ⟨lift, hlift⟩ := c42_pointed_compact_meridian_lift 2 x hx
  exact ⟨lift, (hlift 0).1.trans (loopAt 2).source⟩

#print axioms c42_pointed_compact_meridian_lift

end HodgeLean.Foundations.Program.G34Native
