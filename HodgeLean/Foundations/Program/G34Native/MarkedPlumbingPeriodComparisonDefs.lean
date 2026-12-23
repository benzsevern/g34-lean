module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportComparison
public import HodgeLean.Foundations.Program.G34Native.RetainedCoverComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlotConstancy

@[expose] public section

noncomputable section
open Set Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
/-- Select a labelled punctured lift from the comparison of the actual retained covers.
Source: `marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy` and
`markedPlumbing_simultaneousConjugacy`. -/
def markedPlumbingPeriodPuncturedLift (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (t : ↥(Slit e)) :
    let F := markedPlumbingTransportedFamily e he t
    let D := markedPlumbingSelectedCover e he t
    {A : F.puncturedSurface ≃ₜ D.puncturedSurface //
      (∀ z, (D.puncturedMap (A z)).val = (F.puncturedMap z).val) ∧
      ∀ (g : PrintedReflectionGroup) z, A (g • z) = g • A z} :=
  let h := (marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy e he).mpr
    (markedPlumbing_simultaneousConjugacy e he) t
  ⟨h.choose, h.choose_spec⟩

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :=
  (markedPlumbingPeriodPuncturedLift e he t).property.2

set_option maxHeartbeats 400000 in
/-- Extend that same punctured lift over the branch fibres.
Source: `compact_cover_extend_labelled`. -/
def markedPlumbingPeriodLift (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    let F := markedPlumbingTransportedFamily e he t
    let D := markedPlumbingSelectedCover e he t
    let A := (markedPlumbingPeriodPuncturedLift e he t).val
    {E : F.C ≃ₜ D.C //
      (∀ z : F.puncturedSurface, E z.val = (A z).val) ∧
      (∀ x, D.map (E x) = F.map x) ∧
      ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x} :=
  let F := markedPlumbingTransportedFamily e he t
  let D := markedPlumbingSelectedCover e he t
  let A := markedPlumbingPeriodPuncturedLift e he t
  let h := (compact_cover_extend_labelled F D A.val A.property.1 A.property.2).exists
  ⟨h.choose, h.choose_spec⟩

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :=
  (markedPlumbingPeriodLift e he t).property.1

end HodgeLean.Foundations.Program.G34Native
