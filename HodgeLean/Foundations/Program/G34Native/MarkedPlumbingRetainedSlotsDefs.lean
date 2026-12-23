module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers

@[expose] public section

noncomputable section
open Set Topology HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)
local notation "D" => markedPlumbingSelectedCover
local notation "ref" => markedPlumbingSlitReference

/-- Retain the single source marking used by the cover-free chart.
Source: `markedPlumbingReferenceCoverData` and `marked_root_plumbing_selector_reference`. -/
def markedPlumbingRetainedReference (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    NielsenPeripheralCoverExport.RetainsData (D e he (ref e he))
      (fun b y γ ↦ MarkedCoverSlitPresentation.ReferenceSlits (Set.range b) y γ) :=
  have h : D e he (ref e he) = markedPrintedCover printedCoverBase :=
    congrArg markedPrintedCover
      (marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property)
  h.symm ▸ markedPlumbingReferenceCoverData

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    (List.ofFn (markedPlumbingRetainedReference e he).gamma).prod = 1 :=
  (markedPlumbingRetainedReference e he).prod_eq

/-- Read the sheet and basis from the powered selector's export, using the stored reference
marking on its legacy fibre.
Source: `markedRootPlumbingSelector` and `NielsenCoverIndex.suppliedCover`. -/
def markedPlumbingSelectedRetained (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    NielsenPeripheralCoverExport.RetainsData (D e he t) (fun _ _ _ ↦ True) := by
  classical
  by_cases ht : t.val = 1
  · have ht' : t = ref e he := Subtype.ext ht
    subst t
    exact { markedPlumbingRetainedReference e he with presentation := trivial }
  · let s := markedRootPlumbingSelector e t
    let p := markedPlumbingBasePresentation e t
    let data := NielsenCoverIndex.suppliedCover (by decide) printedMonodromy_nielsen
      printedMonodromy_nontrivial s p
    have h : D e he t = data.1.val := by
      have hp : s.presentation = some p := by
        simp only [s, markedRootPlumbingSelector, if_neg ht, p]
      change s.markedCover _ _ _ = _
      simp only [NielsenCoverIndex.markedCover, hp, data]
    exact h.symm ▸ data.2

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    (markedPlumbingSelectedRetained e he t).x.val ∈
      (D e he t).puncturedMap ⁻¹' {(markedPlumbingSelectedRetained e he t).y} :=
  (markedPlumbingSelectedRetained e he t).x.property

end HodgeLean.Foundations.Program.G34Native
