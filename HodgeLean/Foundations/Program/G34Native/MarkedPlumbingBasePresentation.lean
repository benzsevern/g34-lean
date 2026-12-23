module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.OrderedBranchPresentation
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverFamily

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

noncomputable section

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

/-- One reference marking on the actual selected cover, including its sheet.
Source: `MarkedCoverFamily.reference_slit_presentation`. -/
def markedPlumbingReferenceCoverData :
    NielsenPeripheralCoverExport.RetainsData (markedPrintedCover printedCoverBase)
      (fun b y γ ↦ MarkedCoverSlitPresentation.ReferenceSlits (Set.range b) y γ) :=
  Classical.choice (by
    obtain ⟨y, x, γ, hp, hu, hm, hper, hs⟩ := MarkedCoverFamily.reference_slit_presentation
    exact ⟨⟨y, x, γ, (fun j ↦ (hper j).choose), hp, hu, hm,
      (fun j ↦ (hper j).choose_spec), hs⟩⟩)

example :
    markedPlumbingReferenceCoverData.x.val ∈
      (markedPrintedCover printedCoverBase).puncturedMap ⁻¹' {markedPlumbingReferenceCoverData.y} :=
  markedPlumbingReferenceCoverData.x.property

/-- Cast the one reference marking to the cover-free chart source.
Source: `markedPrintedCover_marking` and `marked_plumbing_base_branches_reference`. -/
def markedPlumbingReferencePresentation (e : Fin 17 → ℕ) :
    OrderedBranchPresentation (markedPlumbingBaseBranches e (markedPlumbingBaseReference e)) :=
  let d := markedPlumbingReferenceCoverData
  let h : (markedPrintedCover printedCoverBase).branch =
      markedPlumbingBaseBranches e (markedPlumbingBaseReference e) :=
    (markedPrintedCover_marking printedCoverBase).2.trans
      (marked_plumbing_base_branches_reference e).symm
  h ▸ ⟨d.y, d.gamma, d.prod_eq, d.universal, d.lassos, d.lasso_class⟩

example (e : Fin 17 → ℕ) :
    (List.ofFn (markedPlumbingReferencePresentation e).gamma).prod = 1 :=
  (markedPlumbingReferencePresentation e).prod_eq

/-- Supply the exporter presentation from the cover-free slit chart.
Source: `markedPlumbingBaseChart` and `OrderedBranchPresentation.move`. -/
def markedPlumbingBasePresentation (e : Fin 17 → ℕ) (t : ↥(Slit e)) :
    OrderedBranchPresentation (markedPlumbingBaseBranches e t) := by
  let p := markedPlumbingSlitPath e (markedPlumbingBaseReference e).property t
  let a (u : unitInterval) (k : Fin 20) :=
    MarkedPlumbingAtlasDefs.plumbingPosition (fun i ↦ (p u).val i ^ e i)
      k.val (MarkedPlumbingAtlasDefs.plumbingChain k)
  have ha : Continuous a := continuous_pi fun k ↦
    (MarkedPlumbingAtlasDefs.plumbingPosition_continuous k.val
      (MarkedPlumbingAtlasDefs.plumbingChain k)).comp
      (continuous_pi fun i ↦
        (((continuous_apply i).comp continuous_subtype_val).comp p.continuous).pow (e i))
  exact (markedPlumbingReferencePresentation e).move (markedPlumbingBaseChart e) p a ha
    (fun u i k h ↦ markedPlumbingBaseBranches_injective e (p u)
      (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) h)) (fun _ _ ↦ rfl)

example (e : Fin 17 → ℕ) (t : ↥(Slit e)) (j : Fin 20) :
    (markedPlumbingBasePresentation e t).gamma j =
      (markedPlumbingReferencePresentation e).mappedGamma (markedPlumbingBaseChart e) j :=
  rfl

end

end HodgeLean.Foundations.Program.G34Native
