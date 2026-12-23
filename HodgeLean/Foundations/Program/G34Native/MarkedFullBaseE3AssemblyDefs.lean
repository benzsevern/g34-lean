module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
public import HodgeLean.Foundations.Program.G34Native.NielsenPeripheralCoverExport

public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE3Assembly

open MarkedFullBaseGlobalSheet

/-- View the target marked sheet over the image of the source basepoint.
Source: `NielsenPeripheralCoverExport.RetainsData.x` and the basepoint equality. -/
@[expose] def retainedSheetOverMove
    {G : Type} [Group G] [Finite G] {r : ℕ} {C D : GaloisCurveCover G r}
    {P Q : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop}
    (d : NielsenPeripheralCoverExport.RetainsData C P)
    (d' : NielsenPeripheralCoverExport.RetainsData D Q)
    (e : C.puncturedBase ≃ₜ D.puncturedBase) (hbase : e d.y = d'.y) :
    D.puncturedMap ⁻¹' {e d.y} :=
  ⟨d'.x.val, (show D.puncturedMap d'.x.val = d'.y from d'.x.property).trans hbase.symm⟩

example {G : Type} [Group G] [Finite G] {r : ℕ} {C D : GaloisCurveCover G r}
    {P Q : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop}
    (d : NielsenPeripheralCoverExport.RetainsData C P)
    (d' : NielsenPeripheralCoverExport.RetainsData D Q)
    (e : C.puncturedBase ≃ₜ D.puncturedBase) (hbase : e d.y = d'.y) :
    (retainedSheetOverMove d d' e hbase).val = d'.x.val := rfl

/-- Use the stored export of the selected powered cover.
Source: `centreIndex`, `centreCover` and `NielsenCoverIndex.suppliedCover`. -/
def centreRetains (c : boundary_punctured 17) :
    NielsenPeripheralCoverExport.RetainsData (centreCover c) (fun _ _ _ ↦ True) :=
  ((centreIndex c).suppliedCover (by decide : 2 ≤ 20) printedMonodromy_nielsen
    printedMonodromy_nontrivial (MarkedFullBaseGlobalSheetDefs.centrePresentation c)).2

example (c : boundary_punctured 17) :
    (centreRetains c).y = (MarkedFullBaseGlobalSheetDefs.centrePresentation c).y := rfl

set_option maxHeartbeats 400000 in
/-- Restrict the inverse of the tracked endpoint to the two actual punctured bases.
Source: `centre_branch` and `Homeomorph.subtype`. -/
def centredBaseMove (c : boundary_punctured 17)
    (T : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hT : ∀ j, T ((centreCover referenceParameter).branch j) = (centreCover c).branch j) :
    (centreCover c).puncturedBase ≃ₜ (centreCover referenceParameter).puncturedBase :=
  (T.subtype (fun z ↦ by
    change (z ∉ Set.range (centreCover referenceParameter).branch) ↔
      (T z ∉ Set.range (centreCover c).branch)
    symm
    apply not_congr
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, T.injective ((hT j).trans hj)⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (hT j).symm.trans (congrArg T hj)⟩)).symm

example (c : boundary_punctured 17) (T : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hT : ∀ j, T ((centreCover referenceParameter).branch j) = (centreCover c).branch j)
    (z : (centreCover c).puncturedBase) :
    (centredBaseMove c T hT z).val = T.symm z.val := rfl

local notation "e" => markedRootPlumbingExponent
local notation "slitParameter(" c ", " hc ")" =>
  (Subtype.mk (fun j ↦ (markedRootPlumbingRadius : ℂ) * (Subtype.val (c : boundary_punctured 17)) j)
    (marked_root_plumbing_radius_mem e c hc) :
      marked_smoothing_domain (markedRootPlumbingChart e))

set_option maxHeartbeats 400000 in
/-- The tracked sphere endpoint for the actual retained presentation.
Source: `markedPlumbingBaseChart` and `centrePresentationPathEndpoint`. -/
@[no_expose] def retainedCentreEndpoint (c : boundary_punctured 17) :
    {T : OnePoint ℂ ≃ₜ OnePoint ℂ //
      ∀ j, T ((centreCover referenceParameter).branch j) = (centreCover c).branch j} := by
  classical
  letI := boundary_punctured_pathConnectedSpace 17
  by_cases hc : ∀ j, 0 < (c.val j).re
  · let E := markedPlumbingBaseAmbient e
    let r := slitParameter(referenceParameter, marked_root_plumbing_reference_pos)
    let t := slitParameter(c, hc)
    let F := BranchConfigurationChart.sphereFibre E.val E.property.1
    refine ⟨(F r).symm.trans (F t), fun j ↦ ?_⟩
    rw [centre_branch referenceParameter, centre_branch c]
    have hr : F r (markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j) =
        markedPlumbingBaseBranches e r j :=
      congrArg Prod.snd (E.property.2.2 r j)
    have ht : F t (markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j) =
        markedPlumbingBaseBranches e t j :=
      congrArg Prod.snd (E.property.2.2 t j)
    change F t ((F r).symm (markedPlumbingBaseBranches e r j)) =
      markedPlumbingBaseBranches e t j
    rw [← hr, Homeomorph.symm_apply_apply, ht]
  · let T := MarkedFullBaseGlobalSheetDefs.centrePresentationPathEndpoint
      (PathConnectedSpace.somePath referenceParameter c)
    refine ⟨T.val, fun j ↦ ?_⟩
    rw [centre_branch referenceParameter, centre_branch c]
    exact T.property j

example (c : boundary_punctured 17) :
    (retainedCentreEndpoint c).val ((centreCover referenceParameter).branch 0) =
      (centreCover c).branch 0 :=
  (retainedCentreEndpoint c).property 0

/-- The base move for the comparison of the two retained covers.
Source: `retainedCentreEndpoint` and `centredBaseMove`. -/
@[expose] def retainedCentredBaseMove (c : boundary_punctured 17) :
    (centreCover c).puncturedBase ≃ₜ (centreCover referenceParameter).puncturedBase :=
  centredBaseMove c (retainedCentreEndpoint c).val (retainedCentreEndpoint c).property

example (c : boundary_punctured 17) (z : (centreCover c).puncturedBase) :
    (retainedCentredBaseMove c z).val = (retainedCentreEndpoint c).val.symm z.val := rfl

set_option maxHeartbeats 400000 in
/-- The inverse retained move sends the exported centre basepoint to the reference basepoint.
Source: `MarkedFullBaseGlobalSheetDefs.centrePresentation_y_over_path`. -/
theorem retained_centre_basepoint_match (c : boundary_punctured 17) :
    retainedCentredBaseMove c (centreRetains c).y = (centreRetains referenceParameter).y := by
  apply Subtype.ext
  change (retainedCentreEndpoint c).val.symm (centreRetains c).y.val =
    (centreRetains referenceParameter).y.val
  apply (retainedCentreEndpoint c).val.injective
  rw [Homeomorph.apply_symm_apply]
  letI := boundary_punctured_pathConnectedSpace 17
  have hy := MarkedFullBaseGlobalSheetDefs.centrePresentation_y_over_path c
  by_cases hc : ∀ j, 0 < (c.val j).re
  · unfold retainedCentreEndpoint
    rw [dif_pos hc]
    exact congrArg Subtype.val (hy.2 hc)
  · unfold retainedCentreEndpoint
    rw [dif_neg hc]
    exact hy.1 hc

#print axioms retained_centre_basepoint_match

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE3Assembly
