module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromyProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransport
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindowChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalChecks

/-! Implication from the retained centre marking and global path quotient to
the equivariant punctured transport for the printed common window. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration sheetSubgroup)
open MarkedFullBaseDescent (infinitySection)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseReferenceMonodromy

set_option quotPrecheck false in
local notation "Fibre(" b ")" => FundamentalGroup (centreCover b).puncturedBase (centreInfinity b)
local notation "ι(" b ")" => FundamentalGroup.map (includeCentre b) (centreInfinity b)
set_option quotPrecheck false in
local notation "m(" b ", " x ")" =>
  (GaloisCurveCover.puncturedMap_isQuotientCoveringMap (centreCover b)).fundamentalGroupToMulOpposite x
local notation "s" => FundamentalGroup.map infinitySection referenceParameter

open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)

section BasedReturn

local notation "b₀" => referenceParameter

set_option quotPrecheck false in
local notation "retainedReference" =>
  ((MarkedFullBaseGlobalSheet.centreIndex b₀).suppliedCover (by decide : 2 ≤ 20)
    printedMonodromy_nielsen printedMonodromy_nontrivial
    (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation b₀)).2

/-- One lift labels the actual powered Appendix tuple in printed order.
Source: `NielsenCoverIndex.suppliedCover`, `poweredAppendixClasses` and G34 v1.5, Appendix A. -/
theorem reference_appendix_label_marking
    (q : Path.Homotopic.Quotient (retainedReference).y (centreInfinity b₀))
    (hγ : ∀ j : Fin 20, ((retainedReference).gamma j.rev).toPath.trans q =
      q.trans (poweredAppendixClasses j).toPath) :
    ∃ x : (centreCover b₀).puncturedMap ⁻¹' {centreInfinity b₀},
      ∀ j : Fin 20, m(b₀, x) (poweredAppendixClasses j) = MulOpposite.op (printedMonodromy j) :=
  reference_appendix_label_marking_aux q hγ

/-- Compare all reversed retained generators to the actual Appendix lassos at infinity.
Source: `MarkedFullBaseE2Marking.reference_export_reversed_classes`. -/
theorem printed_reference_comparison_path :
    ∃ q : Path.Homotopic.Quotient (retainedReference).y (centreInfinity b₀),
      ∀ j : Fin 20, ((retainedReference).gamma j.rev).toPath.trans q =
        q.trans (poweredAppendixClasses j).toPath :=
  printed_reference_comparison_path_aux

#print axioms printed_reference_comparison_path

-- This example uses only the component of hγ at index 12.
set_option maxHeartbeats 400000 in
example
    (q : Path.Homotopic.Quotient (retainedReference).y (centreInfinity b₀))
    (hγ : ((retainedReference).gamma (12 : Fin 20).rev).toPath.trans q =
      q.trans (poweredAppendixClasses 12).toPath) :
    let d := retainedReference
    let cover := (centreCover b₀).puncturedMap_isQuotientCoveringMap
    let x := cover.isCoveringMap.monodromy q d.x
    m(b₀, x) (poweredAppendixClasses 12) = MulOpposite.op (printedGenerator 6) ∧
    MulOpposite.op (printedMonodromy 12) = MulOpposite.op (printedGenerator 6) ∧
    MulOpposite.op (printedMonodromy 12) ≠ 1 ∧
    cover.fundamentalGroupToMulOpposite d.x (d.gamma 12) ≠
      MulOpposite.op (printedGenerator 6) := by
  dsimp only
  let d := retainedReference
  let cover := (centreCover b₀).puncturedMap_isQuotientCoveringMap
  let cov := cover.isCoveringMap
  let x := cov.monodromy q d.x
  have hroot (j : Fin 20) : (centreCover b₀).root j = printedMonodromy j :=
    congrFun (markedPrintedCover_marking (MarkedFullBaseGlobalSheet.centreIndex b₀)).1 j
  refine ⟨?_, rfl, ?_, ?_⟩
  · apply cover.fundamentalGroupToMulOpposite_apply_eq_iff.mpr
    have hr := (retainedReference).monodromy (12 : Fin 20).rev
    rw [Fin.rev_rev] at hr
    have hd := hr.trans (congrArg MulOpposite.op (hroot 12))
    have hdeck : cover.toPermFiber d.y (printedGenerator 6) d.x =
        cov.monodromy (d.gamma (12 : Fin 20).rev).toPath d.x :=
      Subtype.ext (cover.fundamentalGroupToMulOpposite_apply_eq_iff.mp hd)
    have hsq := congrArg (fun path ↦ cov.monodromy path d.x) hγ
    change cov.monodromy ((d.gamma (12 : Fin 20).rev).toPath.trans q) d.x =
      cov.monodromy (q.trans (poweredAppendixClasses 12).toPath) d.x at hsq
    have hlift : cover.toPermFiber (centreInfinity b₀) (printedGenerator 6) x =
        cov.monodromy (poweredAppendixClasses 12).toPath x := by
      calc
        cover.toPermFiber (centreInfinity b₀) (printedGenerator 6) x =
            cov.monodromy q (cover.toPermFiber d.y (printedGenerator 6) d.x) :=
          (cover.monodromy_toPermFiber (γ := q) (g := printedGenerator 6) (e := d.x)).symm
        _ = cov.monodromy q (cov.monodromy (d.gamma (12 : Fin 20).rev).toPath d.x) :=
          congrArg (cov.monodromy q) hdeck
        _ = cov.monodromy ((d.gamma (12 : Fin 20).rev).toPath.trans q) d.x :=
          (cov.monodromy_trans_apply (d.gamma (12 : Fin 20).rev).toPath q d.x).symm
        _ = cov.monodromy (q.trans (poweredAppendixClasses 12).toPath) d.x := hsq
        _ = cov.monodromy (poweredAppendixClasses 12).toPath x :=
          cov.monodromy_trans_apply q (poweredAppendixClasses 12).toPath d.x
    exact congrArg Subtype.val hlift
  · intro h
    exact printedMonodromy_nontrivial 12 (MulOpposite.op_injective h)
  · have hu := (retainedReference).monodromy (12 : Fin 20)
    have hu' := hu.trans (congrArg MulOpposite.op (hroot (12 : Fin 20).rev))
    intro he
    have h := hu'.symm.trans he
    have hm := congrArg (fun g : PrintedReflectionGroup ↦ printedMatrix g 0 0)
      (MulOpposite.op_injective h)
    change g34h_refl skelg34_omega 3 0 0 = g34h_refl skelg34_omega 6 0 0 at hm
    simp only [g34h_refl, g34h_rootNorm_eq _ g34h_omega_sq_add] at hm
    norm_num [g34h_root, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at hm

-- Evaluate the actual lift at the asymmetric slot used in the preceding check.
example :
    ∃ x : (centreCover b₀).puncturedMap ⁻¹' {centreInfinity b₀},
      m(b₀, x) (poweredAppendixClasses 12) = MulOpposite.op (printedGenerator 6) := by
  obtain ⟨q, hq⟩ := printed_reference_comparison_path
  obtain ⟨x, hx⟩ := reference_appendix_label_marking q hq
  exact ⟨x, hx 12⟩

-- Fix the multiplication type before elaborating the two based loops.
local infixl:70 " *ₜ " =>
  @Mul.mul (FundamentalGroup MarkedFullBaseDescent.Configuration referenceConfiguration) _

/-- Return the actual powered Appendix generator after conjugation along the infinity section.
Source: G34 v1.5, Lemma 8.2 and Appendix A, and
`MarkedFullBaseTransportedSlitsChecks.poweredAppendixClasses`. -/
theorem printed_reference_based_return
    (x : (centreCover b₀).puncturedMap ⁻¹' {centreInfinity b₀})
    (hmark : ∀ j : Fin 20,
      m(b₀, x) (poweredAppendixClasses j) = MulOpposite.op (printedMonodromy j)) :
    ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
      ∃ a : Fibre(b₀),
        ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
        m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j) :=
  printed_reference_based_return_aux x hmark

/-- Compare a reference vertical loop with its representative after the section path.
Source: `reference_reflection_hdescent` and `infinityPath`. -/
theorem printed_fibre_based_transport_reference
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j)) :
    ∀ l : Fibre(b₀), ∃ k : Fibre(b₀),
      (infinityPath b₀).trans (l.toPath.map (includeCentre b₀)) =
        (ι(b₀) k).toPath.trans (infinityPath b₀) ∧
      m(b₀, printedInfinityLift) l = m(b₀, printedInfinityLift) k :=
  printed_fibre_based_transport_reference_aux hreturn

example
    (q : Path.Homotopic.Quotient (retainedReference).y (centreInfinity b₀))
    (hγ : ∀ j : Fin 20, ((retainedReference).gamma j.rev).toPath.trans q =
      q.trans (poweredAppendixClasses j).toPath)
    (l : Fibre(b₀)) :
    ∃ k : Fibre(b₀),
      (infinityPath b₀).trans (l.toPath.map (includeCentre b₀)) =
        (ι(b₀) k).toPath.trans (infinityPath b₀) ∧
      m(b₀, printedInfinityLift) l = m(b₀, printedInfinityLift) k := by
  obtain ⟨x, hmark⟩ := reference_appendix_label_marking q hγ
  exact printed_fibre_based_transport_reference (printed_reference_based_return x hmark) l

/-- The anchored path quotient reads the monodromy labels of the retained centre covers.
Source: `reference_reflection_hdescent`, `reference_sheet_subgroup_eq_stabilizer`,
`printed_reference_based_return`, the selected-path comparison and
`PathSubgroupCover.sheet_eq_iff`. -/
theorem printed_fibre_monodromy_agreement
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j))
    (htransport : ∀ b : boundary_punctured 17, b ≠ b₀ →
      ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
        ∀ l : Fibre(b), ∃ k : Fibre(b₀),
          (infinityPath b).trans (l.toPath.map (includeCentre b)) =
            (ι(b₀) k).toPath.trans (infinityPath b) ∧
          m(b, x) l = m(b₀, printedInfinityLift) k) : PrintedFibreMonodromyAgreement :=
  printed_fibre_monodromy_agreement_aux hreturn htransport

example
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j))
    (htransport : ∀ b : boundary_punctured 17, b ≠ b₀ →
      ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
        ∀ l : Fibre(b), ∃ k : Fibre(b₀),
          (infinityPath b).trans (l.toPath.map (includeCentre b)) =
            (ι(b₀) k).toPath.trans (infinityPath b) ∧
          m(b, x) l = m(b₀, printedInfinityLift) k) :
    TopologicalCoverFamily centreCover :=
  printedCommonWindowFamily global_projection_isCoveringMap
    (h := printed_fibre_monodromy_agreement hreturn htransport)

example
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j))
    (htransport : ∀ b : boundary_punctured 17, b ≠ b₀ →
      ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
        ∀ l : Fibre(b), ∃ k : Fibre(b₀),
          (infinityPath b).trans (l.toPath.map (includeCentre b)) =
            (ι(b₀) k).toPath.trans (infinityPath b) ∧
          m(b, x) l = m(b₀, printedInfinityLift) k)
    {b c : boundary_punctured 17}
    (T : CoverConfigurationTrivialization centreCover b) (p : Path b c) :
    ∃ Φ : C((centreCover b).puncturedSurface, (centreCover c).puncturedSurface),
      (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (centreCover c).puncturedMap (Φ z) = T.move c ((centreCover b).puncturedMap z) :=
  printedWindowPuncturedTransportGlobalCoverAudit
    (hmono := printed_fibre_monodromy_agreement hreturn htransport) T p

namespace MarkedCompactFibreMonodromyProofs

open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (centre_branch)
local notation "selectedPath" =>
  MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreSelectedPath
local notation "complementChange" =>
  MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.complementChange

local notation "B" => boundary_punctured 17
local notation "branches" c => (fun j : Fin 20 ↦ (position c j : OnePoint ℂ))

/-- Read the actual infinity path as both horizontal edges of the chart square.
Source: `BranchConfigurationChart.chart_fibre` and `peripheral_path_square_boundary`. -/
theorem printed_fibre_selected_path_square (b : B)
    (T : BranchConfigurationChart (fun t : unitInterval ↦ branches (selectedPath b t)) 0)
    (hinfty : ∀ (t : unitInterval) z,
      z.val = OnePoint.infty → (T.move t z).val = OnePoint.infty) :
    let p := selectedPath b
    let E := (complementChange ((centre_branch b₀).trans (congrArg (fun c ↦ branches c)
      p.source).symm)).trans ((T.move 1).trans
        (complementChange ((congrArg (fun c ↦ branches c) p.target).trans (centre_branch b).symm)))
    ∃ hE : E (centreInfinity b₀) = centreInfinity b,
      ∀ k : Fibre(b₀),
        (infinityPath b).trans
          ((FundamentalGroup.mapOfEq ⟨E, E.continuous⟩ hE k).toPath.map (includeCentre b)) =
          (ι(b₀) k).toPath.trans (infinityPath b) :=
  printed_fibre_selected_path_square_aux b T hinfty

example (b : B)
    (T : BranchConfigurationChart (fun t : unitInterval ↦ branches (selectedPath b t)) 0)
    (hinfty : ∀ (t : unitInterval) z,
      z.val = OnePoint.infty → (T.move t z).val = OnePoint.infty) :
    let p := selectedPath b
    let E := (complementChange ((centre_branch b₀).trans (congrArg (fun c ↦ branches c)
      p.source).symm)).trans ((T.move 1).trans
        (complementChange ((congrArg (fun c ↦ branches c) p.target).trans (centre_branch b).symm)))
    ∃ hE : E (centreInfinity b₀) = centreInfinity b,
      ∀ k : Fibre(b₀),
        (infinityPath b).trans
          ((FundamentalGroup.mapOfEq ⟨E, E.continuous⟩ hE k).toPath.map (includeCentre b)) =
          (ι(b₀) k).toPath.trans (infinityPath b) :=
  printed_fibre_selected_path_square b T hinfty

/-- The selected infinity-fixed chart compares both the based paths and their named deck labels.
Source: `centre_selected_path_chart`, `comparison_over_chart` and covering-map path lifting. -/
theorem printed_fibre_selected_path_transport
    (b : B) (hb : b ≠ b₀) :
    ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
      ∀ l : Fibre(b), ∃ k : Fibre(b₀),
        (infinityPath b).trans (l.toPath.map (includeCentre b)) =
          (ι(b₀) k).toPath.trans (infinityPath b) ∧
        m(b, x) l = m(b₀, printedInfinityLift) k :=
  printed_fibre_selected_path_transport_aux b hb

example
    (b : B) (hb : b ≠ b₀) :
    ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
      ∀ l : Fibre(b), ∃ k : Fibre(b₀),
        (infinityPath b).trans (l.toPath.map (includeCentre b)) =
          (ι(b₀) k).toPath.trans (infinityPath b) ∧
        m(b, x) l = m(b₀, printedInfinityLift) k :=
  printed_fibre_selected_path_transport b hb

end MarkedCompactFibreMonodromyProofs

/-- The selected centre covers and the global sheet quotient have the same named monodromy.
Source: `printed_reference_comparison_path` and `centre_selected_path_chart`. -/
theorem printed_fibre_monodromy_agreement_actual : PrintedFibreMonodromyAgreement := by
  obtain ⟨q, hq⟩ := printed_reference_comparison_path
  obtain ⟨x, hx⟩ := reference_appendix_label_marking q hq
  exact printed_fibre_monodromy_agreement (printed_reference_based_return x hx)
    MarkedCompactFibreMonodromyProofs.printed_fibre_selected_path_transport

/-- Equivariant punctured transport for the actual printed centre family.
Source: `printedCommonWindowFamily` and `punctured_cover_maps_of_total_covering`. -/
theorem printedWindowPuncturedTransport
    {b c : boundary_punctured 17}
    (T : CoverConfigurationTrivialization centreCover b) (p : Path b c) :
    ∃ Φ : C((centreCover b).puncturedSurface, (centreCover c).puncturedSurface),
      (∀ (g : PrintedReflectionGroup) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (centreCover c).puncturedMap (Φ z) = T.move c ((centreCover b).puncturedMap z) := by
  let F : TopologicalCoverFamily centreCover :=
    printedCommonWindowFamily global_projection_isCoveringMap printed_fibre_monodromy_agreement_actual
  have hcoords (x : Total) : baseMap x = (F.projection x, F.sphere x) := rfl
  have hF : IsCoveringMap (puncturedConfigurationMap F) :=
    puncturedConfigurationMap_isCoveringMap_of_compact_total F (Homeomorph.refl Total)
      hcoords global_projection_isCoveringMap
  exact punctured_cover_maps_of_total_covering F hF T p

#print axioms printed_fibre_monodromy_agreement_actual
#check printedWindowPuncturedTransport
#print axioms printedWindowPuncturedTransport

end BasedReturn

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
