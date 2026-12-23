module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactPrintedDeckDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeck
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeckDefs

public section

noncomputable section

open Filter HodgeLean.Foundations.Library.Hurwitz
open Path.Homotopic.Quotient (trans_assoc trans_refl symm_trans refl_trans)

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter includeCentre
  referenceConfiguration sheetSubgroup)

local notation "StaticLoop" => FundamentalGroup
  (GaloisCurveCover.puncturedBase (centreCover referenceParameter))
  (centreInfinity referenceParameter)

local notation "ι₀" => FundamentalGroup.map (includeCentre referenceParameter)
  (centreInfinity referenceParameter)
private abbrev referenceCovering :=
  (centreCover referenceParameter).puncturedMap_isQuotientCoveringMap

private abbrev referenceMonodromy :=
  referenceCovering.fundamentalGroupToMulOpposite printedInfinityLift

private theorem loop_label (g : PrintedReflectionGroup) :
    referenceMonodromy (printedStaticLoop g) = MulOpposite.op g :=
  Classical.choose_spec ((centreCover referenceParameter).puncturedMonodromy_surjective
    (centreInfinity referenceParameter) printedInfinityLift (MulOpposite.op g))

private theorem prefix_eq_of_label (l k : StaticLoop)
    (h : referenceMonodromy l = referenceMonodromy k) :
    (globalDeck (ι₀ l) : MarkedFullBaseGlobalSheet.Total → _) = globalDeck (ι₀ k) := by
  have hd : k⁻¹ * l ∈ referenceMonodromy.ker := by
    change referenceMonodromy (k⁻¹ * l) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [referenceCovering.ker_fundamentalGroupToMulOpposite printedInfinityLift] at hd
  have hm : (ι₀ k)⁻¹ * ι₀ l ∈ sheetSubgroup := by
    rw [← map_inv, ← map_mul, MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
    exact Subgroup.subset_normalClosure (Or.inl ⟨k⁻¹ * l, hd, rfl⟩)
  funext x
  induction x using Quot.ind with
  | mk p =>
    change PathSubgroupCover.sheet sheetSubgroup ((ι₀ l).toPath.trans p.2) =
      PathSubgroupCover.sheet sheetSubgroup ((ι₀ k).toPath.trans p.2)
    symm
    apply Quot.sound
    refine ⟨rfl, (ι₀ k)⁻¹ * ι₀ l, hm, ?_⟩
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    change (ι₀ l).toPath.trans p.2 =
      ((ι₀ l).toPath.trans (ι₀ k).toPath.symm).trans ((ι₀ k).toPath.trans p.2)
    symm
    calc
      _ = (ι₀ l).toPath.trans
          ((ι₀ k).toPath.symm.trans ((ι₀ k).toPath.trans p.2)) :=
        trans_assoc _ _ _
      _ = (ι₀ l).toPath.trans
          (((ι₀ k).toPath.symm.trans (ι₀ k).toPath).trans p.2) :=
        congrArg (ι₀ l).toPath.trans (trans_assoc _ _ _).symm
      _ = _ := congrArg (ι₀ l).toPath.trans
        ((congrArg (fun a ↦ a.trans p.2) (symm_trans (ι₀ k).toPath)).trans (refl_trans p.2))

private theorem static_sheet_eq_of_label (l k : StaticLoop)
    (h : referenceMonodromy l = referenceMonodromy k) :
    PathSubgroupCover.sheet sheetSubgroup (ι₀ l).toPath =
      PathSubgroupCover.sheet sheetSubgroup (ι₀ k).toPath := by
  let r := Path.Homotopic.Quotient.refl referenceConfiguration
  have hs : PathSubgroupCover.sheet sheetSubgroup ((ι₀ l).toPath.trans r) =
      PathSubgroupCover.sheet sheetSubgroup ((ι₀ k).toPath.trans r) :=
    congrFun (prefix_eq_of_label l k h) (PathSubgroupCover.sheet sheetSubgroup r)
  exact (congrArg (PathSubgroupCover.sheet sheetSubgroup) (trans_refl (ι₀ l).toPath)).symm.trans
    (hs.trans (congrArg (PathSubgroupCover.sheet sheetSubgroup) (trans_refl (ι₀ k).toPath)))

theorem compactDeck_of_printedStaticLabel_aux (l : StaticLoop) (x : Total) :
    compactDeck (FundamentalGroup.map (includeCentre referenceParameter)
      (centreInfinity referenceParameter) l) x = printedCompactDeck (printedStaticLabel l) x := by
  have he := prefix_eq_of_label l (printedStaticLoop (printedStaticLabel l))
    (loop_label (printedStaticLabel l)).symm
  change compactDeck (ι₀ l) x = compactDeck (ι₀ (printedStaticLoop (printedStaticLabel l))) x
  refine Quotient.inductionOn x ?_
  intro y
  apply Quotient.sound
  change pointLabel (deckPiece (ι₀ l) y) =
    pointLabel (deckPiece (ι₀ (printedStaticLoop (printedStaticLabel l))) y)
  let mapLabel (f : MarkedFullBaseGlobalSheet.Total → MarkedFullBaseGlobalSheet.Total) :=
    (pointLabel y).map f (fun (b, j, L) ↦ (b, j, Filter.map f L))
  exact (deckPiece_label (ι₀ l) y).trans
    ((congrArg mapLabel he).trans
      (deckPiece_label (ι₀ (printedStaticLoop (printedStaticLabel l))) y).symm)

theorem printedCompactDeck_referenceSheet_aux (g h : PrintedReflectionGroup) :
    printedCompactDeck g (printedReferenceSheet h) = printedReferenceSheet (g * h) := by
  let l := printedStaticLoop h * printedStaticLoop g
  have hl : printedStaticLabel l = g * h := by
    change (referenceMonodromy (printedStaticLoop h * printedStaticLoop g)).unop = _
    rw [map_mul, loop_label, loop_label] <;> rfl
  have he := static_sheet_eq_of_label l (printedStaticLoop (g * h))
    ((congrArg MulOpposite.op hl).trans (loop_label (g * h)).symm)
  rw [show ι₀ l = ι₀ (printedStaticLoop h) * ι₀ (printedStaticLoop g)
    from map_mul _ _ _] at he
  exact congrArg (fun s ↦ attach (.inl s)) he

#print axioms compactDeck_of_printedStaticLabel_aux
#print axioms printedCompactDeck_referenceSheet_aux

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
