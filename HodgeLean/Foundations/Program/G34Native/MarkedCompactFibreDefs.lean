module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactPrintedDeck
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsFullDefs

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet
  (centreCover centreInfinity includeCentre referenceParameter referenceConfiguration sheetSubgroup)
open MarkedFullBaseDescent (infinitySection)

local notation "B" => boundary_punctured 17

/-- The compact total restricted to one parameter.
Source: the first coordinate of `baseMap`. -/
abbrev CompactFibre (b : B) := {y : Total // (baseMap y).1 = b}

example (b : B) {y : Total} (hy : (baseMap y).1 = b) :
    ((⟨y, hy⟩ : CompactFibre b).val, (baseMap y).1) = (y, b) :=
  Prod.ext rfl hy

/-- Travel from the reference parameter along the infinity section.
Source: `centreSelectedPath` and `infinitySection`. -/
@[expose] def infinityPath (b : B) :
    Path.Homotopic.Quotient referenceConfiguration (infinitySection b) :=
  (Path.Homotopic.Quotient.mk
    (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreSelectedPath b)).map infinitySection

-- Checks the parameter of the resulting infinity sheet.
example (b : B) :
    (baseMap (attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath b))))).1 = b := rfl

/-- Compare named deck labels for every loop in each vertical punctured sphere.
The point over infinity fixes which printed labelling is compared.
Source: `PathSubgroupCover.sheet` and `GaloisCurveCover.puncturedMap_isQuotientCoveringMap`. -/
@[expose] def PrintedFibreMonodromyAgreement : Prop :=
  ∀ b : B, ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
    ∀ (l : FundamentalGroup (centreCover b).puncturedBase (centreInfinity b))
      (g : PrintedReflectionGroup),
      (attach (.inl (PathSubgroupCover.sheet sheetSubgroup
          ((infinityPath b).trans (l.toPath.map (includeCentre b)))))) =
        printedCompactDeck g (attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath b)))) ↔
      (centreCover b).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x l =
        MulOpposite.op g

-- The identity label gives the endpoint of the constant vertical loop.
example (h : PrintedFibreMonodromyAgreement) (b : B) :
    attach (.inl (PathSubgroupCover.sheet sheetSubgroup
        ((infinityPath b).trans ((1 : FundamentalGroup _ (centreInfinity b)).toPath.map
          (includeCentre b))))) =
      printedCompactDeck 1 (attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath b)))) :=
  (Classical.choose_spec (h b) 1 1).mpr (map_one _)

/-- Lift each vertical path in the printed cover and read the same path in the global sheets.
Source: `IsCoveringMap.monodromy` and the path-quotient construction of `PathSubgroupCover.sheet`. -/
def printedFibrePathGraph (h : PrintedFibreMonodromyAgreement) (b : B) :
    Set ((centreCover b).C × CompactFibre b) :=
  {z | ∃ (s : (centreCover b).puncturedBase)
      (p : Path.Homotopic.Quotient (centreInfinity b) s),
    z.1 = ((centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      p (Classical.choose (h b))).val.val ∧
    z.2.val = attach (.inl (PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath b).trans (p.map (includeCentre b)))))}

-- Checks that the path graph lands in the closed relation used for the filled fibre.
example (h : PrintedFibreMonodromyAgreement) (b : B) :
    printedFibrePathGraph h b ⊆ closure (printedFibrePathGraph h b) := subset_closure

/-- Read the compact point from the closure of the graph of punctured path endpoints.
Source: extension by limits at the filled centres in the local power-disc model,
Forster, Lectures on Riemann Surfaces, §§2 and 4. -/
def printedCompactFibreMap (h : PrintedFibreMonodromyAgreement) (b : B)
    (x : (centreCover b).C) : CompactFibre b := by
  classical
  exact if hp : ∃ y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b) then
    Classical.choose hp
  else ⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath b))), rfl⟩

-- Checks the map reads the closed graph whenever the relation has a value.
example (h : PrintedFibreMonodromyAgreement) (b : B) (x : (centreCover b).C)
    (hp : ∃ y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) :
    (x, printedCompactFibreMap h b x) ∈ closure (printedFibrePathGraph h b) := by
  unfold printedCompactFibreMap
  rw [dif_pos hp]
  exact Classical.choose_spec hp

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
