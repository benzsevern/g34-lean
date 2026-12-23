module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Topology.PuncturedProductGraphDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibre
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredLiftDefs

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedCompactFibreSeam (canonicalPatchParameter)
open MarkedFullBaseGlobalSheet (centreCover sheetSubgroup ComponentChartTotal)
open MarkedFullBaseCentredLift (centredLiftChart)

local notation "B" => boundary_punctured 17

/-- A single parameter component used for the entire printed surface.
Source: `MarkedFullBaseGlobalSheet.windowComponent`. -/
def printedCommonWindow (c : B) : Set B :=
  Subtype.val '' pathComponent (canonicalPatchParameter c)

example (c : B) : c ∈ printedCommonWindow c :=
  ⟨canonicalPatchParameter c, Joined.refl _, rfl⟩

/-- The marked starting point of the punctured product.
Source: the infinity sheet in `PrintedFibreMonodromyAgreement`. -/
def printedWindowAnchor (h : PrintedFibreMonodromyAgreement) (c : B) :
    ComponentChartTotal c (canonicalPatchParameter c) :=
  (⟨canonicalPatchParameter c, Joined.refl _⟩, (Classical.choose (h c)).val)

example (h : PrintedFibreMonodromyAgreement) (c : B) :
    (centreCover c).puncturedMap (printedWindowAnchor h c).2 =
      MarkedFullBaseGlobalSheet.centreInfinity c :=
  (Classical.choose (h c)).property

/-- The global sheet reached by a path in the punctured product.
Source: `centredLiftChart` followed by `PathSubgroupCover.sheet`. -/
def printedWindowEndpoint (h : PrintedFibreMonodromyAgreement) (c : B)
    (z : ComponentChartTotal c (canonicalPatchParameter c))
    (p : Path (printedWindowAnchor h c) z) : Total :=
  let chart := centredLiftChart c (canonicalPatchParameter c)
  let start : (chart (printedWindowAnchor h c)).val =
      MarkedFullBaseDescent.infinitySection c := by
    apply Subtype.ext
    have hs := congrArg Subtype.val (Classical.choose (h c)).property
    change (c, MarkedFullBaseCentredChart.centredSphereMove c (canonicalPatchParameter c)
      (((centreCover c).puncturedMap (printedWindowAnchor h c).2).val)) = (c, OnePoint.infty)
    rw [show ((centreCover c).puncturedMap (printedWindowAnchor h c).2).val =
      OnePoint.infty from hs] <;> rfl
  let q := (p.map (continuous_subtype_val.comp chart.continuous)).cast start.symm rfl
  attach (.inl (PathSubgroupCover.sheet sheetSubgroup
    ((infinityPath c).trans (Path.Homotopic.Quotient.mk q))))

example (h : PrintedFibreMonodromyAgreement) (c : B)
    (z : ComponentChartTotal c (canonicalPatchParameter c))
    (p : Path (printedWindowAnchor h c) z) :
    (baseMap (printedWindowEndpoint h c z p)).1 = z.1.val.val := rfl

/-- The regular endpoint graph in the filled total and the static printed product.
Source: the punctured comparison in `centred_sheet_restriction`. -/
def printedCommonWindowGraph (h : PrintedFibreMonodromyAgreement) (c : B) :
    Set (Total × (B × (centreCover c).C)) :=
  {q | ∃ (z : ComponentChartTotal c (canonicalPatchParameter c))
      (p : Path (printedWindowAnchor h c) z),
    q.1 = printedWindowEndpoint h c z p ∧ q.2 = (z.1.val.val, z.2.val)}

example (h : PrintedFibreMonodromyAgreement) (c : B)
    (z : ComponentChartTotal c (canonicalPatchParameter c))
    (p : Path (printedWindowAnchor h c) z) :
    (printedWindowEndpoint h c z p, (z.1.val.val, z.2.val)) ∈ printedCommonWindowGraph h c :=
  ⟨z, p, rfl, rfl⟩

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
