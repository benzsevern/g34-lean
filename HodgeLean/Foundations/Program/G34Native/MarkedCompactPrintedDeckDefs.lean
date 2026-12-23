module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactDeck
public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricConnected
public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionFinite
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeck

@[expose] public section

noncomputable section

open Set HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter referenceConfiguration
  includeCentre sheetSubgroup)

local notation "D₀" => centreCover referenceParameter
local notation "∞₀" => centreInfinity referenceParameter
local notation "StaticLoop" => FundamentalGroup (GaloisCurveCover.puncturedBase D₀) ∞₀

/-- Choose a single lift of infinity to fix the reference labelling.
Source: `GaloisCurveCover.surjective` and `centreInfinity`. -/
def printedInfinityLift : (D₀).puncturedMap ⁻¹' {∞₀} := by
  let h := (D₀).surjective (∞₀).val
  let x := Classical.choose h
  have hx : (D₀).map x = (∞₀).val := Classical.choose_spec h
  have hxOpen : (D₀).map x ∈ (D₀).puncturedBase := by
    rw [hx]
    exact (∞₀).property
  exact ⟨⟨x, hxOpen⟩, Subtype.ext hx⟩

-- Checks the marked lift lies over the specified point at infinity.
example : (D₀).puncturedMap printedInfinityLift.val = ∞₀ :=
  printedInfinityLift.property

/-- Read the reference label as the deck element carrying the lift to the loop endpoint.
Source: `IsQuotientCoveringMap.fundamentalGroupToMulOpposite`. -/
def printedStaticLabel (l : StaticLoop) : PrintedReflectionGroup :=
  ((D₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite printedInfinityLift l).unop

-- Checks the constant loop has the identity label.
example : printedStaticLabel 1 = 1 :=
  congrArg MulOpposite.unop (map_one
    ((D₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite printedInfinityLift))

/-- Represent each printed label by a loop in the single reference punctured sphere.
Source: `GaloisCurveCover.puncturedMonodromy_surjective`. -/
def printedStaticLoop (g : PrintedReflectionGroup) : StaticLoop :=
  Classical.choose ((D₀).puncturedMonodromy_surjective ∞₀ printedInfinityLift (MulOpposite.op g))

-- Checks the chosen representative has the requested label.
example (g : PrintedReflectionGroup) : printedStaticLabel (printedStaticLoop g) = g :=
  congrArg MulOpposite.unop (Classical.choose_spec
    ((D₀).puncturedMonodromy_surjective ∞₀ printedInfinityLift (MulOpposite.op g)))

/-- Extend the chosen static representative by the compact path-prefix construction.
Source: `includeCentre` and `compactDeckHomeomorph`. -/
def printedCompactDeck (g : PrintedReflectionGroup) : Total ≃ₜ Total :=
  compactDeckHomeomorph (FundamentalGroup.map (includeCentre referenceParameter) ∞₀
    (printedStaticLoop g))

-- Checks the action on an attached punctured sheet.
example (g : PrintedReflectionGroup) (x : MarkedFullBaseGlobalSheet.Total) :
    printedCompactDeck g (attach (.inl x)) =
      attach (.inl (globalDeck (FundamentalGroup.map (includeCentre referenceParameter) ∞₀
        (printedStaticLoop g)) x)) :=
  compactDeck_punctured _ x

/-- Label the reference sheets over infinity by the lifted loop endpoints.
Source: `PathSubgroupCover.sheet` and the reference covering monodromy.
-/
def printedReferenceSheet (g : PrintedReflectionGroup) : Total :=
  attach (.inl (PathSubgroupCover.sheet sheetSubgroup
    (FundamentalGroup.map (includeCentre referenceParameter) ∞₀ (printedStaticLoop g)).toPath))

-- Checks the specified configuration under the reference sheet.
example (g : PrintedReflectionGroup) :
    baseMap (printedReferenceSheet g) = referenceConfiguration.val := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
