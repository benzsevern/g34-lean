module
-- shake: keep-all

public import Mathlib.Data.Fintype.OfMap
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import HodgeLean.Foundations.Library.Hurwitz.FiniteMonodromyDescent
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionFinite

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz (finiteDescend finiteDescend_apply)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

/-- Project a configuration to its parameter.
Source: the first coordinate of `MarkedFullBaseDescent.Configuration`. -/
@[expose] def referenceParameterProjection : C(Configuration, boundary_punctured 17) :=
  ⟨fun x ↦ x.val.1, continuous_fst.comp continuous_subtype_val⟩

example (x : Configuration) : referenceParameterProjection x = x.val.1 := rfl

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "href" => GaloisCurveCover.puncturedMap_isQuotientCoveringMap
  (centreCover referenceParameter)
local notation "sectionMap" => FundamentalGroup.map infinitySection referenceParameter
local notation "centreMap" => FundamentalGroup.map (includeCentre referenceParameter) yref
local notation "N" => Subgroup.normalClosure (MonoidHom.range sectionMap : Set
  (FundamentalGroup Configuration referenceConfiguration))

/-- Send reference loops to the global group modulo the normal closure of section loops.
Source: MarkedFullBaseGlobalSheet.includeCentre and Mathlib `QuotientGroup.mk'`. -/
def referenceSectionQuotientMap :
    FundamentalGroup (Dref).puncturedBase yref →*
      (FundamentalGroup Configuration referenceConfiguration ⧸ N) :=
  (QuotientGroup.mk' N).comp centreMap

-- Checks the quotient image of the identity reference loop.
example : referenceSectionQuotientMap 1 = 1 := map_one _

local instance : Fintype PrintedReflectionGroupᵐᵒᵖ :=
  Fintype.ofEquiv PrintedReflectionGroup MulOpposite.opEquiv

/-- Evaluate global loops in the printed opposite group by their finite reference labels.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `finiteDescend`. -/
def referenceReflectionDescent
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (hgen : Function.Surjective referenceSectionQuotientMap)
    (hker : referenceSectionQuotientMap.ker ≤ ((href).fundamentalGroupToMulOpposite x).ker) :
    FundamentalGroup Configuration referenceConfiguration →* PrintedReflectionGroupᵐᵒᵖ :=
  (finiteDescend referenceSectionQuotientMap ((href).fundamentalGroupToMulOpposite x)
    hgen hker).comp (QuotientGroup.mk' N)

/-- On the reference fibre, the global map evaluates to its actual based monodromy.
Source: `finiteDescend_apply` for `referenceSectionQuotientMap`. -/
theorem referenceReflectionDescent_comp_centre
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (hgen : Function.Surjective referenceSectionQuotientMap)
    (hker : referenceSectionQuotientMap.ker ≤ ((href).fundamentalGroupToMulOpposite x).ker) :
    (referenceReflectionDescent x hgen hker).comp centreMap =
      (href).fundamentalGroupToMulOpposite x := by
  apply MonoidHom.ext
  intro a
  exact finiteDescend_apply referenceSectionQuotientMap
    ((href).fundamentalGroupToMulOpposite x) hgen hker a

/-- The global map is trivial on the infinity section.
Source: Mathlib `Subgroup.subset_normalClosure` and `QuotientGroup.eq_one_iff`. -/
theorem referenceReflectionDescent_comp_infinity
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (hgen : Function.Surjective referenceSectionQuotientMap)
    (hker : referenceSectionQuotientMap.ker ≤ ((href).fundamentalGroupToMulOpposite x).ker) :
    (referenceReflectionDescent x hgen hker).comp sectionMap = 1 := by
  apply MonoidHom.ext
  intro a
  have ha : (QuotientGroup.mk' N) (sectionMap a) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨a, rfl⟩)
  change (finiteDescend referenceSectionQuotientMap
    ((href).fundamentalGroupToMulOpposite x) hgen hker)
    ((QuotientGroup.mk' N) (sectionMap a)) = 1
  rw [ha, map_one]

-- Checks the image of the section loop at parameter label zero.
example (x : (Dref).puncturedMap ⁻¹' {yref})
    (hgen : Function.Surjective referenceSectionQuotientMap)
    (hker : referenceSectionQuotientMap.ker ≤ ((href).fundamentalGroupToMulOpposite x).ker) :
    referenceReflectionDescent x hgen hker
      (sectionMap (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (boundary_loop (fun _ ↦ markedRootPlumbingReference) 0)))) = 1 :=
  DFunLike.congr_fun (referenceReflectionDescent_comp_infinity x hgen hker) _

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
