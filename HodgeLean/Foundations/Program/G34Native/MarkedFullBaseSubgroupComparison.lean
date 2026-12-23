module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparisonProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs

/-! Implication from a homomorphism extension trivial on the section to a kernel comparison.
The G34 specialization takes descent of the based reflection action as input. -/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparison

/-- An extension trivial on the section identifies the pulled-back normal closure with the kernel.
Source: Mathlib, `Subgroup.subset_normalClosure` and `Subgroup.normalClosure_le_normal`. -/
theorem normalClosure_map_ker_union_range_comap
    {A B C G : Type*} [Group A] [Group B] [Group C] [Group G]
    (i : A →* B) (s : C →* B) (m : A →* G)
    (hdescent : ∃ ρ : B →* G, ρ.comp i = m ∧ ρ.comp s = 1) :
    (Subgroup.normalClosure ((m.ker.map i : Set B) ∪ (s.range : Set B))).comap i =
      m.ker :=
  normalClosure_map_ker_union_range_comap_aux i s m hdescent

example
    {A B C G : Type*} [Group A] [Group B] [Group C] [Group G]
    (i : A →* B) (s : C →* B) (m : A →* G)
    (hdescent : ∃ ρ : B →* G, ρ.comp i = m ∧ ρ.comp s = 1) :
    (Subgroup.normalClosure ((m.ker.map i : Set B) ∪ (s.range : Set B))).comap i =
      m.ker :=
  normalClosure_map_ker_union_range_comap i s m hdescent

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "href" => GaloisCurveCover.puncturedMap_isQuotientCoveringMap
  (centreCover referenceParameter)

/-- Pull the single global subgroup back to the identity label of the reference regular action.
Source: G34 v1.5, Lemma 8.2 and Appendix A, and Mathlib's
`IsQuotientCoveringMap.ker_fundamentalGroupToMulOpposite` and `Subgroup.normalClosure_le_normal`. -/
theorem reference_sheet_subgroup_eq_stabilizer
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (hdescent : ∃ ρ : FundamentalGroup Configuration referenceConfiguration →*
        PrintedReflectionGroupᵐᵒᵖ,
      ρ.comp (FundamentalGroup.map (includeCentre referenceParameter) yref) =
        (href).fundamentalGroupToMulOpposite x ∧
      ρ.comp (FundamentalGroup.map infinitySection referenceParameter) = 1) :
    sheetSubgroup.comap (FundamentalGroup.map (includeCentre referenceParameter) yref) =
      (MulAction.stabilizer PrintedReflectionGroupᵐᵒᵖ (1 : PrintedReflectionGroupᵐᵒᵖ)).comap
        ((href).fundamentalGroupToMulOpposite x) :=
  reference_sheet_subgroup_eq_stabilizer_aux x hdescent

example
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (hdescent : ∃ ρ : FundamentalGroup Configuration referenceConfiguration →*
        PrintedReflectionGroupᵐᵒᵖ,
      ρ.comp (FundamentalGroup.map (includeCentre referenceParameter) yref) =
        (href).fundamentalGroupToMulOpposite x ∧
      ρ.comp (FundamentalGroup.map infinitySection referenceParameter) = 1) :
    sheetSubgroup.comap (FundamentalGroup.map (includeCentre referenceParameter) yref) =
      (MulAction.stabilizer PrintedReflectionGroupᵐᵒᵖ (1 : PrintedReflectionGroupᵐᵒᵖ)).comap
        ((href).fundamentalGroupToMulOpposite x) :=
  reference_sheet_subgroup_eq_stabilizer x hdescent

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparison
