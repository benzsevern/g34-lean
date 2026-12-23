module
-- shake: keep-all

public import Mathlib.Algebra.Group.Subgroup.Basic

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs

public section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparison

theorem normalClosure_map_ker_union_range_comap_aux
    {A B C G : Type*} [Group A] [Group B] [Group C] [Group G]
    (i : A →* B) (s : C →* B) (m : A →* G)
    (hdescent : ∃ ρ : B →* G, ρ.comp i = m ∧ ρ.comp s = 1) :
    (Subgroup.normalClosure ((m.ker.map i : Set B) ∪ (s.range : Set B))).comap i =
      m.ker := by
  obtain ⟨ρ, hi, hs⟩ := hdescent
  have hgen : (m.ker.map i : Set B) ∪ (s.range : Set B) ⊆ (ρ.ker : Set B) := by
    intro b hb
    rcases (Set.mem_union b _ _).mp hb with hb | hb
    · obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hb
      change ρ (i a) = 1
      exact (DFunLike.congr_fun hi a).trans (MonoidHom.mem_ker.mp ha)
    · obtain ⟨c, rfl⟩ := hb
      change ρ (s c) = 1
      exact DFunLike.congr_fun hs c
  have hclosure := Subgroup.normalClosure_le_normal hgen
  apply le_antisymm
  · intro a ha
    apply MonoidHom.mem_ker.mpr
    exact (DFunLike.congr_fun hi a).symm.trans (MonoidHom.mem_ker.mp (hclosure ha))
  · intro a ha
    exact Subgroup.subset_normalClosure (Set.mem_union_left _ (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩))

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "href" => GaloisCurveCover.puncturedMap_isQuotientCoveringMap
  (centreCover referenceParameter)

theorem reference_sheet_subgroup_eq_stabilizer_aux
    (x : (Dref).puncturedMap ⁻¹' {yref})
    (hdescent : ∃ ρ : FundamentalGroup Configuration referenceConfiguration →*
        PrintedReflectionGroupᵐᵒᵖ,
      ρ.comp (FundamentalGroup.map (includeCentre referenceParameter) yref) =
        (href).fundamentalGroupToMulOpposite x ∧
      ρ.comp (FundamentalGroup.map infinitySection referenceParameter) = 1) :
    sheetSubgroup.comap (FundamentalGroup.map (includeCentre referenceParameter) yref) =
      (MulAction.stabilizer PrintedReflectionGroupᵐᵒᵖ (1 : PrintedReflectionGroupᵐᵒᵖ)).comap
        ((href).fundamentalGroupToMulOpposite x) := by
  have h := normalClosure_map_ker_union_range_comap_aux
    (FundamentalGroup.map (includeCentre referenceParameter) yref)
    (FundamentalGroup.map infinitySection referenceParameter)
    ((href).fundamentalGroupToMulOpposite x) hdescent
  calc
    _ = ((href).fundamentalGroupToMulOpposite x).ker := by
      rw [MarkedFullBaseGlobalSheet.sheetSubgroup_eq_normalClosure]
      rw [← (href).ker_fundamentalGroupToMulOpposite x]
      exact h
    _ = _ := ?_
  ext δ
  change (href).fundamentalGroupToMulOpposite x δ = 1 ↔
    (href).fundamentalGroupToMulOpposite x δ * 1 = 1
  rw [mul_one]

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparison
