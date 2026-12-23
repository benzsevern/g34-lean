module

public import HodgeLean.Foundations.Library.Representation.OccurringCharacterIndex
public import HodgeLean.Foundations.Library.Representation.SupplierSubgroupOccurrence

@[expose] public section

/-! # All occurring character indices supply subgroup retractions -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory HodgeLean.Papers
namespace HodgeLean.Foundations
open Program.G34Native
variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Every occurring simple character has the exact split maps after every subgroup restriction.
Source: Serre, Linear Representations of Finite Groups, §§1.5, 2.6;
`rfd_exists_retraction` and `supplierSubgroupOccurrence_retraction`. -/
theorem occurringCharacter_subgroup_retraction (ρ : Representation ℂ G V)
    (i : OccurringCharacterIndex ρ) (H : Subgroup G) :
    ∃ (inc : papersResRep H (simpleCharacterRep G i.val) ⟶ papersResRep H (FDRep.of ρ))
      (pr : papersResRep H (FDRep.of ρ) ⟶ papersResRep H (simpleCharacterRep G i.val)),
      inc ≫ pr = 𝟙 _ := by
  obtain ⟨φ, hφ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp i.property
  obtain ⟨π, _, hπ⟩ := rfd_exists_retraction ρ (simpleCharacterRep G i.val) inferInstance φ hφ
  let f : Representation.IntertwiningMap (simpleCharacterRep G i.val).ρ ρ := ⟨φ.val, φ.property⟩
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg π h
    have hx := LinearMap.congr_fun hπ x
    have hy := LinearMap.congr_fun hπ y
    exact hx.symm.trans (he.trans hy)
  exact supplierSubgroupOccurrence_retraction _ _ f hf H

#print axioms occurringCharacter_subgroup_retraction
end HodgeLean.Foundations
