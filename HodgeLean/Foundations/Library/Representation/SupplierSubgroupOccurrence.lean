module

public import HodgeLean.Foundations.Library.Representation.SupplierFDRepOccurrence
public import HodgeLean.Papers.PapersSupplyDefs

@[expose] public section

/-! # Subgroup occurrence maps in the Brauer certificate's exact interface -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Every original injective occurrence gives split maps after restriction to every subgroup,
in exactly the categorical signature required by `supplier_real_branch_certificate`.
Source: Serre, Linear Representations of Finite Groups, §1.5;
`supplierFDRepOccurrence_retraction`. -/
theorem supplierSubgroupOccurrence_retraction {G : Type} [Group G] [Fintype G]
    (V W : FDRep ℂ G) (f : Representation.IntertwiningMap V.ρ W.ρ)
    (hf : Function.Injective f) (H : Subgroup G) :
    ∃ (inc : papersResRep H V ⟶ papersResRep H W)
      (pr : papersResRep H W ⟶ papersResRep H V), inc ≫ pr = 𝟙 _ := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  let fH : Representation.IntertwiningMap (V.ρ.comp H.subtype) (W.ρ.comp H.subtype) :=
    ⟨f.toLinearMap, fun h => f.isIntertwining' h.val⟩
  obtain ⟨inc, pr, he, _⟩ := supplierFDRepOccurrence_retraction
    (papersResRep H V) (papersResRep H W) fH hf
  exact ⟨inc, pr, he⟩

#print axioms supplierSubgroupOccurrence_retraction
end HodgeLean.Foundations.Program.G34Native
