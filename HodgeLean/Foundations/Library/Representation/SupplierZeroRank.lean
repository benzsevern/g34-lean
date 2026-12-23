module

public import HodgeLean.Foundations.Library.Representation.SupplierRealCharacters

/-! Zero-rank removal uses the actual occurrence maps into the retained representation. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open CategoryTheory HodgeLean.Papers

variable {k G ι κ : Type*} [Field k] [Group G]

/-- A split occurrence in the restricted representation injects the character Hom space.
Source: Serre, Linear Representations of Finite Groups, §2.6 (isotypic decomposition). -/
theorem supplier_multiplicity_le_of_retract
    (H : Subgroup G) (χ : H →* kˣ) (V W : FDRep k G)
    (inc : papersResRep H V ⟶ papersResRep H W)
    (pr : papersResRep H W ⟶ papersResRep H V) (h : inc ≫ pr = 𝟙 _) :
    papersMult H V χ ≤ papersMult H W χ := by
  apply LinearMap.finrank_le_finrank_of_injective
    (f := Linear.rightComp k (papersLinRep χ) inc)
  intro f g hfg
  have heq := congrArg (fun a => a ≫ pr) hfg
  simpa only [Linear.rightComp_apply, Category.assoc, h, Category.comp_id] using heq

/-- Zero multiplicity in the retained module forces zero multiplicity in each split occurrence.
Source: G34 v1.5, §5, proof of Theorem 5.1, “Terms with h=0”. -/
theorem supplier_occurrence_zero
    (H : Subgroup G) (χ : H →* kˣ) (V W : FDRep k G)
    (inc : papersResRep H V ⟶ papersResRep H W)
    (pr : papersResRep H W ⟶ papersResRep H V) (h : inc ≫ pr = 𝟙 _)
    (hW : papersMult H W χ = 0) : papersMult H V χ = 0 := by
  have hle := supplier_multiplicity_le_of_retract H χ V W inc pr h
  omega

/-- A zero-rank supplier has zero character on every occurring type, including torsion.
The occurrence maps are in the restriction of the same retained module W.
Source: G34 v1.5, §5, proof of Theorem 5.1, “Terms with h=0”. -/
theorem supplier_zero_rank_terms_zero
    (τ τbar : ι → FDRep k G) (η : κ → FDRep k G)
    (H : Subgroup G) (χ : H →* kˣ) (W : FDRep k G)
    (hτ : ∀ i, ∃ (inc : papersResRep H (τ i) ⟶ papersResRep H W)
      (pr : papersResRep H W ⟶ papersResRep H (τ i)), inc ≫ pr = 𝟙 _)
    (hτbar : ∀ i, ∃ (inc : papersResRep H (τbar i) ⟶ papersResRep H W)
      (pr : papersResRep H W ⟶ papersResRep H (τbar i)), inc ≫ pr = 𝟙 _)
    (hη : ∀ j, ∃ (inc : papersResRep H (η j) ⟶ papersResRep H W)
      (pr : papersResRep H W ⟶ papersResRep H (η j)), inc ≫ pr = 𝟙 _)
    (hW : papersMult H W χ = 0) : papersA τ τbar η H χ = 0 := by
  have hz (V : FDRep k G)
      (hv : ∃ (inc : papersResRep H V ⟶ papersResRep H W)
        (pr : papersResRep H W ⟶ papersResRep H V), inc ≫ pr = 𝟙 _) :
      papersMult H V χ = 0 := by
    obtain ⟨inc, pr, h⟩ := hv
    exact supplier_occurrence_zero H χ V W inc pr h hW
  apply Prod.ext
  · funext i
    change (papersMult H (τ i) χ : ℤ) - papersMult H (τbar i) χ = 0
    rw [hz _ (hτ i), hz _ (hτbar i)]
    rfl
  · funext j
    change (papersMult H (η j) χ : ZMod 2) = 0
    rw [hz _ (hη j), Nat.cast_zero]

#print axioms supplier_multiplicity_le_of_retract
#print axioms supplier_occurrence_zero
#print axioms supplier_zero_rank_terms_zero

end HodgeLean.Foundations.Program.G34Native
