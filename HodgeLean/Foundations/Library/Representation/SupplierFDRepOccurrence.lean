module

public import HodgeLean.Foundations.Library.Representation.SupplierOccurrenceRetraction
public import HodgeLean.Foundations.Library.Representation.SupplierSimpleEndomorphisms

@[expose] public section

/-! # Occurrence retractions in the Brauer certificate's category -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- An injective actual occurrence gives the categorical split maps used by the Brauer
certificate. The inclusion maps to the original intertwiner under the existing equivalence.
Source: Serre, Linear Representations of Finite Groups, §1.5;
`supplierOccurrence_retraction` and `supplierFDRepHomIntertwining`. -/
theorem supplierFDRepOccurrence_retraction {G : Type} [Group G] [Fintype G]
    (V W : FDRep ℂ G) (f : Representation.IntertwiningMap V.ρ W.ρ)
    (hf : Function.Injective f) :
    ∃ (inc : V ⟶ W) (pr : W ⟶ V), inc ≫ pr = 𝟙 V ∧
      supplierFDRepHomIntertwining V W inc = f := by
  obtain ⟨p, hp⟩ := supplierOccurrence_retraction V.ρ W.ρ f hf
  refine ⟨(supplierFDRepHomIntertwining V W).symm f,
    (supplierFDRepHomIntertwining W V).symm p, ?_,
    (supplierFDRepHomIntertwining V W).apply_symm_apply f⟩
  ext x
  exact LinearMap.congr_fun hp x

#print axioms supplierFDRepOccurrence_retraction
end HodgeLean.Foundations.Program.G34Native
