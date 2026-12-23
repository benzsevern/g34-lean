module

public import HodgeLean.Foundations.Library.Representation.SupplierInductionOperations

/-! Transport of elementary subgroup data along actual group equivalences. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The cyclic-times-p-group presentation is preserved by a group equivalence.
Source: Serre, Linear Representations of Finite Groups, §10.1
(definition of an elementary group). -/
theorem supplier_elementary_transport {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (p : ℕ) (C P : Subgroup A)
    (hC : IsCyclic C) (hP : IsPGroup p P) (hcop : Nat.Coprime (Nat.card C) p)
    (hprod : Nonempty (C × P ≃* A)) :
    ∃ C' P' : Subgroup B, IsCyclic C' ∧ IsPGroup p P' ∧
      Nat.Coprime (Nat.card C') p ∧ Nonempty (C' × P' ≃* B) := by
  let C' := C.map e.toMonoidHom
  let P' := P.map e.toMonoidHom
  let eC : C ≃* C' := C.equivMapOfInjective e.toMonoidHom e.injective
  let eP : P ≃* P' := P.equivMapOfInjective e.toMonoidHom e.injective
  letI : IsCyclic C := hC
  refine ⟨C', P', ?_, hP.of_equiv eP, ?_, ?_⟩
  · exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
  · rwa [← Nat.card_congr eC.toEquiv]
  · obtain ⟨h⟩ := hprod
    exact ⟨(eC.symm.prodCongr eP.symm).trans (h.trans e)⟩

end HodgeLean.Foundations.Program.G34Native
