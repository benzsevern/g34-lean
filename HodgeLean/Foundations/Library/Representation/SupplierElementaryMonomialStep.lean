module

public import HodgeLean.Foundations.Library.Representation.SupplierNilpotentMonomial

/-! The monomial-character step for finite elementary groups. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory HodgeLean.Papers
attribute [local instance] Fintype.ofFinite

/-- An irreducible character of a finite elementary group is induced from a linear character.
Source: Serre, Linear Representations of Finite Groups, §8.5, Theorem 16,
and §10.1 (elementary groups are supersolvable). -/
theorem supplier_elementary_monomial_aux
    {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (C P : Subgroup G)
    (hC : IsCyclic C) (hP : IsPGroup p P) (hcop : Nat.Coprime (Nat.card C) p)
    (hprod : Nonempty (C × P ≃* G)) (σ : FDRep ℂ G) (hσ : Simple σ) :
    ∃ (J : Subgroup G) (χ : J →* ℂˣ),
      ∀ g, σ.character g = papersIndCF J (papersLinChar χ) g := by
  let _ : Simple σ := hσ
  let _ : Group.IsNilpotent G := supplier_elementary_nilpotent p hp C P hC hP hprod
  exact supplier_nilpotent_monomial σ

end HodgeLean.Foundations.Program.G34Native
