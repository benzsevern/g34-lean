module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierRightCosetFactors

@[expose] public section

/-! Sums of functions invariant under left subgroup multiplication. -/
namespace HodgeLean.Foundations.Program.G34Native

/-- Summing a left-subgroup-invariant function over the group gives the subgroup order
 times its sum over chosen right-coset representatives.
Source: Serre, Linear Representations of Finite Groups, §7.2, induced character formula. -/
theorem supplier_sum_rightCosets {G M : Type*} [Group G] [Fintype G] [AddCommMonoid M]
    (H : Subgroup G) [Fintype H] [Fintype (Quotient (QuotientGroup.rightRel H))]
    (f : G → M) (hf : ∀ h : H, ∀ x : G, f ((h : G) * x) = f x) :
    ∑ g : G, f g = Fintype.card H • ∑ q : Quotient (QuotientGroup.rightRel H), f q.out := by
  classical
  rw [← Equiv.sum_comp (supplierRightCosetEquiv H).symm f]
  change (∑ z : H × Quotient (QuotientGroup.rightRel H), f ((z.1 : G) * z.2.out)) = _
  simp only [hf, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ]

end HodgeLean.Foundations.Program.G34Native
