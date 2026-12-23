module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionOperations

@[expose] public section

/-! Restriction of an induced-function sum to a supporting subgroup. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite Classical.propDecidable Classical.decEq

/-- A subgroup supporting every nonzero conjugate contribution carries the entire sum.
Source: Serre, Linear Representations of Finite Groups, §7.2, induced character formula. -/
theorem supplier_induction_supporting_subgroup {k G : Type*} [Field k]
    [Group G] [Fintype G] (H Z : Subgroup G) (hHZ : H ≤ Z)
    (φ : H → k) (ψ : H.subgroupOf Z → k) (x : G) (z : Z)
    (hout : ∀ y : G, y ∉ Z →
      (if hm : y * x * y⁻¹ ∈ H then φ ⟨_, hm⟩ else 0) = 0)
    (hin : ∀ y : Z,
      (if hm : (y : G) * x * (y : G)⁻¹ ∈ H then φ ⟨_, hm⟩ else 0) =
      if hm : y * z * y⁻¹ ∈ H.subgroupOf Z then ψ ⟨_, hm⟩ else 0) :
    papersIndCF H φ x = papersIndCF (H.subgroupOf Z) ψ z := by
  let F : G → k := fun y => if hm : y * x * y⁻¹ ∈ H then φ ⟨_, hm⟩ else 0
  have hs : ∑ y : G, F y = ∑ y : Z, F y := by
    have he := Fintype.sum_subtype_add_sum_subtype (fun y : G => y ∈ Z) F
    have hz : ∑ y : {y : G // y ∉ Z}, F y = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      exact hout y y.property
    rw [hz, add_zero] at he
    exact he.symm
  have hc : Fintype.card H = Fintype.card (H.subgroupOf Z) :=
    Fintype.card_congr (Subgroup.subgroupOfEquivOfLe hHZ).symm.toEquiv
  unfold papersIndCF
  change (Fintype.card H : k)⁻¹ * (∑ y : G, F y) = _
  rw [hs, hc]
  congr 1
  exact Finset.sum_congr rfl (fun y _ => hin y)

end HodgeLean.Foundations.Program.G34Native
