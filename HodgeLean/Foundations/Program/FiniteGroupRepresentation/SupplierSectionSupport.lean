module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionNat
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierPrimePartTransport

@[expose] public section

/-! The conjugacy support of induced prime-free section counts. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A projected section count vanishes when the prime-free part of its argument is outside
 the conjugacy class of the selected fiber.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_sectionNat_eq_zero {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (H C : Subgroup G)
    [Fintype (Quotient (QuotientGroup.rightRel H))] (q : H →* C)
    (hq : ∀ h : H, supplierPrimeFreePart p hp (h : G) = (q h : G))
    (s : C) (x : G) (hx : ¬ IsConj (supplierPrimeFreePart p hp x) (s : G)) :
    supplierInductionNat H (fun h => if q h = s then Nat.card C else 0) x = 0 := by
  unfold supplierInductionNat
  apply Finset.sum_eq_zero
  intro t ht
  by_cases hm : t.out * x * t.out⁻¹ ∈ H
  · rw [dif_pos hm]
    change (if q ⟨_, hm⟩ = s then Nat.card C else 0) = 0
    by_cases he : q ⟨_, hm⟩ = s
    · exfalso
      apply hx
      apply isConj_iff.mpr
      refine ⟨t.out, ?_⟩
      calc
        t.out * supplierPrimeFreePart p hp x * t.out⁻¹ =
            supplierPrimeFreePart p hp (t.out * x * t.out⁻¹) :=
          (supplier_primeParts_conjugate p hp t.out x).1.symm
        _ = (q ⟨_, hm⟩ : G) := hq ⟨_, hm⟩
        _ = (s : G) := congrArg Subtype.val he
    · exact if_neg he
  · rw [dif_neg hm]

end HodgeLean.Foundations.Program.G34Native
