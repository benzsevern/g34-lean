module

public import HodgeLean.Foundations.Library.Representation.SupplierNilpotentInertia
public import HodgeLean.Foundations.Library.Representation.SupplierInertiaCharacter
public import HodgeLean.Foundations.Library.Representation.SupplierInductionInclusion

/-! Linear-character induction for finite nilpotent groups. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory HodgeLean.Papers
attribute [local instance] Fintype.ofFinite
universe u v

/-- Every simple representation of a finite nilpotent group in characteristic zero is
 induced, at the character level, from a linear character of a subgroup.
Source: Serre, Linear Representations of Finite Groups, §8.5, Theorem 16. -/
theorem supplier_nilpotent_monomial {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] [Group.IsNilpotent G]
    (V : FDRep k G) [Simple V] :
    ∃ (J : Subgroup G) (χ : J →* kˣ),
      ∀ g, V.character g = papersIndCF J (papersLinChar χ) g := by
  classical
  suffices hall : ∀ n : ℕ, ∀ (G : Type v) [Group G] [Fintype G] [Group.IsNilpotent G]
      (V : FDRep k G) [Simple V], Module.finrank k V = n →
      ∃ (J : Subgroup G) (χ : J →* kˣ),
        ∀ g, V.character g = papersIndCF J (papersLinChar χ) g by
    obtain ⟨J, χ, hχ⟩ := hall _ G V rfl
    refine ⟨J, χ, ?_⟩
    simpa only [papersIndCF, Fintype.card_eq_nat_card] using hχ
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ _ V _ hdim
    by_cases hd : Module.finrank k V = 1
    · obtain ⟨χ, hχ, _⟩ := supplier_linear_brauer_decomposition V hd
      refine ⟨⊤, χ, ?_⟩
      simpa only [papersIndCF, Fintype.card_eq_nat_card] using hχ
    · obtain ⟨A, hA, χ, hn, _, hsimple, hlt⟩ := supplier_nilpotent_inertia_descent V hd
      letI : A.Normal := hA
      let H := supplierWeightStabilizer A χ
      let τ := supplierInertiaFDRep V A χ
      letI : Simple τ := hsimple
      obtain ⟨J, ψ, hψ⟩ := ih (Module.finrank k τ) (by simpa only [← hdim] using hlt) H τ rfl
      let e := J.equivMapOfInjective H.subtype H.subtype_injective
      refine ⟨J.map H.subtype, ψ.comp e.symm.toMonoidHom, ?_⟩
      intro g
      rw [supplier_inertia_character V A χ hn g]
      have hτ : τ.character = papersIndCF J (papersLinChar ψ) := funext hψ
      change papersIndCF H τ.character g = _
      rw [hτ, supplier_induction_map_subtype H J (papersLinChar ψ) g]
      rfl

end HodgeLean.Foundations.Program.G34Native
