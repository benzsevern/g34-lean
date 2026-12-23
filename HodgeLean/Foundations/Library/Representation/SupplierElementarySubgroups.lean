module

public import HodgeLean.Foundations.Library.Representation.SupplierCoprimeSubgroups
public import HodgeLean.Foundations.Library.Representation.SupplierElementaryTransport

/-! Retaining elementary presentations when passing to smaller subgroups. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- External elementary products have the internal subgroup presentation used by suppliers.
Source: Serre, Linear Representations of Finite Groups, §10.1
(definition of an elementary group). -/
theorem supplier_elementary_product {A B : Type*} [Group A] [Group B]
    (p : ℕ) (hA : IsCyclic A) (hB : IsPGroup p B)
    (hcop : Nat.Coprime (Nat.card A) p) :
    ∃ C P : Subgroup (A × B), IsCyclic C ∧ IsPGroup p P ∧
      Nat.Coprime (Nat.card C) p ∧ Nonempty (C × P ≃* A × B) := by
  let C : Subgroup (A × B) := (⊤ : Subgroup A).prod ⊥
  let P : Subgroup (A × B) := (⊥ : Subgroup A).prod ⊤
  let eC : C ≃* A := (Subgroup.prodEquiv ⊤ ⊥).trans
    ((MulEquiv.prodUnique).trans Subgroup.topEquiv)
  let eP : P ≃* B := (Subgroup.prodEquiv ⊥ ⊤).trans
    ((MulEquiv.uniqueProd).trans Subgroup.topEquiv)
  let _ : IsCyclic A := hA
  refine ⟨C, P, ?_, hB.of_equiv eP.symm, ?_, ⟨eC.prodCongr eP⟩⟩
  · exact isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
  · rwa [Nat.card_congr eC.toEquiv]

/-- Subgroups of finite external elementary products retain elementary presentations.
Source: Serre, Linear Representations of Finite Groups, §10.1
(elementary groups and their subgroups); the coordinate separation uses the Chinese remainder theorem. -/
theorem supplier_elementary_product_subgroup {A B : Type*}
    [Group A] [Group B] [Finite A] [Finite B]
    (p : ℕ) (hp : p.Prime) (hA : IsCyclic A) (hB : IsPGroup p B)
    (hcop : Nat.Coprime (Nat.card A) p) (K : Subgroup (A × B)) :
    ∃ C P : Subgroup K, IsCyclic C ∧ IsPGroup p P ∧
      Nat.Coprime (Nat.card C) p ∧ Nonempty (C × P ≃* K) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : IsCyclic A := hA
  obtain ⟨n, hn⟩ := hB.exists_card_eq
  have hAB : Nat.Coprime (Nat.card A) (Nat.card B) := by
    rw [hn]
    exact hcop.pow_right n
  let A' := K.map (MonoidHom.fst A B)
  let B' := K.map (MonoidHom.snd A B)
  let e : K ≃* A' × B' :=
    (MulEquiv.subgroupCongr (supplier_coprime_subgroup_eq_product hAB K)).trans
      (Subgroup.prodEquiv A' B')
  have hA' : IsCyclic A' := inferInstance
  have hB' : IsPGroup p B' := hB.to_subgroup B'
  have hcop' : Nat.Coprime (Nat.card A') p :=
    hcop.of_dvd_left (Subgroup.card_subgroup_dvd_card A')
  obtain ⟨C, P, hC, hP, hc, he⟩ := supplier_elementary_product p hA' hB' hcop'
  exact supplier_elementary_transport e.symm p C P hC hP hc he

/-- Every subgroup of a finite elementary group has the same prime's elementary presentation.
Source: Serre, Linear Representations of Finite Groups, §10.1
(elementary groups and their subgroups). -/
theorem supplier_elementary_subgroup {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (C P : Subgroup G)
    (hC : IsCyclic C) (hP : IsPGroup p P) (hcop : Nat.Coprime (Nat.card C) p)
    (hprod : Nonempty (C × P ≃* G)) (K : Subgroup G) :
    ∃ C' P' : Subgroup K, IsCyclic C' ∧ IsPGroup p P' ∧
      Nat.Coprime (Nat.card C') p ∧ Nonempty (C' × P' ≃* K) := by
  obtain ⟨e⟩ := hprod
  let L := K.comap e.toMonoidHom
  let f : L ≃* K := MulEquiv.ofBijective (e.toMonoidHom.subgroupComap K)
    ⟨e.toMonoidHom.subgroupComap_injective K e.injective,
      e.toMonoidHom.subgroupComap_surjective K e.surjective⟩
  obtain ⟨C', P', hC', hP', hc', he'⟩ :=
    supplier_elementary_product_subgroup p hp hC hP hcop L
  exact supplier_elementary_transport f p C' P' hC' hP' hc' he'

end HodgeLean.Foundations.Program.G34Native
