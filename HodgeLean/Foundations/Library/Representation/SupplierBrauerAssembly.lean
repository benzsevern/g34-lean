module

public import HodgeLean.Foundations.Library.Representation.SupplierInductionInclusion
public import HodgeLean.Foundations.Library.Representation.SupplierElementarySubgroups

/-! Assembly of elementary character induction with local linear-character inductions. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory HodgeLean.Papers
attribute [local instance] Fintype.ofFinite

/-- Replacing elementary character terms by local linear inductions preserves the coefficients.
Source: Serre, Linear Representations of Finite Groups, §10.5, Theorem 20
(transitivity and elementary subgroup preservation). -/
theorem supplier_brauer_assemble
    {G : Type*} [Group G] [Fintype G] (σ : FDRep ℂ G)
    {N : ℕ} (Hs : Fin N → Subgroup G) (τ : (b : Fin N) → FDRep ℂ (Hs b))
    (n : Fin N → ℤ)
    (helem : ∀ b, ∃ p : ℕ, p.Prime ∧ ∃ C P : Subgroup (Hs b),
      IsCyclic C ∧ IsPGroup p P ∧ Nat.Coprime (Nat.card C) p ∧ Nonempty (C × P ≃* Hs b))
    (hb : ∀ g, σ.character g = ∑ b, (n b : ℂ) * papersIndCF (Hs b) (τ b).character g)
    (hlocal : ∀ b, ∃ (J : Subgroup (Hs b)) (χ : J →* ℂˣ),
      ∀ h, (τ b).character h = papersIndCF J (papersLinChar χ) h) :
    ∃ (Ks : Fin N → Subgroup G) (lam : (b : Fin N) → Ks b →* ℂˣ),
      (∀ b, ∃ p : ℕ, p.Prime ∧ ∃ C P : Subgroup (Ks b),
        IsCyclic C ∧ IsPGroup p P ∧ Nat.Coprime (Nat.card C) p ∧ Nonempty (C × P ≃* Ks b)) ∧
      ∀ g, σ.character g = ∑ b, (n b : ℂ) * papersIndCF (Ks b) (papersLinChar (lam b)) g := by
  classical
  choose Js χs hχs using hlocal
  let Ks : Fin N → Subgroup G := fun b => (Js b).map (Hs b).subtype
  let eJ (b : Fin N) : Js b ≃* Ks b :=
    (Js b).equivMapOfInjective (Hs b).subtype (Hs b).subtype_injective
  let lam (b : Fin N) : Ks b →* ℂˣ := (χs b).comp (eJ b).symm.toMonoidHom
  refine ⟨Ks, lam, ?_, ?_⟩
  · intro b
    obtain ⟨p, hp, C, P, hC, hP, hc, he⟩ := helem b
    obtain ⟨C', P', hC', hP', hc', he'⟩ :=
      supplier_elementary_subgroup p hp C P hC hP hc he (Js b)
    obtain ⟨C'', P'', hC'', hP'', hc'', he''⟩ :=
      supplier_elementary_transport (eJ b) p C' P' hC' hP' hc' he'
    exact ⟨p, hp, C'', P'', hC'', hP'', hc'', he''⟩
  · intro g
    rw [hb g]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    letI : Fintype (Hs b) := Fintype.ofFinite _
    letI : Fintype (Js b) := Fintype.ofFinite _
    letI : Fintype (Ks b) := Fintype.ofFinite _
    letI : Fintype ((Ks b).subgroupOf (Hs b)) := Fintype.ofFinite _
    have hi : (τ b).character = papersIndCF (Js b) (papersLinChar (χs b)) := funext (hχs b)
    rw [hi, supplier_induction_map_subtype]
    rfl

end HodgeLean.Foundations.Program.G34Native
