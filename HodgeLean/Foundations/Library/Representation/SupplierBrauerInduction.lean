module


public import HodgeLean.Foundations.Library.Representation.SupplierBrauerAssembly
public import HodgeLean.Foundations.Library.Representation.SupplierElementaryInductionStep
public import HodgeLean.Foundations.Library.Representation.SupplierElementaryMonomialStep

@[expose] public section

/-! The character identity needed by the general real-branch certificate. -/

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory HodgeLean.Papers
attribute [local instance] Fintype.ofFinite

/-- Integral Brauer induction, retaining the elementary subgroup data.
Source: Serre, Linear Representations of Finite Groups, §10.5, Theorem 20;
Brauer, On Artin's L-series with general group characters, Annals of Mathematics
48 (1947), 502–514. -/
theorem supplier_brauer_decomposition_aux
    {G : Type*} [Group G] [Fintype G] (σ : FDRep ℂ G) (hσ : Simple σ) :
    ∃ (N : ℕ) (Hs : Fin N → Subgroup G)
      (lam : (b : Fin N) → Hs b →* ℂˣ) (n : Fin N → ℤ),
      (∀ b, ∃ p : ℕ, p.Prime ∧ ∃ C P : Subgroup (Hs b),
        IsCyclic C ∧ IsPGroup p P ∧ Nat.Coprime (Nat.card C) p ∧
        Nonempty (C × P ≃* Hs b)) ∧
      ∀ g, σ.character g =
        ∑ b, (n b : ℂ) * papersIndCF (Hs b) (papersLinChar (lam b)) g := by
  obtain ⟨N, Hs, τ, n, helem, hsimple, hb⟩ := supplier_elementary_induction_aux σ
  have hlocal : ∀ b, ∃ (J : Subgroup (Hs b)) (χ : J →* ℂˣ),
      ∀ h, (τ b).character h = papersIndCF J (papersLinChar χ) h := by
    intro b
    obtain ⟨p, hp, C, P, hC, hP, hc, he⟩ := helem b
    exact supplier_elementary_monomial_aux p hp C P hC hP hc he (τ b) (hsimple b)
  obtain ⟨Ks, lam, he, hid⟩ := supplier_brauer_assemble σ Hs τ n helem hb hlocal
  exact ⟨N, Ks, lam, n, he, hid⟩

end HodgeLean.Foundations.Program.G34Native
