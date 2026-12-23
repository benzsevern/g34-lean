module

public import HodgeLean.Foundations.Library.Representation.SupplierSigmaCoordinate

@[expose] public section

/-! Remove real and zero-rank terms from the integral character identity. -/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open CategoryTheory HodgeLean.Papers

variable {k G ι κ : Type*} [Field k] [CharZero k] [Group G] [Fintype G]

/-- The surviving terms have order at least three and positive rank.
Source: G34 v1.5, Theorem 5.1, proof, “Terms that vanish” and “Terms with h=0”. -/
theorem supplier_positive_certificate
    (τ τbar : ι → FDRep k G) (η : κ → FDRep k G) (σ W : FDRep k G)
    (hbar : ∀ i g, (τbar i).character g = (τ i).character g⁻¹)
    (hforms : ∀ j, ∃ β : LinearMap.BilinForm k (η j),
      β.IsAlt ∧ β.Nondegenerate ∧
      ∀ g x y, β ((η j).ρ g x) ((η j).ρ g y) = β x y)
    {N : ℕ} (Hs : Fin N → Subgroup G) [∀ i, Fintype (Hs i)]
    (lam : (i : Fin N) → Hs i →* kˣ) (n : Fin N → ℤ)
    (hbrauer : ∀ g, σ.character g =
      ∑ i, (n i : k) * papersIndCF (Hs i) (papersLinChar (lam i)) g)
    (hτ : ∀ b i, ∃ (inc : papersResRep (Hs b) (τ i) ⟶ papersResRep (Hs b) W)
      (pr : papersResRep (Hs b) W ⟶ papersResRep (Hs b) (τ i)), inc ≫ pr = 𝟙 _)
    (hτbar : ∀ b i, ∃ (inc : papersResRep (Hs b) (τbar i) ⟶ papersResRep (Hs b) W)
      (pr : papersResRep (Hs b) W ⟶ papersResRep (Hs b) (τbar i)), inc ≫ pr = 𝟙 _)
    (hη : ∀ b j, ∃ (inc : papersResRep (Hs b) (η j) ⟶ papersResRep (Hs b) W)
      (pr : papersResRep (Hs b) W ⟶ papersResRep (Hs b) (η j)), inc ≫ pr = 𝟙 _) :
    ∃ s : Finset (Fin N),
      (∀ b ∈ s, 3 ≤ orderOf (lam b) ∧ 0 < papersMult (Hs b) W (lam b)) ∧
      supplierIntegralCharacter τ τbar η σ =
        ∑ b ∈ s, n b • papersA τ τbar η (Hs b) (lam b) := by
  classical
  let s := Finset.univ.filter
    (fun b => lam b ^ 2 ≠ 1 ∧ 0 < papersMult (Hs b) W (lam b))
  refine ⟨s, ?_, ?_⟩
  · intro b hb
    obtain ⟨hne, hpos⟩ := (Finset.mem_filter.mp hb).2
    refine ⟨?_, hpos⟩
    have hord := (supplier_character_order (Hs b) (lam b)).1
    have hnot : orderOf (lam b) ≠ 1 ∧ orderOf (lam b) ≠ 2 := by
      constructor <;> intro heq <;> apply hne
      · have h := pow_orderOf_eq_one (lam b)
        rw [heq, pow_one] at h
        rw [h, one_pow]
      · simpa only [heq] using pow_orderOf_eq_one (lam b)
    omega
  · rw [supplier_integral_brauer τ τbar η σ Hs lam n hbrauer]
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro b _ hb
    have hn : ¬ (lam b ^ 2 ≠ 1 ∧ 0 < papersMult (Hs b) W (lam b)) := by
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hb
    have hz : papersA τ τbar η (Hs b) (lam b) = 0 := by
      by_cases hreal : lam b ^ 2 = 1
      · exact supplier_real_terms_zero τ τbar η hbar hforms _ _ hreal
      · have hnpos : ¬ 0 < papersMult (Hs b) W (lam b) := fun hp => hn ⟨hreal, hp⟩
        have hw : papersMult (Hs b) W (lam b) = 0 := by omega
        exact supplier_zero_rank_terms_zero τ τbar η _ _ W
          (hτ b) (hτbar b) (hη b) hw
    rw [hz, smul_zero]

/-- A signed coefficient is realized by repetition and inversion, with no restriction on its size.
Source: G34 v1.5, Proposition 4.6, proof, step 1 (inverse embeddings for negative coefficients). -/
theorem supplier_signed_repetition {A : Type*} [AddCommGroup A] (n : ℤ) (a : A) :
    n • a = ∑ _ : Fin n.natAbs, if 0 ≤ n then a else -a := by
  cases n with
  | ofNat m => simp
  | negSucc m => simp [add_smul, add_comm]

#print axioms supplier_positive_certificate
#print axioms supplier_signed_repetition

end HodgeLean.Foundations.Program.G34Native
