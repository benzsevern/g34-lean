module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexBlocksProofs

/-!
# Binomial blocks for colex counting

The two implications from degree-slice data give a disjoint partition and a
weight calculation for each block. They supply the computation in
`sum_monomialColexExtensionWeight_eq_gotzmann_aux`.
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- Partition the colex initial segment into the blocks of its binomial expansion.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem monomialColexInitial_binomial_blocks {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B : Finset (σ →₀ ℕ)) (hB : ∀ m ∈ B, m.degree = d)
    (hinit : IsMonomialColexInitial e d B) (hcard : B.card = gotzmannExpansionValue a d) :
    ∃ p : Fin s → σ,
      let block := fun i : Fin s => monomialColexBlock e (a i) (d - i.val)
        (∑ j : Fin s, if j < i then Finsupp.single (p j) 1 else 0)
      (∀ i, a i < Fintype.card σ) ∧
      (∀ i j, j < i → a i < (e (p j)).val) ∧
      (∀ m, m ∈ B ↔ ∃ i, m ∈ block i) ∧
      (∀ i j, i ≠ j → Disjoint (block i) (block j)) :=
  monomialColexInitial_binomial_blocks_aux e d s a ha hs hd B hB hinit hcard

/-- Count least-variable insertions within one fixed-prefix block.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem sum_monomialColexBlock_extensionWeight {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (k r : ℕ) (prefixMonomial : σ →₀ ℕ)
    (hk : k < Fintype.card σ) (hr : 0 < r)
    (hprefix : ∀ j ∈ prefixMonomial.support, k < (e j).val) :
    (∑ m ∈ monomialColexBlock e k r prefixMonomial, monomialColexExtensionWeight e m) =
      (r + k + 1).choose k :=
  sum_monomialColexBlock_extensionWeight_aux e k r prefixMonomial hk hr hprefix

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ)
    (hd : 0 < d) (a : Fin 0 → ℕ) :
    ∃ p : Fin 0 → σ,
      let block := fun i : Fin 0 => monomialColexBlock e (a i) (d - i.val)
        (∑ j : Fin 0, if j < i then Finsupp.single (p j) 1 else 0)
      (∀ i, a i < Fintype.card σ) ∧
      (∀ i j, j < i → a i < (e (p j)).val) ∧
      (∀ m, m ∈ (∅ : Finset (σ →₀ ℕ)) ↔ ∃ i, m ∈ block i) ∧
      (∀ i j, i ≠ j → Disjoint (block i) (block j)) :=
  monomialColexInitial_binomial_blocks e d 0 a
    (fun {i} _ => Fin.elim0 i) (Nat.zero_le _) hd ∅
    (by simp) (by simp [IsMonomialColexInitial]) (by simp [gotzmannExpansionValue])

example {σ : Type*} [Fintype σ] (e : σ ≃ Fin (Fintype.card σ))
    (k : ℕ) (hk : k < Fintype.card σ) :
    (∑ m ∈ monomialColexBlock e k 1 0, monomialColexExtensionWeight e m) =
      (1 + k + 1).choose k :=
  sum_monomialColexBlock_extensionWeight e k 1 0 hk (by decide) (by simp)

end HodgeLean.Foundations.Library.Hilbert
