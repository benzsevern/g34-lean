module

public import HodgeLean.Papers.PapersG32CertificatesProofs
public import HodgeLean.Papers.G32MatrixResults

@[expose] public section


/-! # Compact results from the posted papers: G32 certificates

Each theorem follows from the matching `_aux` theorem in `PapersG32CertificatesProofs.lean`. The
manuscript is `weil-nonsplit-g32-v0.16.tex` (G32 v0.16), and every citation is a printed number.
Items 1 and 3 ("deeper core") and part of item 6.

It claims, for printed data transcribed exactly:

* G32 Proposition 4.5 (Appendix B, Table 2): the fifty-one printed sparse vectors `a(χ_i)` with the
  printed coefficients `n_i` sum to `e_ρ` in `ℤ⁴⁴ ⊕ (ℤ/2)⁴`, and over the integers to `1` in
  coordinate 3, `0` in the other free coordinates and even values in coordinates 45 to 48;
  `Σ|n_i| = 56`; each printed vector is well formed with the printed support; the rows of Table 2
  match the rows of Table 1 (papers1); perturbing any one coefficient breaks the identity;
* G32 Appendix A: the printed `r₁, r₂, x, y` over `ℚ(ω)` are unitary, `r₁ r₂ x y = 1`, they have the
  printed eigenvalue lists (as characteristic polynomials), `x⁴ = 1`, `y` has order three,
  `det r₁ = ω`; the printed residues have the printed traces and `B_∞` the printed eigenvalues and
  is diagonalizable;
* G32 Proposition 6.3 and Lemma 6.2: the four printed `S₆` tuples have product one, the printed
  cycle types, are transitive and pairwise inequivalent; the rank-24 tuple
  `(r₁ ⊗ 1, r₂ ⊗ 1, x ⊗ π₀, 1 ⊗ π₁, 1 ⊗ π₂, y ⊗ π_∞)` has product one; and the printed `h_0` is the
  Gram matrix of `δ S`, with `S` the printed cocycle formula, on six vectors of the printed
  parameter space `Z`.

It does not claim: that the printed vectors are the characters `a(χ_i)` of the suppliers, or that
the suppliers exist in `G₃₂` (the GAP computation); condition (L) of Theorem A or anything about
the torus `T`; the order of `G`, simplicity of `G/Z(G)`, or that `r₁, r₂, x` generate `M₄(K)`; that
every transitive product-one tuple of these cycle types is conjugate to a printed one; that the
cocycle form on `Z` has rank exactly `6` and `dim Z = 120`; that the formula of Lemma 6.2 computes
the cup product on parabolic cohomology, or that this is the Hermitian form of `A_ρ(C)`
(Proposition 6.1); any discriminant, signature or Weil type of an abelian variety; or any
algebraicity. Each statement says what it checks about printed numbers.
-/

namespace HodgeLean.Papers

open Polynomial Matrix
local notation "C" => Polynomial.C
open scoped Kronecker

/-! ## Item 1: G32 Proposition 4.5, the character identity (Appendix B, Table 2) -/

/-- **Table 2 cross-checks Table 1.** The index and coefficient columns of Table 2 agree, row by row,
with those of Table 1 (`g32WitnessTable`, papers1): row `i` of Table 1 is the supplier of `a(χ_i)`.
Source: G32 v0.16, Appendix B, Tables 1 and 2. -/
theorem papers_g32_vectors_index :
    g32VectorTable.map (fun r => (r.i, r.n)) = g32WitnessTable.map (fun r => (r.i, r.n)) :=
  papers_g32_vectors_index_aux

example :
    g32VectorTable.map (fun r => (r.i, r.n)) = g32WitnessTable.map (fun r => (r.i, r.n)) :=
  papers_g32_vectors_index

/-- **`Σ_i |n_i| = 56`** for the coefficients printed in Table 2.
Source: G32 v0.16, Proposition 4.5 and Appendix B, Table 2. -/
theorem papers_g32_vectors_abs_sum :
    (g32VectorTable.map fun r => r.n.natAbs).sum = 56 :=
  papers_g32_vectors_abs_sum_aux

example :
    (g32VectorTable.map fun r => r.n.natAbs).sum = 56 :=
  papers_g32_vectors_abs_sum

/-- **The printed sparse vectors are well formed.** In every row of Table 2 the printed coordinates
are strictly increasing and lie in `1, …, 48`, every printed value is nonzero, and every printed
value at a coordinate of order two (`45, …, 48`) is odd, so it is nonzero in `ℤ/2`.
Source: G32 v0.16, Appendix B, Table 2 ("the nonzero coordinates of each `a(χ_i)`"). -/
theorem papers_g32_vectors_wellFormed :
    ∀ r ∈ g32VectorTable, (r.coords.map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ r.coords, 1 ≤ p.1 ∧ p.1 ≤ 48 ∧ p.2 ≠ 0 ∧ (45 ≤ p.1 → Odd p.2) :=
  papers_g32_vectors_wellFormed_aux

example :
    ∀ r ∈ g32VectorTable, (r.coords.map Prod.fst).Pairwise (· < ·) ∧
      ∀ p ∈ r.coords, 1 ≤ p.1 ∧ p.1 ≤ 48 ∧ p.2 ≠ 0 ∧ (45 ≤ p.1 → Odd p.2) :=
  papers_g32_vectors_wellFormed

/-- **Supports as printed.** For every row of Table 2 the vector `a(χ_i) ∈ ℤ⁴⁴ ⊕ (ℤ/2)⁴` built from
the printed pairs is nonzero exactly at the printed coordinates.
Source: G32 v0.16, Appendix B, Table 2. -/
theorem papers_g32_vectors_support :
    ∀ r ∈ g32VectorTable,
      g32LatticeSupport (g32SparseVec r.coords) = (r.coords.map Prod.fst).toFinset :=
  papers_g32_vectors_support_aux

example :
    ∀ r ∈ g32VectorTable,
      g32LatticeSupport (g32SparseVec r.coords) = (r.coords.map Prod.fst).toFinset :=
  papers_g32_vectors_support

/-- **The character identity, on the printed data.** In `X*(T) = ℤ⁴⁴ ⊕ (ℤ/2)⁴`, the fifty-one
printed vectors of Table 2 with the printed coefficients sum to `e_ρ`: `Σ_i n_i a(χ_i) = e_ρ`. This
checks the printed vectors and coefficients; it does not check that the printed vectors are the
characters `a(χ_i)` of the suppliers (the GAP computation), nor condition (L) of Theorem A.
Source: G32 v0.16, Proposition 4.5 (`prop:lattice`) and Appendix B, Table 2. -/
theorem papers_g32_character_identity :
    g32CharSum g32VectorTable = g32ERho :=
  papers_g32_character_identity_aux

example :
    g32CharSum g32VectorTable = g32ERho :=
  papers_g32_character_identity

/-- **The printed sum, over the integers.** Summing `n_i a(χ_i)` with the printed integer values gives
`1` in coordinate `3`, `0` in the other free coordinates, and even values in coordinates `45` to `48`
(index `c` is printed coordinate `c + 1`).
Source: G32 v0.16, Appendix B ("Summing `n_i a(χ_i)` gives 1 in coordinate 3, 0 in the other free
coordinates, and even values in coordinates 45 to 48"). -/
theorem papers_g32_character_identity_int :
    ∀ c : Fin 48, (c.val < 44 → g32IntCharSum g32VectorTable c = if c.val = 2 then 1 else 0) ∧
      (44 ≤ c.val → Even (g32IntCharSum g32VectorTable c)) :=
  papers_g32_character_identity_int_aux

example :
    ∀ c : Fin 48, (c.val < 44 → g32IntCharSum g32VectorTable c = if c.val = 2 then 1 else 0) ∧
      (44 ≤ c.val → Even (g32IntCharSum g32VectorTable c)) :=
  papers_g32_character_identity_int

/-- **Falsification check.** Changing the coefficient `n₁ = −1` of row 1 (`a(χ₁) = e₁`) to `0` breaks
the identity.
Source: G32 v0.16, Appendix B, Table 2 (row 1). -/
theorem papers_g32_character_identity_perturbed :
    g32CharSum (g32PerturbCoeff 1 1 g32VectorTable) ≠ g32ERho :=
  papers_g32_character_identity_perturbed_aux

example :
    g32CharSum (g32PerturbCoeff 1 1 g32VectorTable) ≠ g32ERho :=
  papers_g32_character_identity_perturbed

/-- **Falsification check, every coefficient.** Changing any one printed coefficient `n_k` to
`n_k + δ` with `δ ≠ 0` breaks the identity (every printed `a(χ_k)` has a nonzero free coordinate).
Source: G32 v0.16, Appendix B, Table 2. -/
theorem papers_g32_character_identity_perturbed_any (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 51) (δ : ℤ) (hδ : δ ≠ 0) :
    g32CharSum (g32PerturbCoeff k δ g32VectorTable) ≠ g32ERho :=
  papers_g32_character_identity_perturbed_any_aux k hk₁ hk₂ δ hδ

example (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 51) (δ : ℤ) (hδ : δ ≠ 0) :
    g32CharSum (g32PerturbCoeff k δ g32VectorTable) ≠ g32ERho :=
  papers_g32_character_identity_perturbed_any k hk₁ hk₂ δ hδ

/-! ## Item 2(a): G32 Appendix A, the printed matrices and residues -/

example (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_r1_unitary ω hω

example (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R2 ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_r2_unitary ω hω

example (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32X ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_x_unitary ω hω

example (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32Y ω ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  papers_g32_y_unitary ω hω

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω * g32R2 ω * g32X ω * g32Y ω = 1 :=
  papers_g32_tuple_prod ω hω

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R1 ω).charpoly = (X - C ω) * (X - 1) ^ 3 :=
  papers_g32_r1_charpoly ω hω

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R2 ω).charpoly = (X - C (ω ^ 2)) * (X - 1) ^ 3 :=
  papers_g32_r2_charpoly ω hω

/-- **Eigenvalues of `x`.** For `ι` with `ι² = −1` (in a field that also contains `ω`), the
characteristic polynomial of `x` is `(X − ι)(X + 1)²(X + ι)`: eigenvalues `(i, −1, −1, −i)`.
Source: G32 v0.16, Appendix A ("`x` has `(i,−1,−1,−i)`"). -/
theorem papers_g32_x_charpoly {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (ι : K) (hι : ι ^ 2 = -1) :
    (g32X ω).charpoly = (X - C ι) * (X + 1) ^ 2 * (X + C ι) :=
  papers_g32_x_charpoly_aux ω hω ι hι

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (ι : K) (hι : ι ^ 2 = -1) :
    (g32X ω).charpoly = (X - C ι) * (X + 1) ^ 2 * (X + C ι) :=
  papers_g32_x_charpoly ω hω ι hι

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32X ω * g32X ω).charpoly = (X - 1) ^ 2 * (X + 1) ^ 2 ∧ g32X ω ^ 4 = 1 :=
  papers_g32_x_sq ω hω

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32Y ω).charpoly = (X - C ω) ^ 2 * (X - C (ω ^ 2)) ^ 2 ∧ g32Y ω ^ 3 = 1 ∧ g32Y ω ≠ 1 :=
  papers_g32_y_charpoly ω hω

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R1 ω).det = ω :=
  papers_g32_r1_det ω hω

/-- **Traces of the residues.** `tr B₅ = 1/3` and `tr B₋₇ = 2/3` for the printed `u₁, v₁, u₂, v₂`.
Source: G32 v0.16, Appendix A ("One checks directly that `tr B₅ = 1/3`, `tr B₋₇ = 2/3`"). -/
theorem papers_g32_residue_traces :
    g32B5.trace = 1/3 ∧ g32B7.trace = 2/3 :=
  papers_g32_residue_traces_aux

example :
    g32B5.trace = 1/3 ∧ g32B7.trace = 2/3 :=
  papers_g32_residue_traces

/-- **The residue at infinity.** `B_∞ = −(B₀ + B₅ + B₋₇)` has characteristic polynomial
`(X − 2/3)²(X + 2/3)²` and is annihilated by `(X − 2/3)(X + 2/3)`, which has distinct roots; so it is
diagonalizable with eigenvalues `±2/3`, each twice.
Source: G32 v0.16, Appendix A ("`B_∞ = −(B₀+B₅+B₋₇)` is diagonalizable with eigenvalues `±2/3`, each
twice"). -/
theorem papers_g32_residue_inf :
    g32BInf.charpoly = (X - C (2/3)) ^ 2 * (X + C (2/3)) ^ 2 ∧
      (g32BInf - (2/3 : ℚ) • 1) * (g32BInf + (2/3 : ℚ) • 1) = 0 :=
  papers_g32_residue_inf_aux

example :
    g32BInf.charpoly = (X - C (2/3)) ^ 2 * (X + C (2/3)) ^ 2 ∧
      (g32BInf - (2/3 : ℚ) • 1) * (g32BInf + (2/3 : ℚ) • 1) = 0 :=
  papers_g32_residue_inf

/-- **Falsification check.** Adding `1` to the `(1, 1)` entry of `y` breaks `r₁ r₂ x y = 1`.
Source: G32 v0.16, Appendix A. -/
theorem papers_g32_tuple_prod_perturbed {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω * g32R2 ω * g32X ω * (g32Y ω + Matrix.single 0 0 1) ≠ 1 :=
  papers_g32_tuple_prod_perturbed_aux ω hω

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω * g32R2 ω * g32X ω * (g32Y ω + Matrix.single 0 0 1) ≠ 1 :=
  papers_g32_tuple_prod_perturbed ω hω

/-! ## Item 2: the monodromy tuples of Proposition 6.3 and the cocycle form of Lemma 6.2 -/

/-- **The printed `S₆` tuples have product one**: `π₀ π₁ π₂ π_∞ = 1` (composition, the right factor
acting first) for each of the four printed tuples.
Source: G32 v0.16, proof of Proposition 6.3 ("product-one tuple `(1,1,π₀,π₁,π₂,π_∞)`"). -/
theorem papers_g32_pi_prod :
    ∀ k : Fin 4, g32Pi k 0 * g32Pi k 1 * g32Pi k 2 * g32Pi k 3 = 1 :=
  papers_g32_pi_prod_aux

example :
    ∀ k : Fin 4, g32Pi k 0 * g32Pi k 1 * g32Pi k 2 * g32Pi k 3 = 1 :=
  papers_g32_pi_prod

/-- **Cycle types.** In each printed tuple, `π₀, π₁, π₂, π_∞` have cycle types `[2, 4]`, `[2, 1⁴]`,
`[2, 1⁴]`, `[3, 3]` (fixed points counted).
Source: G32 v0.16, proof of Proposition 6.3. -/
theorem papers_g32_pi_cycleType :
    ∀ k : Fin 4, (g32Pi k 0).partition.parts = {4, 2} ∧
      (g32Pi k 1).partition.parts = {2, 1, 1, 1, 1} ∧
      (g32Pi k 2).partition.parts = {2, 1, 1, 1, 1} ∧ (g32Pi k 3).partition.parts = {3, 3} :=
  papers_g32_pi_cycleType_aux

example :
    ∀ k : Fin 4, (g32Pi k 0).partition.parts = {4, 2} ∧
      (g32Pi k 1).partition.parts = {2, 1, 1, 1, 1} ∧
      (g32Pi k 2).partition.parts = {2, 1, 1, 1, 1} ∧ (g32Pi k 3).partition.parts = {3, 3} :=
  papers_g32_pi_cycleType

/-- **Transitivity.** Each printed tuple generates a transitive subgroup of `S₆`.
Source: G32 v0.16, proof of Proposition 6.3 ("generating a transitive group"). -/
theorem papers_g32_pi_transitive (k : Fin 4) :
    MulAction.IsPretransitive (Subgroup.closure (Set.range (g32Pi k))) (Fin 6) :=
  papers_g32_pi_transitive_aux k

example (k : Fin 4) :
    MulAction.IsPretransitive (Subgroup.closure (Set.range (g32Pi k))) (Fin 6) :=
  papers_g32_pi_transitive k

/-- **The four printed tuples are pairwise inequivalent** under simultaneous conjugation by `S₆`.
This is the "at least four classes" half of the printed count; that every transitive product-one
tuple of these cycle types is conjugate to one of them is not claimed here.
Source: G32 v0.16, proof of Proposition 6.3 ("exactly four classes under simultaneous conjugation by
`S₆`, with representatives"). -/
theorem papers_g32_pi_not_conj (k l : Fin 4) (hkl : k ≠ l) :
    ¬ ∃ g : Equiv.Perm (Fin 6), ∀ j, g * g32Pi k j * g⁻¹ = g32Pi l j :=
  papers_g32_pi_not_conj_aux k l hkl

example (k l : Fin 4) (hkl : k ≠ l) :
    ¬ ∃ g : Equiv.Perm (Fin 6), ∀ j, g * g32Pi k j * g⁻¹ = g32Pi l j :=
  papers_g32_pi_not_conj k l hkl

/-- **The rank-24 tuple has product one.** For each printed `S₆` tuple,
`T₁ ⋯ T₆ = 1` for `(T₁, …, T₆) = (r₁ ⊗ 1, r₂ ⊗ 1, x ⊗ π₀, 1 ⊗ π₁, 1 ⊗ π₂, y ⊗ π_∞)`, the tuple to
which G32 applies Lemma 6.2. This is the product-one hypothesis of Lemma 6.2 for the printed data;
the rank and Gram matrix of the cocycle form are not claimed here.
Source: G32 v0.16, proof of Proposition 6.3 and Lemma 6.2 (`lem:cocycle`). -/
theorem papers_g32_cocycleTuple_prod {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (k : Fin 4) :
    g32CocycleTuple ω k 0 * g32CocycleTuple ω k 1 * g32CocycleTuple ω k 2 *
      g32CocycleTuple ω k 3 * g32CocycleTuple ω k 4 * g32CocycleTuple ω k 5 = 1 :=
  papers_g32_cocycleTuple_prod_aux ω hω k

example {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (k : Fin 4) :
    g32CocycleTuple ω k 0 * g32CocycleTuple ω k 1 * g32CocycleTuple ω k 2 *
      g32CocycleTuple ω k 3 * g32CocycleTuple ω k 4 * g32CocycleTuple ω k 5 = 1 :=
  papers_g32_cocycleTuple_prod ω hω k

/-- **The printed `h_0` is a Gram matrix of the cocycle form.** For each of the four printed `S₆`
tuples, there are six parameter tuples `z₁, …, z₆` in the space `Z` of the rank-24 tuple on which
`h_par = δ S`, `δ = 1 + 2ω = √−3`, with `S` the cup-product formula of Lemma 6.2, has Gram matrix
exactly the printed `h_0` (papers1's `g32H0`). Together with `det h_0 = −2/81 ≠ 0`
(`papers_g32_h0_det`) this gives rank at least `6` on `Z`. It does not claim that the rank is exactly
`6`, that `dim Z = 120`, that the `z_a` are the printed choice from the reduced row echelon basis, or
that `S` is the cup product on parabolic cohomology (Lemma 6.2 itself), let alone the Hermitian form
of `A_ρ(C)` (Proposition 6.1).
Source: G32 v0.16, Lemma 6.2 (`lem:cocycle`) and proof of Proposition 6.3. -/
theorem papers_g32_cocycle_gram_h0 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (k : Fin 4) :
    ∃ z : Fin 6 → G32CocycleParam, (∀ a, G32InCocycleSpace ω k (z a)) ∧
      ∀ a b, (1 + 2 * ω) * g32CocycleS ω k (z a) (z b) = g32H0 ω a b :=
  papers_g32_cocycle_gram_h0_aux ω hω k

example (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (k : Fin 4) :
    ∃ z : Fin 6 → G32CocycleParam, (∀ a, G32InCocycleSpace ω k (z a)) ∧
      ∀ a b, (1 + 2 * ω) * g32CocycleS ω k (z a) (z b) = g32H0 ω a b :=
  papers_g32_cocycle_gram_h0 ω hω k

end HodgeLean.Papers
