module

public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Papers.PapersArithmeticDefs
public import Mathlib

@[expose] public section





namespace HodgeLean.Papers

open Polynomial Matrix
open scoped Kronecker

/-! ## Item 1: G32 Proposition 4.5, the character identity (Appendix B, Table 2) -/

/-- The character group `X*(T) = ℤ⁴⁴ ⊕ (ℤ/2)⁴` of G32 Subsection 4.2, as coordinate vectors. The
printed coordinates `1, …, 44` are the free coordinates `0, …, 43` of the first factor, and the
printed coordinates `45, …, 48` are the coordinates `0, …, 3` of the second.
Source: G32 v0.16, Subsection 4.2 and Appendix B ("The vectors"). -/
abbrev G32CharLattice := (Fin 44 → ℤ) × (Fin 4 → ZMod 2)

/-- The vector of `X*(T)` with the printed sparse coordinates: coordinate `c ≤ 44` goes to the free
coordinate `c − 1`, coordinate `45 ≤ c ≤ 48` to the coordinate `c − 45` of order two (reduced
modulo 2). Repeated coordinates would be added; Table 2 has none (`papers_g32_vectors_wellFormed`).
Source: G32 v0.16, Appendix B ("The vectors": numbering of the coordinates of `X*(T)`). -/
def g32SparseVec (cs : List (ℕ × ℤ)) : G32CharLattice :=
  (fun j => ((cs.filter fun p => p.1 = j.val + 1).map Prod.snd).sum,
   fun j => ((((cs.filter fun p => p.1 = j.val + 45).map Prod.snd).sum : ℤ) : ZMod 2))

/-- The permutation of `{1, …, 6}` given by one printed cycle, as a permutation of `Fin 6` (printed
point `k` is `k − 1`; every printed point is in `1, …, 6`).
Source: cycle notation; G32 v0.16, proof of Proposition 6.3. -/
def g32Cycle (l : List ℕ) : Equiv.Perm (Fin 6) :=
  (l.map fun k => (⟨(k - 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6)).formPerm

/-- The permutation given by a printed product of disjoint cycles.
Source: cycle notation; G32 v0.16, proof of Proposition 6.3. -/
def g32PermOfCycles (cs : List (List ℕ)) : Equiv.Perm (Fin 6) := (cs.map g32Cycle).prod

/-- The four printed representatives `(π₀, π₁, π₂, π_∞)` of the transitive product-one tuples of
cycle types `[2, 4], [2, 1⁴], [2, 1⁴], [3, 3]` in `S₆`, as printed cycles: `g32MonodromyCycles k j`
is the `j`-th permutation of the `k`-th printed tuple.
Source: G32 v0.16, proof of Proposition 6.3 (the displayed array of four tuples). -/
def g32MonodromyCycles : Fin 4 → Fin 4 → List (List ℕ) :=
  ![![[[1, 5, 2, 4], [3, 6]], [[1, 6]], [[2, 3]], [[1, 4, 3], [2, 5, 6]]],
    ![[[1, 5, 2, 4], [3, 6]], [[1, 6]], [[1, 5]], [[1, 4, 2], [3, 5, 6]]],
    ![[[1, 5, 2, 4], [3, 6]], [[1, 6]], [[4, 6]], [[1, 6, 3], [2, 5, 4]]],
    ![[[1, 5, 2, 4], [3, 6]], [[1, 4]], [[1, 6]], [[1, 6, 3], [2, 5, 4]]]]

/-- The permutation `π_j` of the `k`-th printed tuple (`j = 0, 1, 2, 3` for `π₀, π₁, π₂, π_∞`).
Source: G32 v0.16, proof of Proposition 6.3. -/
def g32Pi (k j : Fin 4) : Equiv.Perm (Fin 6) := g32PermOfCycles (g32MonodromyCycles k j)

/-- The permutation matrix of `σ` acting on column vectors, `e_j ↦ e_{σ j}`. (This is the
convention under which a product-one tuple of permutations gives a product-one tuple of matrices;
Mathlib's `Equiv.Perm.permMatrix` is its transpose.)
Source: G32 v0.16, proof of Proposition 6.3 ("the monodromy of `φ_* K`"; matrices act on column
vectors, Appendix A). -/
def g32PermMatrix {K : Type*} [Field K] (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 6) (Fin 6) K :=
  fun i j => if σ j = i then 1 else 0

/-- The rank-24 tuple of G32 Proposition 6.3 for the `k`-th printed `S₆` tuple:
`(T₁, …, T₆) = (r₁ ⊗ 1, r₂ ⊗ 1, x ⊗ π₀, 1 ⊗ π₁, 1 ⊗ π₂, y ⊗ π_∞)`, as Kronecker products on
`K⁴ ⊗ K⁶ = K^{Fin 4 × Fin 6}` (index `t` of `Fin 6` is `T_{t+1}`).
Source: G32 v0.16, proof of Proposition 6.3. -/
def g32CocycleTuple {K : Type*} [Field K] (ω : K) (k : Fin 4) :
    Fin 6 → Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) K :=
  ![g32R1 ω ⊗ₖ 1, g32R2 ω ⊗ₖ 1, g32X ω ⊗ₖ g32PermMatrix (g32Pi k 0),
    1 ⊗ₖ g32PermMatrix (g32Pi k 1), 1 ⊗ₖ g32PermMatrix (g32Pi k 2),
    g32Y ω ⊗ₖ g32PermMatrix (g32Pi k 3)]

/-- A parameter tuple `(a₁, …, a₆) ∈ (K²⁴)⁶` of Lemma 6.2 for the rank-24 tuple, over `ℂ`.
Source: G32 v0.16, Lemma 6.2 (`lem:cocycle`) and proof of Proposition 6.3. -/
abbrev G32CocycleParam := Fin 6 → (Fin 4 × Fin 6 → ℂ)

/-- `Q_i = T₁ ⋯ T_{i−1}` (index `i` of `Fin 6` is the `(i+1)`-st puncture, so `Q` at `0` is `1`).
Source: G32 v0.16, before Lemma 6.2 ("Put `Q_i = T₁ ⋯ T_{i−1}`"). -/
noncomputable def g32CocycleQ (ω : ℂ) (k : Fin 4) (i : Fin 6) : Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) ℂ :=
  (((List.finRange 6).filter fun j => j < i).map (g32CocycleTuple ω k)).prod

/-- `c_i = (1 − T_i) a_i`, the value of the cocycle on the loop `ℓ_i`.
Source: G32 v0.16, before Lemma 6.2. -/
noncomputable def g32CocycleC (ω : ℂ) (k : Fin 4) (a : G32CocycleParam) (i : Fin 6) : Fin 4 × Fin 6 → ℂ :=
  (1 - g32CocycleTuple ω k i) *ᵥ a i

/-- `F_i = Σ_{j<i} Q_j c_j`.
Source: G32 v0.16, before Lemma 6.2. -/
noncomputable def g32CocycleF (ω : ℂ) (k : Fin 4) (a : G32CocycleParam) (i : Fin 6) : Fin 4 × Fin 6 → ℂ :=
  ∑ j ∈ Finset.univ.filter (· < i), g32CocycleQ ω k j *ᵥ g32CocycleC ω k a j

/-- The parameter space `Z`: the tuples with `Σ_i Q_i (1 − T_i) a_i = 0`.
Source: G32 v0.16, before Lemma 6.2 and proof of Proposition 6.3. -/
def G32InCocycleSpace (ω : ℂ) (k : Fin 4) (a : G32CocycleParam) : Prop :=
  ∑ i, g32CocycleQ ω k i *ᵥ g32CocycleC ω k a i = 0

/-- The cup product of Lemma 6.2,
`S(a, b) = Σ_i h_W(Q_i⁻¹ F^a_i + a_i, c^b_i)`, with `h_W` the standard Hermitian form of
`ℂ⁴ ⊗ ℂ⁶ = ℂ^{Fin 4 × Fin 6}` (the tensor product of the standard forms), conjugate-linear in the
first variable.
Source: G32 v0.16, Lemma 6.2 (`lem:cocycle`) and proof of Proposition 6.3. -/
noncomputable def g32CocycleS (ω : ℂ) (k : Fin 4) (a b : G32CocycleParam) : ℂ :=
  ∑ i, star ((g32CocycleQ ω k i)⁻¹ *ᵥ g32CocycleF ω k a i + a i) ⬝ᵥ g32CocycleC ω k b i

end HodgeLean.Papers
