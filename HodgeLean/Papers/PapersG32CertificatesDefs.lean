module

public import Mathlib
public import HodgeLean.Papers.G32CocycleDefs
public import HodgeLean.Papers.PapersArithmeticDefs

@[expose] public section


/-! # Definitions for the compact paper results: G32 certificates

Everything here is printed data from the G32 manuscript, transcribed exactly, together with the
elementary functions the checks need. Nothing here mentions abelian varieties, curves, characters of
`G₃₂` or Hodge structures: the identification of these numbers with group-theoretic or geometric
invariants is the paper's own and is out of scope. -/

namespace HodgeLean.Papers

open Polynomial Matrix
open scoped Kronecker

/-! ## Item 1: G32 Proposition 4.5, the character identity (Appendix B, Table 2) -/


example : (0 : G32CharLattice).1 0 = 0 := rfl

/-- One row of G32 Table 2: the index `i`, the coefficient `n_i`, and the nonzero coordinates of
`a(χ_i)` as printed pairs `(coordinate, value)`, coordinates numbered `1, …, 48`.
Source: G32 v0.16, Appendix B, Table 2 (column order as printed). -/
structure G32VectorRow where
  i : ℕ
  n : ℤ
  coords : List (ℕ × ℤ)
  deriving DecidableEq, Repr

example : (⟨1, -1, [(1, 1)]⟩ : G32VectorRow).n = -1 := rfl

/-- G32 Table 2, the nonzero coordinates of the fifty-one vectors `a(χ_i)` of Proposition 4.5, with
the coefficients `n_i`, transcribed exactly. Row `i` is the supplier of row `i` of Table 1
(`g32WitnessTable`).
Source: G32 v0.16, Appendix B ("The character identity"), Table 2 ("The nonzero coordinates of
`a(χ_i)`."). -/
def g32VectorTable : List G32VectorRow :=
  [
    ⟨1, (-1), [(1, 1)]⟩,
    ⟨2, (-1), [(6, 1), (31, 1)]⟩,
    ⟨3, 1, [(8, 1), (26, 1)]⟩,
    ⟨4, 1, [(25, 1), (40, 1)]⟩,
    ⟨5, (-1), [(2, 1), (9, 1), (23, -1), (27, 1)]⟩,
    ⟨6, 1, [(36, 1), (37, 1), (39, -1), (46, 1)]⟩,
    ⟨7, 1, [(1, 1), (6, 1), (7, 1), (12, 1), (22, 1), (26, 1)]⟩,
    ⟨8, (-1), [(13, 1), (22, 1), (26, 1), (34, 1), (35, 1), (44, 1)]⟩,
    ⟨9, (-2), [(19, 1), (28, 1), (37, 1), (38, 1), (42, 1), (43, 1)]⟩,
    ⟨10, (-3), [(17, 1), (29, 1), (38, 1), (39, 1), (42, 1), (43, 1)]⟩,
    ⟨11, (-1), [(3, 1), (16, 1), (18, 1), (28, 1), (37, 2), (38, 1), (39, 1)]⟩,
    ⟨12, (-2), [(4, 1), (16, 1), (20, 1), (29, 1), (37, 1), (38, 1), (39, 2)]⟩,
    ⟨13, (-1), [(2, -1), (3, 1), (4, -1), (15, -1), (17, -1), (19, 1), (27, -3), (28, 3), (29, -3), (36, 2), (37, 2), (39, -2), (46, 1)]⟩,
    ⟨14, (-1), [(2, -1), (3, -1), (15, -1), (16, -1), (17, 1), (18, 2), (20, 2), (27, -3), (28, -3), (36, 2), (37, -1), (39, 1), (42, -2), (43, 2), (46, 1)]⟩,
    ⟨15, (-1), [(16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (28, 2), (29, 2), (37, 4), (38, 4), (39, 4), (42, 4), (43, 5)]⟩,
    ⟨16, 1, [(3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (10, 2), (11, 2), (12, 3), (13, 3), (16, 4), (17, 4), (18, 4), (19, 4), (20, 4), (21, 4), (22, 5), (24, 6), (25, 6), (26, 6), (28, 7), (29, 7), (31, 8), (32, 8), (34, 9), (35, 9), (37, 12), (38, 12), (39, 12), (40, 12), (41, 13), (42, 13), (43, 16), (44, 16)]⟩,
    ⟨17, (-1), [(13, 1), (22, 1), (44, 1)]⟩,
    ⟨18, (-1), [(5, -1), (23, 1), (30, -1)]⟩,
    ⟨19, (-1), [(7, 1), (25, 1), (32, 1), (40, 1)]⟩,
    ⟨20, 1, [(9, 1), (23, -1), (30, -1), (33, -1)]⟩,
    ⟨21, 1, [(10, 1), (12, 1), (22, 1), (24, 1), (44, 1)]⟩,
    ⟨22, (-1), [(21, 1), (22, 1), (41, 1), (44, 2)]⟩,
    ⟨23, 1, [(9, 1), (23, -2), (30, -1), (33, -1)]⟩,
    ⟨24, (-1), [(6, 1), (7, 1), (13, 1), (26, 1), (31, 1), (32, 1)]⟩,
    ⟨25, (-1), [(12, 1), (21, 1), (26, 1), (40, 1), (41, 1), (44, 1)]⟩,
    ⟨26, (-1), [(10, 1), (24, 1), (32, 1), (34, 1), (41, 1), (44, 1)]⟩,
    ⟨27, (-1), [(25, 1), (31, 1), (35, 1), (40, 1), (41, 1), (44, 1)]⟩,
    ⟨28, (-1), [(15, 1), (27, 1), (36, -1), (46, 1), (47, 1), (48, 1)]⟩,
    ⟨29, (-1), [(24, 1), (32, 1), (34, 1), (40, 1), (41, 1), (44, 1)]⟩,
    ⟨30, (-1), [(2, 1), (3, -1), (4, 1), (27, 1), (28, -1), (29, 1)]⟩,
    ⟨31, 1, [(5, -1), (23, 1), (30, -1), (45, 1), (46, 1), (48, 1)]⟩,
    ⟨32, (-1), [(1, 1), (12, 1), (21, 1), (22, 1), (26, 1), (34, 1), (35, 1), (40, 1)]⟩,
    ⟨33, (-1), [(11, 1), (25, 2), (31, 1), (35, 1), (40, 1), (41, 1), (44, 1)]⟩,
    ⟨34, (-1), [(12, 1), (21, 1), (22, 1), (24, 1), (25, 1), (40, 1), (41, 1), (44, 1)]⟩,
    ⟨35, (-1), [(13, 1), (22, 1), (24, 1), (34, 1), (35, 1), (40, 2), (44, 1)]⟩,
    ⟨36, (-1), [(26, 1), (31, 1), (32, 1), (34, 1), (35, 1), (40, 1), (41, 1), (44, 1)]⟩,
    ⟨37, (-1), [(3, -1), (19, -1), (36, -1), (37, -1), (38, -1), (42, 1), (43, 1), (46, 1)]⟩,
    ⟨38, (-1), [(7, 1), (8, -1), (12, 1), (21, -1), (23, -1), (24, 1), (32, 1), (41, -1)]⟩,
    ⟨39, 1, [(4, 1), (17, 1), (36, -1), (38, 1), (39, 1), (42, -1), (43, -1), (46, 1)]⟩,
    ⟨40, 1, [(1, 1), (13, 1), (21, 1), (22, 1), (23, -1), (24, -1), (26, 1), (40, -1)]⟩,
    ⟨41, 1, [(4, 1), (16, 1), (17, -1), (20, 1), (37, 1), (39, 1), (42, -1), (43, -1)]⟩,
    ⟨42, 1, [(7, 1), (8, 1), (12, 1), (21, 1), (24, 2), (32, 1), (40, 1), (41, 1)]⟩,
    ⟨43, (-1), [(3, 1), (16, 1), (19, 1), (28, 2), (37, 2), (38, 1), (42, 1)]⟩,
    ⟨44, (-1), [(8, 1), (11, 1), (21, 1), (25, 1), (31, 1), (35, 1), (41, 2), (44, 1)]⟩,
    ⟨45, (-1), [(4, 1), (10, 1), (12, 1), (22, 1), (24, 1), (29, 1), (37, 1), (39, 1), (44, 1)]⟩,
    ⟨46, (-2), [(8, 1), (26, 2), (31, 1), (32, 1), (34, 1), (35, 1), (40, 1), (41, 1)]⟩,
    ⟨47, (-1), [(8, 1), (10, 1), (21, 1), (24, 1), (32, 1), (34, 1), (41, 2), (44, 1)]⟩,
    ⟨48, (-1), [(12, 1), (21, 1), (22, 1), (24, 1), (25, 1), (40, 1), (41, 1), (44, 2)]⟩,
    ⟨49, (-1), [(16, 1), (28, 1), (29, 1), (37, 1), (38, 1), (39, 1), (42, 2), (43, 1)]⟩,
    ⟨50, 1, [(15, -1), (23, 1), (27, -1), (30, 1), (33, 1), (36, 1), (46, 1), (47, 1), (48, 1)]⟩,
    ⟨51, (-1), [(9, 1), (23, -1), (27, 2), (30, -1), (33, -1), (36, -1), (45, 1), (48, 1)]⟩
  ]

example : g32VectorTable.length = 51 := by decide


example : (g32SparseVec [(3, 1)]).1 2 = 1 := by decide

/-- The printed integer coordinates `1, …, 48` of a sparse vector, before reduction modulo 2 (index
`c` of `Fin 48` is the printed coordinate `c + 1`).
Source: G32 v0.16, Appendix B ("The vectors"). -/
def g32SparseIntVec (cs : List (ℕ × ℤ)) : Fin 48 → ℤ :=
  fun c => ((cs.filter fun p => p.1 = c.val + 1).map Prod.snd).sum

example : g32SparseIntVec [(45, 3)] 44 = 3 := by decide

/-- The coordinates (numbered `1, …, 48` as printed) at which a vector of `X*(T)` is nonzero.
Source: G32 v0.16, Appendix B ("The vectors": numbering of the coordinates). -/
def g32LatticeSupport (v : G32CharLattice) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin 44 => v.1 j ≠ 0).image (fun j => j.val + 1) ∪
    (Finset.univ.filter fun j : Fin 4 => v.2 j ≠ 0).image (fun j => j.val + 45)

example : g32LatticeSupport 0 = ∅ := by decide

/-- The weighted sum `Σ_i n_i a(χ_i)` in `X*(T)` over a list of rows.
Source: G32 v0.16, Proposition 4.5. -/
def g32CharSum (rows : List G32VectorRow) : G32CharLattice :=
  (rows.map fun r => r.n • g32SparseVec r.coords).sum

example : g32CharSum [] = 0 := rfl

/-- The weighted sum `Σ_i n_i a(χ_i)` of the printed integer coordinates, before reduction modulo 2.
Source: G32 v0.16, Appendix B ("Summing `n_i a(χ_i)` gives …"). -/
def g32IntCharSum (rows : List G32VectorRow) : Fin 48 → ℤ :=
  (rows.map fun r => r.n • g32SparseIntVec r.coords).sum

example : g32IntCharSum [] = 0 := rfl

/-- `e_ρ`, the third coordinate vector of `X*(T)` (the pair of `ρ` is printed coordinate `3`, index
`2` of the free part).
Source: G32 v0.16, Subsection 4.2 and Appendix B ("the pair of `ρ` is coordinate 3, so `e_ρ` is
the third coordinate vector"). -/
def g32ERho : G32CharLattice := (Pi.single (2 : Fin 44) 1, 0)

example : g32ERho.1 2 = 1 := rfl

/-- The rows with the coefficient of row `k` changed from `n_k` to `n_k + δ` (falsification checks).
Source: G32 v0.16, Table 2. -/
def g32PerturbCoeff (k : ℕ) (δ : ℤ) (rows : List G32VectorRow) : List G32VectorRow :=
  rows.map fun r => if r.i = k then { r with n := r.n + δ } else r

example : g32PerturbCoeff 1 0 [] = [] := rfl

/-! ## Item 2: G32 Appendix A, the rigid tuple, and the monodromy tuples of Proposition 6.3 -/

example {K : Type*} [Field K] (ω : K) : g32R1 ω 2 2 = 1 := rfl

example {K : Type*} [Field K] (ω : K) : g32R2 ω 3 3 = 1 := rfl

example {K : Type*} [Field K] (ω : K) : g32X ω 0 0 = -1 := rfl

example {K : Type*} [Field K] (ω : K) : g32Y ω 0 1 = 0 := rfl

/-- The residue `B₀ = diag(−3/4, −1/2, −1/2, 3/4)` of the rigid system.
Source: G32 v0.16, Appendix A (residues of the rigid system of Subsection 5.2). -/
def g32B0 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal ![-3/4, -1/2, -1/2, 3/4]

example : g32B0 0 0 = -3/4 := by simp [g32B0]

/-- The printed vector `u₁ = (1, 1, 0, 1)`.
Source: G32 v0.16, Appendix A. -/
def g32U1 : Fin 4 → ℚ := ![1, 1, 0, 1]

example : g32U1 2 = 0 := rfl

/-- The printed vector `v₁ = (119/648, 28/135, −41472/289, −187/3240)`.
Source: G32 v0.16, Appendix A. -/
def g32V1 : Fin 4 → ℚ := ![119/648, 28/135, -41472/289, -187/3240]

example : g32V1 1 = 28/135 := rfl

/-- The printed vector `u₂ = (−5598720/14161, 0, 1, 5598720/22253)`.
Source: G32 v0.16, Appendix A. -/
def g32U2 : Fin 4 → ℚ := ![-5598720/14161, 0, 1, 5598720/22253]

example : g32U2 2 = 1 := rfl

/-- The printed vector
`v₂ = (−2648107/3627970560, −1090397/755827200, 56/135, −2648107/18139852800)`.
Source: G32 v0.16, Appendix A. -/
def g32V2 : Fin 4 → ℚ :=
  ![-2648107/3627970560, -1090397/755827200, 56/135, -2648107/18139852800]

example : g32V2 2 = 56/135 := rfl

/-- The residue `B₅ = u₁ v₁ᵀ`.
Source: G32 v0.16, Appendix A. -/
def g32B5 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.vecMulVec g32U1 g32V1

example : g32B5 2 0 = 0 := by simp [g32B5, g32U1, Matrix.vecMulVec_apply]

/-- The residue `B₋₇ = u₂ v₂ᵀ`.
Source: G32 v0.16, Appendix A. -/
def g32B7 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.vecMulVec g32U2 g32V2

example : g32B7 1 0 = 0 := by simp [g32B7, g32U2, Matrix.vecMulVec_apply]

/-- The residue at infinity `B_∞ = −(B₀ + B₅ + B₋₇)`.
Source: G32 v0.16, Appendix A. -/
def g32BInf : Matrix (Fin 4) (Fin 4) ℚ := -(g32B0 + g32B5 + g32B7)

example : g32BInf = -(g32B0 + g32B5 + g32B7) := rfl


example : g32Cycle [1, 6] 0 = 5 := by decide


example : g32PermOfCycles [] = 1 := rfl


example : g32MonodromyCycles 3 1 = [[1, 4]] := rfl


example : g32Pi 0 1 0 = 5 := by decide


example {K : Type*} [Field K] : g32PermMatrix (K := K) 1 = 1 := by
  ext i j; simp [g32PermMatrix, Matrix.one_apply, eq_comm]


example {K : Type*} [Field K] (ω : K) (k : Fin 4) :
    g32CocycleTuple ω k 0 = g32R1 ω ⊗ₖ 1 := rfl


example : (0 : G32CocycleParam) 0 (0, 0) = 0 := rfl


example (ω : ℂ) (k : Fin 4) : g32CocycleQ ω k 0 = 1 := by
  simp [g32CocycleQ]


example (ω : ℂ) (k : Fin 4) (i : Fin 6) : g32CocycleC ω k 0 i = 0 := by
  simp [g32CocycleC]


example (ω : ℂ) (k : Fin 4) (a : G32CocycleParam) : g32CocycleF ω k a 0 = 0 := by
  simp [g32CocycleF]


example (ω : ℂ) (k : Fin 4) : G32InCocycleSpace ω k 0 := by
  simp [G32InCocycleSpace, g32CocycleC]


example (ω : ℂ) (k : Fin 4) (a : G32CocycleParam) : g32CocycleS ω k a 0 = 0 := by
  simp [g32CocycleS, g32CocycleC]

end HodgeLean.Papers
