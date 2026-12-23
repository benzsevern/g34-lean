module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.FinCases

/-!
# Monodromy linear algebra: definitions

Track E1, the part that uses Mathlib only. The truncated exponential and logarithm
(`e1_expNil`, `e1_logUnipotent`), the logarithm of the unipotent part of an endomorphism
(`e1_monodromyLog`), the weight filtration of a nilpotent endomorphism by an explicit formula
(`e1_weightFiltration`) and the property it is meant to have (`e1_IsWeightFiltrationOf`), integral
lattices (`e1_IsIntegralLattice`), and the Tate and hyperbolic matrices. The variations over the
punctured disc that use them are in `LimitMixedHodgeDefs`.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

section LinearAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The exponential of an endomorphism, truncated at the dimension: `Σ_{j < dim V} N^j / j!`.
For nilpotent `N` (so `N^{dim V} = 0`) this is `exp N`.
Source: Bourbaki, *Groupes et algèbres de Lie*, ch. II, §6, no. 1 (exponential of nilpotent
endomorphisms); Humphreys, *Introduction to Lie Algebras and Representation Theory*, §2.3. -/
def e1_expNil (N : Module.End K V) : Module.End K V :=
  ∑ j ∈ Finset.range (Module.finrank K V), ((j.factorial : K)⁻¹) • N ^ j

example : e1_expNil (0 : Module.End K K) = 1 := by
  simp [e1_expNil]

/-- The logarithm of an endomorphism, truncated at the dimension:
`Σ_{1 ≤ j ≤ dim V} (-1)^{j+1} (A - 1)^j / j`. For unipotent `A` this is `log A`.
Source: Bourbaki, *Groupes et algèbres de Lie*, ch. II, §6, no. 1 (logarithm of unipotent
endomorphisms); Schmid, *Variation of Hodge structure: the singularities of the period
mapping*, Invent. Math. 22 (1973), §4. -/
def e1_logUnipotent (A : Module.End K V) : Module.End K V :=
  ∑ j ∈ Finset.range (Module.finrank K V), ((-1 : K) ^ j / (j + 1)) • (A - 1) ^ (j + 1)

example : e1_logUnipotent (1 : Module.End K V) = 0 := by
  simp [e1_logUnipotent]

open scoped Classical in
/-- The logarithm of the unipotent part of `T`: `(1/m) log(T^m)` for the least `m > 0` with
`T^m` unipotent, and `0` if there is no such `m`. For quasi-unipotent `T = T_s T_u` this is
`log T_u`, since `T^m = T_u^m` when `T_s^m = 1`.
Source: Schmid, Invent. Math. 22 (1973), §4 (the monodromy logarithm `N`); Griffiths,
*Periods of integrals on algebraic manifolds: summary of main results and discussion of open
problems*, Bull. AMS 76 (1970), §10. -/
def e1_monodromyLog (T : Module.End K V) : Module.End K V :=
  if h : ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1) then
    ((Nat.find h : K)⁻¹) • e1_logUnipotent (T ^ Nat.find h)
  else 0

example : e1_monodromyLog (1 : Module.End K V) = 0 := by
  unfold e1_monodromyLog
  split_ifs <;> simp [e1_logUnipotent]

/-- The weight filtration of a nilpotent endomorphism `N`, centred at `w`:
`W_k = Σ_{j ≥ max(0, w - k)} ker N^{k - w + j + 1} ∩ im N^j`. On a Jordan block
`e, Ne, …, N^ℓ e` it puts `N^i e` in weight `w + ℓ - 2i`.
Source: Deligne, *La conjecture de Weil II*, Publ. Math. IHES 52 (1980), 1.6.1; Schmid,
Invent. Math. 22 (1973), Lemma 6.4; Steenbrink--Zucker, *Variation of mixed Hodge structure I*,
Invent. Math. 80 (1985), §2. -/
def e1_weightFiltration (N : Module.End K V) (w k : ℤ) : Submodule K V :=
  ⨆ (j : ℕ) (_ : w - k ≤ (j : ℤ)),
    LinearMap.ker (N ^ (k - w + j + 1).toNat) ⊓ LinearMap.range (N ^ j)

example (w : ℤ) : e1_weightFiltration (0 : Module.End K V) w w = ⊤ := by
  refine le_antisymm le_top (le_iSup₂_of_le 0 (by simp) ?_)
  simp [Module.End.one_eq_id]

/-- `W` is a weight filtration of `N` centred at `w`: increasing, exhaustive and separated,
`N W_k ⊆ W_{k-2}`, and `N^k : Gr_{w+k} → Gr_{w-k}` is surjective and injective for every
`k ≥ 0`, written without quotients.
Source: Deligne, *La conjecture de Weil II*, 1.6.1; Schmid, Invent. Math. 22 (1973), Lemma 6.4;
Cattani--Kaplan--Schmid, *Degeneration of Hodge structures*, Ann. of Math. 123 (1986), §1. -/
structure e1_IsWeightFiltrationOf (N : Module.End K V) (w : ℤ) (W : ℤ → Submodule K V) :
    Prop where
  mono : Monotone W
  bot : ∃ a, W a = ⊥
  top : ∃ c, W c = ⊤
  map_le : ∀ k, (W k).map N ≤ W (k - 2)
  surj : ∀ k : ℕ, (W (w + k)).map (N ^ k) ⊔ W (w - k - 1) = W (w - k)
  inj : ∀ k : ℕ, ∀ x ∈ W (w + k), (N ^ k) x ∈ W (w - k - 1) → x ∈ W (w + k - 1)

example (N : Module.End K V) (w : ℤ) (W : ℤ → Submodule K V)
    (h : e1_IsWeightFiltrationOf N w W) (k : ℤ) : (W k).map N ≤ W (k - 2) :=
  h.map_le k

end LinearAlgebra

section Lattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- An integral structure for `T`: a finitely generated subgroup `Λ` spanning `V` over `ℚ` (a
full lattice) with `T Λ ⊆ Λ`. For the monodromy of a variation this is the integral local
system `H_ℤ` restricted to the reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4 (Borel's lemma uses the integral structure);
Griffiths, Bull. AMS 76 (1970), §10. -/
structure e1_IsIntegralLattice (T : Module.End ℚ V) (Λ : Submodule ℤ V) : Prop where
  fg : Λ.FG
  span_eq : Submodule.span ℚ (Λ : Set V) = ⊤
  mapsTo : ∀ x ∈ Λ, T x ∈ Λ

/-- The standard lattice `ℤⁿ ⊆ ℚⁿ`.
Source: Bourbaki, *Algèbre*, ch. VII, §4 (lattices). -/
def e1_stdLattice (n : ℕ) : Submodule ℤ (Fin n → ℚ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin n)))

theorem e1_isIntegralLattice_one (n : ℕ) :
    e1_IsIntegralLattice (1 : Module.End ℚ (Fin n → ℚ)) (e1_stdLattice n) where
  fg := Submodule.fg_span (Set.finite_range _)
  span_eq := by
    rw [e1_stdLattice, Submodule.span_span_of_tower]
    exact (Pi.basisFun ℚ (Fin n)).span_eq
  mapsTo _ hx := hx

example : e1_IsIntegralLattice (1 : Module.End ℚ (Fin 2 → ℚ)) (e1_stdLattice 2) :=
  e1_isIntegralLattice_one 2

end Lattice

section Witnesses

/-- The monodromy `T = [[1, 1], [0, 1]]` of the Tate curve, on `ℚ²`.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V (the Tate
curve); Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1. -/
def e1_tateT : Module.End ℚ (Fin 2 → ℚ) :=
  Matrix.toLin' !![1, 1; 0, 1]

example : e1_tateT (Pi.single 1 1) = ![1, 1] := by
  ext i; fin_cases i <;> simp [e1_tateT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Its logarithm `N = [[0, 1], [0, 0]]`.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1. -/
def e1_tateN : Module.End ℚ (Fin 2 → ℚ) :=
  Matrix.toLin' !![0, 1; 0, 0]

example : e1_tateN (Pi.single 1 1) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The hyperbolic integral symplectic matrix `[[2, 1], [1, 1]]` (trace `3`, determinant `1`),
which is not quasi-unipotent.
Source: Katok--Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, §1.7
(hyperbolic toral automorphisms). -/
def e1_hyperbolicT : Module.End ℚ (Fin 2 → ℚ) :=
  Matrix.toLin' !![2, 1; 1, 1]

example : LinearMap.toMatrix' e1_hyperbolicT = !![2, 1; 1, 1] := by
  simp [e1_hyperbolicT]

end Witnesses

end HodgeLean.Foundations.Program
