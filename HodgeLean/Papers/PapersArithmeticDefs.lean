module

public import Mathlib
public import HodgeLean.Foundations.Library.Curves.RiemannHurwitzBranchCount

@[expose] public section

/-! # Definitions for the compact paper results

Everything here is printed data from the posted manuscripts, transcribed exactly, together with the
elementary arithmetic functions the checks need. Nothing here mentions abelian varieties, curves or
Hodge structures: the identification of these numbers with geometric invariants is the papers' own
and is out of scope. -/

namespace HodgeLean.Papers

open Polynomial

/-! ## Norms from imaginary quadratic fields -/

/-- The norm of `a + b ω` from `ℚ(ω)` to `ℚ`, `ω² + ω + 1 = 0`: `(a + bω)(a + bω̄) = a² − ab + b²`.
Source: standard (`ω + ω̄ = −1`, `ω ω̄ = 1`); G32 v0.16, proof of Proposition 6.3. -/
def normOmega (a b : ℚ) : ℚ := a ^ 2 - a * b + b ^ 2

example (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (a b : ℚ) :
    ((a : ℂ) + b * ω) * ((a : ℂ) + b * ω ^ 2) = (normOmega a b : ℂ) := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  push_cast [normOmega]
  linear_combination (a * b : ℂ) * hω + (b : ℂ) ^ 2 * h3

/-- The norm of `a + b i` from `ℚ(i)` to `ℚ`: `a² + b²`.
Source: standard; QI v0.7, proof of Proposition 8.2; TT v0.16, Section 11. -/
def normGaussian (a b : ℚ) : ℚ := a ^ 2 + b ^ 2

example : normGaussian 1 1 = 2 := by norm_num [normGaussian]

/-- `a` and `b` have the same class in `ℚ^× / Nm K^×` for `K = ℚ(√−D)`: `a = b · Nm(x + y√−D)` for
some element of nonzero norm `x² + D y²`. For `D > 0` the nonzero norms are those of the nonzero
elements of `K`.
Source: G34 v1.5, Section 10 (classes in `ℚ^×/Nm K^×`); the norm form of `ℚ(√−D)`. -/
def SameNormClass (D a b : ℚ) : Prop :=
  ∃ x y : ℚ, x ^ 2 + D * y ^ 2 ≠ 0 ∧ a = b * (x ^ 2 + D * y ^ 2)

example (D : ℚ) : SameNormClass D 4 1 := ⟨2, 0, by norm_num, by norm_num⟩

/-! ## Item 3: G32 Proposition 6.3 -/

/-- The printed Gram matrix `h_0` of G32 Proposition 6.3 (`prop:disc`), with `ω` any element of a
field `K` (in the paper, a primitive cube root of unity in `K = ℚ(√−3)`). Entries transcribed
exactly as printed, row by row.
Source: G32 v0.16 (`weil-nonsplit-g32-v0.16`), proof of Proposition 6.3. -/
def g32H0 {K : Type*} [Field K] (ω : K) : Matrix (Fin 6) (Fin 6) K :=
  !![2/3, -1/3, 0, -ω - 1/3, -2/3 * ω, 0;
     -1/3, 2/3, 0, ω + 2/3, 1/3 * ω, 0;
     0, 0, 1/3, 0, 0, -1/3 * ω;
     ω + 2/3, -ω - 1/3, 0, 2/3, -2/3 * ω, 0;
     2/3 * ω + 2/3, -1/3 * ω - 1/3, 0, 2/3 * ω + 2/3, -2/3, 0;
     0, 0, 1/3 * ω + 1/3, 0, 0, -1/3]

example {K : Type*} [Field K] (ω : K) : g32H0 ω 2 5 = -1/3 * ω := rfl

/-- The printed characteristic polynomial of G32 Proposition 6.3, in its expanded form
`x⁶ − 4/3 x⁵ − 26/9 x⁴ + 41/27 x³ + 19/27 x² − 22/81 x − 2/81`.
Source: G32 v0.16, proof of Proposition 6.3. -/
noncomputable def g32Charpoly : ℚ[X] :=
  X ^ 6 - C (4/3) * X ^ 5 - C (26/9) * X ^ 4 + C (41/27) * X ^ 3 + C (19/27) * X ^ 2
    - C (22/81) * X - C (2/81)

example : g32Charpoly.eval 0 = -2/81 := by simp [g32Charpoly]; norm_num

/-- The real roots of a rational polynomial, with multiplicity.
Source: Mathlib `Polynomial.roots`, `Polynomial.map`. -/
noncomputable def realRoots (p : ℚ[X]) : Multiset ℝ := (p.map (algebraMap ℚ ℝ)).roots

example : realRoots (X - C 2) = {2} := by
  simp [realRoots, Polynomial.map_sub, Polynomial.roots_X_sub_C]

/-- The number of positive real roots of a rational polynomial, with multiplicity.
Source: Sylvester's law of inertia reads the signature of a Hermitian matrix off the signs of the
roots of its characteristic polynomial (G32 v0.16, proof of Proposition 6.3). -/
noncomputable def posRealRootCount (p : ℚ[X]) : ℕ := ((realRoots p).filter (0 < ·)).card

example : posRealRootCount 0 = 0 := by simp [posRealRootCount, realRoots]

/-- The number of negative real roots of a rational polynomial, with multiplicity.
Source: as for `posRealRootCount`. -/
noncomputable def negRealRootCount (p : ℚ[X]) : ℕ := ((realRoots p).filter (· < 0)).card

example : negRealRootCount 0 = 0 := by simp [negRealRootCount, realRoots]

/-! ## Item 4: QI Proposition 8.2 -/

/-- The printed Gram matrix `h_0` of QI Proposition 8.2 (`prop:dominance`), with `ι` any element of
a field `K` (in the paper, `i ∈ K = ℚ(i)`). Entries transcribed exactly as printed, row by row.
Source: QI v0.7, proof of Proposition 8.2. -/
def qiH0 {K : Type*} [Field K] (ι : K) : Matrix (Fin 6) (Fin 6) K :=
  !![-2, 1 + ι, 0, -1 - ι, 2 + ι, -1 + ι;
     1 - ι, 2, 2 * ι, 0, -1 - 3 * ι, 2;
     0, -2 * ι, 0, ι, 0, -1 - ι;
     -1 + ι, 0, -ι, 0, ι, 0;
     2 - ι, -1 + 3 * ι, 0, -ι, -1, 3/2 + 1/2 * ι;
     -1 - ι, 2, -1 + ι, 0, 3/2 - 1/2 * ι, 0]

example {K : Type*} [Field K] (ι : K) : qiH0 ι 4 5 = 3/2 + 1/2 * ι := rfl

/-! ## Item 7: multiplicities and Hodge numbers from local monodromy -/

/-- The local monodromy of one branch point, recorded by the eigenvalue angles `α_k ∈ [0, 1)` of
`τ(g_j)` (eigenvalues `e^{2πiα_k}`).
Source: G32 v0.16, Subsection 3.1 (definitions of `c_τ` and `age`). -/
abbrev Angles := List ℚ

/-- `c_τ(g) = rk(τ(g) − 1)`: the number of nonzero angles.
Source: G32 v0.16, Subsection 3.1. -/
def rankDefect (θ : Angles) : ℕ := θ.countP (· ≠ 0)

example : rankDefect [1/3, 0, 0, 0] = 1 := by norm_num [rankDefect]

/-- `age τ(g) = Σ_k α_k`.
Source: G32 v0.16, Subsection 3.1. -/
def age (θ : Angles) : ℚ := θ.sum

example : age [0, 0, 1/2, 1/2] = 1 := by norm_num [age]

/-- The angles of `τ(g⁻¹)`: `α ↦ 1 − α` on the nonzero angles.
Source: eigenvalues of the inverse are the inverse eigenvalues. -/
def invAngles (θ : Angles) : Angles := θ.map fun a => if a = 0 then 0 else 1 - a

example : invAngles [1/3, 0] = [2/3, 0] := by norm_num [invAngles]

/-- The first formula of G32 Proposition 3.1: `m_τ = −2d + Σ_j c_τ(g_j)`.
Source: G32 v0.16, Proposition 3.1; QI v0.7, Proposition 3.1; G34 v1.5, Proposition 3.1. -/
def defectMultiplicity (d : ℕ) (data : List Angles) : ℤ :=
  -2 * (d : ℤ) + ((data.map rankDefect).sum : ℤ)

example : defectMultiplicity 1 [[1/2], [1/2], [1/2]] = 1 := by
  norm_num [defectMultiplicity, rankDefect]

/-- The second formula of G32 Proposition 3.1 (Chevalley–Weil):
`dim Hom_G(τ, H⁰(C, K_C)) = Σ_j age τ(g_j⁻¹) − d`.
Source: G32 v0.16, Proposition 3.1; QI v0.7, Proposition 3.1; G34 v1.5, Proposition 3.1. -/
def holomorphicMultiplicity (d : ℕ) (data : List Angles) : ℚ :=
  ((data.map fun θ => age (invAngles θ)).sum) - d

example : holomorphicMultiplicity 1 [[1/2], [1/2], [1/2]] = 1/2 := by
  norm_num [holomorphicMultiplicity, age, invAngles]

/-- The G32 class datum (Definition 3.5), as angles of `ρ(g_j)` on `K⁴`: six points in `𝓡₁`
(eigenvalues `(ω, 1, 1, 1)`), six in `𝓡₂` (`(ω², 1, 1, 1)`), one in `𝓘` (`(1, 1, −1, −1)`).
Source: G32 v0.16, Subsection 3.3, Definition 3.5 and proof of Lemma 3.6. -/
def g32Angles : List Angles :=
  List.replicate 6 [1/3, 0, 0, 0] ++ List.replicate 6 [2/3, 0, 0, 0] ++ [[0, 0, 1/2, 1/2]]

example : g32Angles.length = 13 := by decide

/-- The branch orders of the G32 class datum: twelve reflections of order 3, one involution.
Source: G32 v0.16, Definition 3.5 and proof of Lemma 3.6. -/
def g32BranchOrders : List ℕ := List.replicate 12 3 ++ [2]

example : g32BranchOrders.length = 13 := by decide

/-- The G34 class datum (Section 9), as angles of `σ(g_j)` on `K⁶`: twenty reflections, each with
eigenvalues `−1` once and `1` five times.
Source: G34 v1.5 (`weil-qsqrt3-v1.5`), Section 9 and proof of Lemma 9.1. -/
def g34Angles : List Angles := List.replicate 20 [1/2, 0, 0, 0, 0, 0]

example : g34Angles.length = 20 := by decide

/-- The angles of `i x₁` in QI Lemma 8.1: eigenvalues `∓1`, four of each.
Source: QI v0.7, proof of Lemma 8.1. -/
def qiAnglesIX1 : Angles := [0, 0, 0, 0, 1/2, 1/2, 1/2, 1/2]

example : qiAnglesIX1.length = 8 := by decide

/-- The angles of `i x₂` in QI Lemma 8.1, from the printed eigenvalues of `x₂` (characteristic
polynomial `Φ₂²Φ₆Φ₁₂`: `−1` twice, the primitive sixth and twelfth roots of unity) multiplied by
`i` (angle `1/4`), reduced modulo 1: `3/4, 3/4` from `−1`; `5/12, 1/12` from `e^{±2πi/6}`;
`1/3, 2/3, 5/6, 1/6` from `e^{2πik/12}`, `k = 1, 5, 7, 11`.
Source: QI v0.7, Section 8.1 and proof of Lemma 8.1 (which prints `c_σ(ix₂) = 8` and the angle
sum `4`). -/
def qiAnglesIX2 : Angles := [3/4, 3/4, 5/12, 1/12, 1/3, 2/3, 5/6, 1/6]

example : qiAnglesIX2.length = 8 := by decide

/-- The QI class datum (Section 8.1), as angles of `σ(g_j)` on `K⁸`: ten reflections of `W(E₈)`
(angles `(0⁷, 1/2)`), then `i x₁` and `i x₂`.
Source: QI v0.7, Section 8.1 and proof of Lemma 8.1. -/
def qiAngles : List Angles :=
  List.replicate 10 [0, 0, 0, 0, 0, 0, 0, 1/2] ++ [qiAnglesIX1, qiAnglesIX2]

example : qiAngles.length = 12 := by decide

/-! ## Item 8: admissibility and slot arithmetic -/

/-- The type column of G32 Table 1: `U` unramified, `S` ramified with simple exponents, `S*` the
rows that use Lemma 4.3.
Source: G32 v0.16, Appendix B, Table 1. -/
inductive SupplierKind
  | U
  | S
  | Sstar
  deriving DecidableEq, Repr

example : SupplierKind.U ≠ SupplierKind.S := by decide

/-- One row of G32 Table 1: `i`, `n_i`, `|H'_i|`, `m`, `q`, `s`, `h`, `d` (`none` for `--`), the
exponents as pairs `(a, k)` for `a^k`, and the type.
Source: G32 v0.16, Appendix B, Table 1 (column order as printed). -/
structure G32SupplierRow where
  i : ℕ
  n : ℤ
  orderH : ℕ
  m : ℕ
  q : ℕ
  s : ℕ
  h : ℕ
  d : Option ℕ
  exps : List (ℕ × ℕ)
  kind : SupplierKind
  deriving DecidableEq, Repr

example : (⟨1, -1, 3, 3, 0, 0, 0, none, [], .U⟩ : G32SupplierRow).m = 3 := rfl

/-- G32 Table 1, the fifty-one suppliers of Proposition 4.5, transcribed exactly.
Source: G32 v0.16, Appendix B ("The character identity"), Table 1 ("The suppliers."). -/
def g32WitnessTable : List G32SupplierRow :=
  [
    ⟨1, (-1), 155520, 3, 0, 12, 10, some 1, [(1, 6), (2, 6)], .S⟩,
    ⟨2, (-1), 3456, 6, 108, 12, 226, some 3, [(3, 12)], .S⟩,
    ⟨3, 1, 4320, 6, 115, 12, 240, some 3, [(3, 12)], .S⟩,
    ⟨4, 1, 1728, 3, 221, 108, 548, some 1, [(1, 54), (2, 54)], .S⟩,
    ⟨5, (-1), 486, 3, 905, 288, 2096, some 1, [(1, 144), (2, 144)], .S⟩,
    ⟨6, 1, 144, 6, 3505, 12, 7020, some 3, [(3, 12)], .S⟩,
    ⟨7, 1, 1944, 3, 229, 96, 552, some 1, [(1, 48), (2, 48)], .S⟩,
    ⟨8, (-1), 648, 6, 685, 288, 1656, some 2, [(2, 144), (4, 144)], .S⟩,
    ⟨9, (-2), 486, 6, 913, 96, 1920, some 2, [(2, 48), (4, 48)], .S⟩,
    ⟨10, (-3), 486, 6, 913, 384, 2208, some 2, [(2, 192), (4, 192)], .S⟩,
    ⟨11, (-1), 486, 6, 913, 96, 1920, some 2, [(2, 48), (4, 48)], .S⟩,
    ⟨12, (-2), 486, 6, 913, 384, 2208, some 2, [(2, 192), (4, 192)], .S⟩,
    ⟨13, (-1), 24, 12, 21025, 72, 42120, some 6, [(6, 72)], .Sstar⟩,
    ⟨14, (-1), 24, 12, 21025, 72, 42120, some 6, [(6, 72)], .Sstar⟩,
    ⟨15, (-1), 96, 12, 5257, 18, 10530, some 6, [(6, 18)], .Sstar⟩,
    ⟨16, 1, 15, 15, 33697, 0, 67392, none, [], .U⟩,
    ⟨17, (-1), 1296, 6, 339, 144, 820, some 2, [(2, 72), (4, 72)], .S⟩,
    ⟨18, (-1), 36, 6, 14017, 96, 28128, some 3, [(3, 96)], .S⟩,
    ⟨19, (-1), 1152, 6, 436, 12, 882, some 3, [(3, 12)], .S⟩,
    ⟨20, 1, 144, 6, 3397, 324, 7116, some 2, [(2, 162), (4, 162)], .S⟩,
    ⟨21, 1, 972, 3, 449, 192, 1088, some 1, [(1, 96), (2, 96)], .S⟩,
    ⟨22, (-1), 576, 6, 871, 0, 1740, none, [], .U⟩,
    ⟨23, 1, 108, 3, 4385, 432, 9200, some 1, [(1, 216), (2, 216)], .S⟩,
    ⟨24, (-1), 1152, 6, 430, 36, 894, some 3, [(3, 36)], .S⟩,
    ⟨25, (-1), 576, 6, 871, 12, 1752, some 3, [(3, 12)], .S⟩,
    ⟨26, (-1), 576, 6, 769, 324, 1860, some 2, [(2, 162), (4, 162)], .S⟩,
    ⟨27, (-1), 486, 3, 913, 96, 1920, some 1, [(1, 48), (2, 48)], .S⟩,
    ⟨28, (-1), 486, 6, 913, 288, 2112, some 2, [(2, 144), (4, 144)], .S⟩,
    ⟨29, (-1), 486, 3, 913, 384, 2208, some 1, [(1, 192), (2, 192)], .S⟩,
    ⟨30, (-1), 324, 6, 1537, 48, 3120, some 3, [(3, 48)], .S⟩,
    ⟨31, 1, 18, 6, 28057, 96, 56208, some 3, [(3, 96)], .S⟩,
    ⟨32, (-1), 648, 3, 685, 288, 1656, some 1, [(1, 144), (2, 144)], .S⟩,
    ⟨33, (-1), 432, 3, 989, 108, 2084, some 1, [(1, 54), (2, 54)], .S⟩,
    ⟨34, (-1), 480, 15, 1045, 0, 2088, none, [], .U⟩,
    ⟨35, (-1), 432, 3, 989, 540, 2516, some 1, [(1, 270), (2, 270)], .S⟩,
    ⟨36, (-1), 384, 6, 1306, 36, 2646, some 3, [(3, 36)], .S⟩,
    ⟨37, (-1), 144, 6, 3073, 12, 6156, some 3, [(3, 12)], .S⟩,
    ⟨38, (-1), 144, 3, 3505, 0, 7008, none, [], .U⟩,
    ⟨39, 1, 144, 6, 3505, 12, 7020, some 3, [(3, 12)], .S⟩,
    ⟨40, 1, 144, 3, 3397, 324, 7116, some 1, [(1, 162), (2, 162)], .S⟩,
    ⟨41, 1, 54, 6, 9361, 0, 18720, none, [], .U⟩,
    ⟨42, 1, 576, 3, 769, 324, 1860, some 1, [(1, 162), (2, 162)], .S⟩,
    ⟨43, (-1), 432, 6, 989, 4, 1980, some 3, [(3, 4)], .S⟩,
    ⟨44, (-1), 432, 3, 989, 108, 2084, some 1, [(1, 54), (2, 54)], .S⟩,
    ⟨45, (-1), 486, 3, 905, 384, 2192, some 1, [(1, 192), (2, 192)], .S⟩,
    ⟨46, (-2), 432, 6, 1159, 48, 2364, some 3, [(3, 48)], .S⟩,
    ⟨47, (-1), 432, 3, 989, 432, 2408, some 1, [(1, 216), (2, 216)], .S⟩,
    ⟨48, (-1), 384, 6, 1306, 0, 2610, none, [], .U⟩,
    ⟨49, (-1), 324, 12, 1369, 288, 3024, some 4, [(4, 144), (8, 144)], .S⟩,
    ⟨50, 1, 243, 3, 1825, 576, 4224, some 1, [(1, 288), (2, 288)], .S⟩,
    ⟨51, (-1), 216, 3, 1979, 1080, 5036, some 1, [(1, 540), (2, 540)], .S⟩
  ]

example : g32WitnessTable.length = 51 := by decide

/-- The exponent multiset of a row, with `a^k` expanded to `k` copies of `a`.
Source: G32 v0.16, Appendix B (notation `a^k`). -/
def expandExps (e : List (ℕ × ℕ)) : List ℕ := e.flatMap fun p => List.replicate p.2 p.1

example : expandExps [(1, 2), (2, 1)] = [1, 1, 2] := by decide

/-- Schoen's simplicity: after reordering, `α_{2i} = −α_{2i−1}` in `ℤ/m` for all `i`, i.e. the
exponents can be split into pairs with sum `≡ 0 (mod m)`.
Source: G32 v0.16, Subsection 4.1 (following Schoen, *Hodge classes on self-products of a variety
with an automorphism*, Compositio 65 (1988), §1). -/
def IsSimpleExps (m : ℕ) (α : List ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), (L.flatMap fun p => [p.1, p.2]).Perm α ∧ ∀ p ∈ L, (p.1 + p.2) % m = 0

example : IsSimpleExps 3 [1, 2] := ⟨[(1, 2)], List.Perm.refl _, by decide⟩

/-- The greatest common divisor of `m` and the exponents (column `d` of G32 Table 1).
Source: G32 v0.16, Appendix B ("`d = gcd(m, α)` for ramified rows"). -/
def gcdExps (m : ℕ) (e : List (ℕ × ℕ)) : ℕ := e.foldl (fun g p => Nat.gcd g p.1) m

example : gcdExps 6 [(2, 3), (4, 3)] = 2 := by decide

/-- One slot of a product supplier: order `e`, branch points `s`, `d` = gcd of `e` and its branch
exponents, reduced order `e'`.
Source: QI v0.7, Appendix C, Table 4 (slots `(e, s, d, e')`). -/
structure QISlot where
  e : ℕ
  s : ℕ
  d : ℕ
  e' : ℕ
  deriving DecidableEq, Repr

example : (⟨4, 6732, 1, 4⟩ : QISlot).e' = 4 := rfl

/-- One row of QI Table 4: the genus `g_X` of `C/H'_l` and the slots of the printed integral lift.
Source: QI v0.7, Appendix C, Table 4. -/
structure QISlotRow where
  genus : ℕ
  slots : List QISlot
  deriving DecidableEq, Repr

example : (⟨1, []⟩ : QISlotRow).slots = [] := rfl

/-- The slots of the `w₃` row: the lift `−χ₅ + 9χ₈ + 12χ₉ + 11χ₁₀ − χ₁₃ + 11χ₁₉` with `e = 12`,
`d = 1` and `s` read off the text after Table 4 (`201 712` for `χ₅, χ₉, χ₁₀`; `112` for `χ₈`;
`201 688` for `χ₁₃`; `124` for `χ₁₉`); a coefficient `n` gives `|n|` slots.
Source: QI v0.7, Appendix C, Table 4 and the paragraph after it. -/
def qiW3Slots : List QISlot :=
  List.replicate 1 ⟨12, 201712, 1, 12⟩ ++ List.replicate 9 ⟨12, 112, 1, 12⟩ ++
    List.replicate 12 ⟨12, 201712, 1, 12⟩ ++ List.replicate 11 ⟨12, 201712, 1, 12⟩ ++
    List.replicate 1 ⟨12, 201688, 1, 12⟩ ++ List.replicate 11 ⟨12, 124, 1, 12⟩

example : qiW3Slots.length = 45 := by decide

/-- QI Table 4, the slot data of the three product suppliers, rows `w₁`, `w₂`, `w₃`.
Source: QI v0.7, Appendix C, Table 4 ("Slot data of the three product suppliers."). -/
def qiSlotTable : List QISlotRow :=
  [⟨3259, [⟨4, 6732, 1, 4⟩, ⟨12, 20, 1, 12⟩]⟩,
   ⟨5341793, [⟨4, 1176, 1, 4⟩, ⟨12, 1236, 1, 12⟩, ⟨12, 1236, 1, 12⟩, ⟨12, 1176, 3, 4⟩]⟩,
   ⟨1730347, qiW3Slots⟩]

example : qiSlotTable.length = 3 := by decide

/-- The `(s, h)` pairs printed after QI Table 4 for the characters of the `w₃` lift (`χ₅, χ₉, χ₁₀`
share one pair).
Source: QI v0.7, Appendix C, paragraph after Table 4. -/
def qiW3SH : List (ℕ × ℕ) := [(201712, 3662404), (112, 3460804), (201688, 3662380), (124, 3460816)]

example : qiW3SH.length = 4 := by decide

/-- One row of the table in QI Example 8.5: order `e`, branch points `s`, `h = 2g_X − 2 + s`,
`d`, and the imbalances `2p_t − h` at `t = 1, 5, 7, 11`.
Source: QI v0.7, Example 8.5. -/
structure QIExampleSlot where
  e : ℕ
  s : ℕ
  h : ℕ
  d : ℕ
  imbalance : List ℤ
  deriving DecidableEq, Repr

example : (⟨4, 6732, 13248, 1, [-4, -4, 4, 4]⟩ : QIExampleSlot).h = 13248 := rfl

/-- The two slots `ψ₁, ψ₂` of QI Example 8.5 (genus `g_X = 3259`).
Source: QI v0.7, Example 8.5 (the table). -/
def qiExample85 : List QIExampleSlot :=
  [⟨4, 6732, 13248, 1, [-4, -4, 4, 4]⟩, ⟨12, 20, 6536, 1, [4, 4, -4, -4]⟩]

example : qiExample85.length = 2 := by decide

/-- The componentwise sum of a list of imbalance vectors.
Source: QI v0.7, Definition 4.8 (`δ_t = Σ_χ n_χ (p_{χ^t} − q_{χ^t})`, summed over slots). -/
def sumImbalance (l : List (List ℤ)) : List ℤ := l.foldr (List.zipWith (· + ·)) [0, 0, 0, 0]

example : sumImbalance [[1, 2, 3, 4], [-1, -2, -3, -4]] = [0, 0, 0, 0] := by decide

end HodgeLean.Papers
