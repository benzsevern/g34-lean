module

public import HodgeLean.Foundations.Program.MonodromyLinearProofs

/-!
# Monodromy linear algebra

Track E1, prefix `e1_`, the statements that use Mathlib only. The definitions are in
`MonodromyLinearDefs`.

What is claimed, as implications from the hypotheses of each statement, over a field (of
characteristic zero where marked) or over `ℚ`: `exp ∘ log = id` on unipotents, nilpotence of the
logarithm, independence of the exponent, the multiplicative Jordan decomposition, skewness of `N`
for an invariant bilinear form, the index of unipotence from the logarithm, existence,
uniqueness and the weight-one shape of the monodromy weight filtration, and Kronecker's step
(a lattice and eigenvalues of absolute value one give quasi-unipotence); the Tate logarithm, and
the hyperbolic matrix `[[2, 1], [1, 1]]` as a degenerate case.

What is not claimed: anything about variations of Hodge structure; those statements, and the
limit mixed Hodge structure, are in `LimitMixedHodge`.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

section LinearAlgebra
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The logarithm of a unipotent endomorphism is nilpotent.
Source: Bourbaki, *Groupes et algèbres de Lie*, ch. II, §6, no. 1. -/
theorem e1_logUnipotent_isNilpotent {A : Module.End K V} (hA : IsNilpotent (A - 1)) :
    IsNilpotent (e1_logUnipotent A) :=
  e1_logUnipotent_isNilpotent_aux hA

example : IsNilpotent (e1_logUnipotent (1 : Module.End K V)) :=
  e1_logUnipotent_isNilpotent (by simp)

/-- `exp (log A) = A` for unipotent `A` in characteristic zero.
Source: Bourbaki, *Groupes et algèbres de Lie*, ch. II, §6, no. 1; Humphreys, *Introduction to
Lie Algebras and Representation Theory*, §2.3. -/
theorem e1_expNil_logUnipotent [CharZero K] {A : Module.End K V} (hA : IsNilpotent (A - 1)) :
    e1_expNil (e1_logUnipotent A) = A :=
  e1_expNil_logUnipotent_aux hA

example [CharZero K] : e1_expNil (e1_logUnipotent (1 : Module.End K V)) = 1 :=
  e1_expNil_logUnipotent (by simp)

/-- The monodromy logarithm is always nilpotent: it is `0` or a multiple of the logarithm of a
unipotent endomorphism.
Source: Schmid, *Variation of Hodge structure: the singularities of the period mapping*, Invent.
Math. 22 (1973), §4. -/
theorem e1_monodromyLog_isNilpotent (T : Module.End K V) :
    IsNilpotent (e1_monodromyLog T) :=
  e1_monodromyLog_isNilpotent_aux T

example : IsNilpotent (e1_monodromyLog (1 : Module.End K V)) :=
  e1_monodromyLog_isNilpotent 1

/-- The monodromy logarithm does not depend on the exponent: for every `m > 0` with `T^m`
unipotent, `N = (1/m) log(T^m)`.
Source: Schmid, Invent. Math. 22 (1973), §4; Bourbaki, *Groupes et algèbres de Lie*, ch. II, §6
(`log(A^k) = k log A` for unipotent `A`). -/
theorem e1_monodromyLog_eq [CharZero K] {T : Module.End K V} {m : ℕ} (hm : 0 < m)
    (hT : IsNilpotent (T ^ m - 1)) :
    e1_monodromyLog T = ((m : K)⁻¹) • e1_logUnipotent (T ^ m) :=
  e1_monodromyLog_eq_aux hm hT

example [CharZero K] : e1_monodromyLog (1 : Module.End K V) =
    ((2 : ℕ) : K)⁻¹ • e1_logUnipotent ((1 : Module.End K V) ^ 2) :=
  e1_monodromyLog_eq two_pos (by simp)

/-- The multiplicative Jordan decomposition of a quasi-unipotent `T`: `N` commutes with `T`,
`exp(mN) = T^m`, and the semisimple part `T_s = T exp(-N)` satisfies `T_s^m = 1`, so
`T = T_s exp(N)` with `T_u = exp(N)`.
Source: Schmid, Invent. Math. 22 (1973), §4; Borel, *Linear Algebraic Groups*, §I.4 (Jordan
decomposition). -/
theorem e1_monodromyLog_jordan [CharZero K] {T : Module.End K V} {m : ℕ} (hm : 0 < m)
    (hT : IsNilpotent (T ^ m - 1)) :
    Commute T (e1_monodromyLog T) ∧ e1_expNil ((m : K) • e1_monodromyLog T) = T ^ m ∧
      (T * e1_expNil (-e1_monodromyLog T)) ^ m = 1 :=
  e1_monodromyLog_jordan_aux hm hT

example [CharZero K] : Commute (1 : Module.End K V) (e1_monodromyLog 1) :=
  (e1_monodromyLog_jordan one_pos (by simp)).1

/-- The logarithm of the unipotent part of an isometry of a bilinear form is skew:
`Q(Nx, y) + Q(x, Ny) = 0`. No nondegeneracy is needed: `s ↦ Q(T_u^s x, T_u^s y)` is a
polynomial in `s` that is constant on `ℤ`.
Source: Schmid, Invent. Math. 22 (1973), §4 (`N ∈ 𝔤_ℚ`); Cattani--Kaplan--Schmid, *Degeneration
of Hodge structures*, Ann. of Math. 123 (1986), §1. -/
theorem e1_monodromyLog_skew [CharZero K] (Q : LinearMap.BilinForm K V) {T : Module.End K V}
    (hT : ∀ x y, Q (T x) (T y) = Q x y) :
    ∀ x y, Q (e1_monodromyLog T x) y + Q x (e1_monodromyLog T y) = 0 :=
  e1_monodromyLog_skew_aux Q hT

example [CharZero K] (Q : LinearMap.BilinForm K V) (x y : V) :
    Q (e1_monodromyLog (1 : Module.End K V) x) y +
      Q x (e1_monodromyLog (1 : Module.End K V) y) = 0 :=
  e1_monodromyLog_skew Q (T := 1) (fun _ _ ↦ rfl) x y

/-- The index of unipotence from the logarithm: if `T^m` is unipotent and `N^{k+1} = 0`, then
`(T^m - 1)^{k+1} = 0`, since `T^m - 1 = exp(mN) - 1 = mN · u` with `u` invertible and commuting
with `N`.
Source: Schmid, Invent. Math. 22 (1973), §4; Bourbaki, *Groupes et algèbres de Lie*, ch. II,
§6. -/
theorem e1_pow_sub_one_pow_eq_zero [CharZero K] {T : Module.End K V} {m k : ℕ} (hm : 0 < m)
    (hT : IsNilpotent (T ^ m - 1)) (hN : e1_monodromyLog T ^ (k + 1) = 0) :
    (T ^ m - 1) ^ (k + 1) = 0 :=
  e1_pow_sub_one_pow_eq_zero_aux hm hT hN

example [CharZero K] (hN : e1_monodromyLog (1 : Module.End K V) ^ (0 + 1) = 0) :
    ((1 : Module.End K V) ^ 1 - 1) ^ (0 + 1) = 0 :=
  e1_pow_sub_one_pow_eq_zero one_pos (by simp) hN

/-- **Existence of the monodromy weight filtration.** For nilpotent `N` the explicit filtration
`e1_weightFiltration N w` is a weight filtration of `N` centred at `w`.
Source: Deligne, *La conjecture de Weil II*, Publ. Math. IHES 52 (1980), 1.6.1; Schmid, Invent.
Math. 22 (1973), Lemma 6.4 (via Jacobson--Morozov). -/
theorem e1_weightFiltration_isWeight {N : Module.End K V} (hN : IsNilpotent N) (w : ℤ) :
    e1_IsWeightFiltrationOf N w (e1_weightFiltration N w) :=
  e1_weightFiltration_isWeight_aux hN w

example (w : ℤ) : e1_IsWeightFiltrationOf (0 : Module.End K V) w (e1_weightFiltration 0 w) :=
  e1_weightFiltration_isWeight IsNilpotent.zero w

/-- **Uniqueness of the monodromy weight filtration.** Every weight filtration of `N` centred at
`w` is `e1_weightFiltration N w`.
Source: Deligne, *La conjecture de Weil II*, Publ. Math. IHES 52 (1980), 1.6.1; Schmid, Invent.
Math. 22 (1973), Lemma 6.4. -/
theorem e1_weightFiltration_unique {N : Module.End K V} {w : ℤ} {W : ℤ → Submodule K V}
    (h : e1_IsWeightFiltrationOf N w W) :
    W = e1_weightFiltration N w :=
  e1_weightFiltration_unique_aux h

example {N : Module.End K V} {w : ℤ} {W : ℤ → Submodule K V}
    (h : e1_IsWeightFiltrationOf N w W) (k : ℤ) : W k = e1_weightFiltration N w k :=
  congrFun (e1_weightFiltration_unique h) k

/-- **The weight filtration in weight one.** If `N² = 0`, then `W(N)` centred at `1` is
`0 ⊆ im N ⊆ ker N ⊆ V` in degrees `-1, 0, 1, 2`.
Source: Schmid, Invent. Math. 22 (1973), §6; Carlson--Müller-Stach--Peters, *Period Mappings and
Period Domains* (2017), ch. 13 (degenerations of curves and abelian varieties). -/
theorem e1_weightFiltration_weightOne {N : Module.End K V} (hN : N ^ 2 = 0) (k : ℤ) :
    e1_weightFiltration N 1 k =
      if k ≤ -1 then ⊥ else if k = 0 then LinearMap.range N
      else if k = 1 then LinearMap.ker N else ⊤ :=
  e1_weightFiltration_weightOne_aux hN k

example {N : Module.End K V} (hN : N ^ 2 = 0) :
    e1_weightFiltration N 1 0 = LinearMap.range N := by
  rw [e1_weightFiltration_weightOne hN]
  simp

end LinearAlgebra

section Rational
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **Kronecker's step of the monodromy theorem.** If `T` preserves a full lattice and every
complex eigenvalue of `T` has absolute value `1`, then some power `T^m`, `m > 0`, is unipotent:
the eigenvalues are algebraic integers all of whose conjugates have absolute value `1`, hence
roots of unity.
Source: Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, J. reine angew.
Math. 53 (1857); Schmid, Invent. Math. 22 (1973), Lemma 4.5 (Borel). -/
theorem e1_quasiUnipotent_of_lattice {T : Module.End ℚ V} {Λ : Submodule ℤ V}
    (hΛ : e1_IsIntegralLattice T Λ)
    (hT : ∀ μ : ℂ, Module.End.HasEigenvalue (T.baseChange ℂ) μ → ‖μ‖ = 1) :
    ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1) :=
  e1_quasiUnipotent_of_lattice_aux hΛ hT

example (hT : ∀ μ : ℂ, Module.End.HasEigenvalue ((1 : Module.End ℚ (Fin 2 → ℚ)).baseChange ℂ) μ →
      ‖μ‖ = 1) :
    ∃ m : ℕ, 0 < m ∧ IsNilpotent ((1 : Module.End ℚ (Fin 2 → ℚ)) ^ m - 1) :=
  e1_quasiUnipotent_of_lattice (e1_isIntegralLattice_one 2) hT

end Rational

section Tate

/-- The logarithm of the Tate monodromy `[[1, 1], [0, 1]]` is `[[0, 1], [0, 0]]`.
Source: Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 1. -/
theorem e1_tate_monodromyLog :
    e1_monodromyLog e1_tateT = e1_tateN :=
  e1_tate_monodromyLog_aux

example : IsNilpotent (e1_monodromyLog e1_tateT) := by
  rw [e1_tate_monodromyLog]
  exact ⟨2, by
    rw [e1_tateN, ← Matrix.toLin'_pow]
    ext v i
    fin_cases i <;> simp [pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- **Degenerate case.** The integral symplectic matrix `[[2, 1], [1, 1]]` is not quasi-unipotent:
its eigenvalues `(3 ± √5)/2` are not roots of unity. By `e1_monodromy_quasiUnipotent_weightOne`
it is the monodromy of no weight-one polarized variation over `Δ*` with an integral lattice.
Source: Schmid, Invent. Math. 22 (1973), Lemma 4.5; Katok--Hasselblatt, *Introduction to the
Modern Theory of Dynamical Systems*, §1.7. -/
theorem e1_hyperbolic_not_quasiUnipotent :
    ¬ ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_hyperbolicT ^ m - 1) :=
  e1_hyperbolic_not_quasiUnipotent_aux

example : ¬ IsNilpotent (e1_hyperbolicT ^ 1 - 1) := fun h ↦
  e1_hyperbolic_not_quasiUnipotent ⟨1, one_pos, h⟩

end Tate

end HodgeLean.Foundations.Program
