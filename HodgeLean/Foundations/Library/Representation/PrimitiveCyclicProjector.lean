module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicProjectorProofs
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The rational dimension of a primitive cyclic projector

Implication from the character theory of a finite group acting on a lattice to the rational
dimension of the range of its primitive cyclic projector. For `σ : G →* AddMonoid.End Λ` on a
free abelian group of finite rank, a subgroup `H ≤ G` and a character `χ : H →* ℂˣ` of order `m`,
with `e := ∑ g, coeff H χ g • σ g`:

1. `range_sum_coeff_smul`: on any complex representation, the range of `∑ g, coeff H χ g • ρ g`
   is `⨆_{t < m, (t, m) = 1} V^{H, χ^t}`;
2. `finrank_eigen_pow_eq_of_rational`: on a finite-dimensional complex representation whose
   character values are rational, `dim V^{H, χ^t} = dim V^{H, χ}` for every `t` prime to `m`;
3. `finrank_range_rationalMap`: `dim_ℚ range (e ⊗ ℚ) = φ(m) · dim_ℂ (ℂ ⊗ Λ)^{H, χ}`.

Statements 1 and 3 rest on the one-step leaves A, B1–B3, C1–C4 and D1–D3 below; statement 2 on
C1–C3. The scope is finite-group representation theory over `ℚ` and `ℂ`; nothing here is about
a cover, a Jacobian or the G34 family (Unit 5 instantiates it at the marked periods, see
`Papers/G34/PrimitiveCyclicProjectorChecks.lean`).
-/

noncomputable section

namespace HodgeLean.Foundations.PrimitiveCyclicProjector

open scoped TensorProduct

variable {G : Type} [Group G] [Fintype G]

/-! ## Statement 1 and its leaves -/

/-- **Leaf A.** On `H`, the primitive cyclic coefficient is the sum `∑_{t < m, (t, m) = 1} χ(h)^t`
of the primitive powers of `χ` (Ramanujan's sum `c_m(k) = ∑_{d ∣ (m, k)} d μ(m/d)` for
`χ(h) = ζ_m^k`). Source: Hardy–Wright, An Introduction to the Theory of Numbers, §16.6, Theorem 271
(Ramanujan's sum as a divisor sum), citation not checked against the text; Serre, Linear
Representations of Finite Groups, §12.1 (the conjugates `χ^t` of a character, `t` prime to `m`),
citation not checked against the text. -/
public theorem coeff_eq_sum_pow (H : Subgroup G) (χ : H →* ℂˣ) (h : H) :
    (coeff H χ h : ℂ) = ∑ t ∈ coprimeExponents (orderOf χ), ((χ h : ℂˣ) : ℂ) ^ t :=
  coeff_eq_sum_pow_aux H χ h

/-- **Leaf B1.** The averaging projectors `|H|⁻¹ ∑_h ψ(h)⁻¹ ρ(h)` of two distinct characters of
`H` are orthogonal.
Source: Serre, §2.6, Theorem 8 (the projections onto distinct isotypic components; the
orthogonality relations of §2.3), citation not checked against the text. -/
public theorem eigenProj_mul_eigenProj {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (H : Subgroup G) {ψ φ : H →* ℂˣ} (hne : ψ ≠ φ) :
    rfd_eigenProj ρ H ψ * rfd_eigenProj ρ H φ = 0 :=
  eigenProj_mul_eigenProj_aux ρ H hne

/-- **Leaf B2.** `∑ g, coeff H χ g • ρ g = |H| • ∑_{t} π_{χ^t}`, the sum running over the primitive
powers of `χ`. Source: Serre, §2.6, Theorem 8 (`p_i = (n_i/g) ∑ χ_i(s)* ρ(s)`), citation not checked
against the text; with leaf A and `t ↦ m − t` on the exponents prime to `m`. -/
public theorem sum_coeff_smul_eq {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ) :
    ∑ g, (coeff H χ g : ℂ) • ρ g =
      (Nat.card H : ℂ) • ∑ t ∈ coprimeExponents (orderOf χ), rfd_eigenProj ρ H (χ ^ t) :=
  sum_coeff_smul_eq_aux ρ H χ

/-- **Leaf B3.** The range of a finite sum of pairwise orthogonal idempotents is the supremum of
their ranges. Source: Lang, Algebra, Chapter XVII, §1 (decomposition by orthogonal idempotents),
citation not checked against the text. -/
public theorem range_sum_of_orthogonal {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (s : Finset ι) (P : ι → Module.End R M) (hidem : ∀ i ∈ s, P i * P i = P i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    LinearMap.range (∑ i ∈ s, P i) = ⨆ i ∈ s, LinearMap.range (P i) :=
  range_sum_of_orthogonal_aux s P hidem horth

/-- **Statement 1.** On any complex representation, the range of the primitive cyclic projector of
`(H, χ)` is the sum of the eigenspaces `V^{H, χ^t}` of the primitive powers of `χ`. Source: G34
v1.5, §4.1 (the primitive projector `P_χ` and the decomposition of its image into the spaces `V_t`),
checked against source; Serre, §2.6, Theorem 8, citation not checked against the text. -/
public theorem range_sum_coeff_smul {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ) :
    LinearMap.range (∑ g, (coeff H χ g : ℂ) • ρ g) =
      ⨆ t ∈ coprimeExponents (orderOf χ), rfd_eigen ρ H (χ ^ t) :=
  range_sum_coeff_smul_aux ρ H χ

/-! ## Statement 2 and its leaves -/

/-- **Leaf C1.** The trace of the averaging projector `π_ψ` is `dim V^{H, ψ}`. Source: Serre, §2.6,
Theorem 8 (`p_i` is a projection onto `W_i`), citation not checked against the text; the trace of an
idempotent is its rank. -/
public theorem trace_eigenProj {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (ψ : H →* ℂˣ) :
    LinearMap.trace ℂ W (rfd_eigenProj ρ H ψ) = (Module.finrank ℂ (rfd_eigen ρ H ψ) : ℂ) :=
  trace_eigenProj_aux ρ H ψ

/-- **Leaf C2.** A rational polynomial whose value at a primitive `m`-th root of unity `ζ` is
rational has the same value at every `ζ^t` with `t` prime to `m`: the minimal polynomial of `ζ` over
`ℚ` is the irreducible cyclotomic polynomial `Φ_m`, whose roots are these `ζ^t`. Source: Serre,
§12.1 and §12.4 (the Galois group `Gal(ℚ(ζ_m)/ℚ) ≅ (ℤ/m)ˣ` acting by `ζ ↦ ζ^t`), citation not
checked against the text; Mathlib `Polynomial.cyclotomic.irreducible_rat`. -/
public theorem aeval_pow_eq_of_aeval_eq {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (P : Polynomial ℚ) (q : ℚ) (hP : Polynomial.aeval ζ P = (q : ℂ)) {t : ℕ}
    (ht : t.Coprime m) : Polynomial.aeval (ζ ^ t) P = (q : ℂ) :=
  aeval_pow_eq_of_aeval_eq_aux hζ P q hP ht

/-- **Leaf C3.** If the character of `ρ` is rational, there are a primitive `m`-th root of unity
`ζ` and a rational polynomial `P` with `tr π_{χ^t} = P(ζ^t)` for every `t`: write
`χ(h)⁻¹ = ζ^{e_h}` and take `P = |H|⁻¹ ∑_h χ_ρ(h) X^{e_h}`.
Source: Serre, §2.6, Theorem 8, citation not checked against the text. -/
public theorem exists_trace_eigenProj_eq_aeval {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ)
    (hrat : ∀ g, ∃ q : ℚ, LinearMap.trace ℂ W (ρ g) = (q : ℂ)) :
    ∃ (ζ : ℂ) (P : Polynomial ℚ), IsPrimitiveRoot ζ (orderOf χ) ∧
      ∀ t : ℕ, LinearMap.trace ℂ W (rfd_eigenProj ρ H (χ ^ t)) = Polynomial.aeval (ζ ^ t) P :=
  exists_trace_eigenProj_eq_aeval_aux ρ H χ hrat

/-- **Statement 2.** If the character of a finite-dimensional complex representation takes rational
values, then `dim V^{H, χ^t} = dim V^{H, χ}` for every `t` prime to the order of `χ`: the Galois
automorphism `ζ ↦ ζ^t` fixes the character and sends `χ` to `χ^t`. Source: G34 v1.5, §4.1 ("all
`V_t` have the same dimension `h`"), checked against source; Serre, §12.1 and §12.4 (rational
characters are fixed by `Gal(ℚ(ζ_m)/ℚ)`), citation not checked against the text. -/
public theorem finrank_eigen_pow_eq_of_rational {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ)
    (hrat : ∀ g, ∃ q : ℚ, LinearMap.trace ℂ W (ρ g) = (q : ℂ)) {t : ℕ}
    (ht : t.Coprime (orderOf χ)) :
    Module.finrank ℂ (rfd_eigen ρ H (χ ^ t)) = Module.finrank ℂ (rfd_eigen ρ H χ) :=
  finrank_eigen_pow_eq_of_rational_aux ρ H χ hrat ht

/-! ## Statement 3 and its leaves -/

/-- **Leaf C4.** The complexified action of a group on a free abelian group of finite rank has
rational (integral) traces.
Source: Mathlib `LinearMap.trace_baseChange`. -/
public theorem complexAction_trace_rat {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (σ : G →* AddMonoid.End Λ) (g : G) :
    ∃ q : ℚ, LinearMap.trace ℂ (ℂ ⊗[ℤ] Λ) (complexAction σ g) = (q : ℂ) :=
  complexAction_trace_rat_aux σ g

/-- **Leaf D1.** Over a field `K` of characteristic zero, the rank of `f ⊗ K` is the rank of the
image of the integral endomorphism `f`: `K` is flat over `ℤ`, so `range (f ⊗ K) = K ⊗ range f`.
Source: Bourbaki, Commutative Algebra, Chapter I, §2.3 (flatness of torsion-free modules over a
principal ideal domain), citation not checked against the text; Mathlib `Module.finrank_baseChange`.
-/
public theorem finrank_range_baseChange (K : Type) [Field K] [CharZero K] {Λ : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (f : Λ →+ Λ) :
    Module.finrank K (LinearMap.range ((AddMonoidHom.toIntLinearMap f).baseChange K)) =
      Module.finrank ℤ (LinearMap.range (AddMonoidHom.toIntLinearMap f)) :=
  finrank_range_baseChange_aux K f

/-- **Leaf D2.** The complex extension of `∑ g, a g • σ g` is `∑ g, a g • (σ g ⊗ ℂ)`.
Source: Mathlib `LinearMap.baseChange_add` and `LinearMap.baseChange_smul`. -/
public theorem baseChange_integralAction {Λ : Type} [AddCommGroup Λ]
    (σ : G →* AddMonoid.End Λ) (a : G → ℤ) :
    (AddMonoidHom.toIntLinearMap (Program.G34Native.integralAction σ a)).baseChange ℂ =
      ∑ g, (a g : ℂ) • complexAction σ g :=
  baseChange_integralAction_aux σ a

/-- **Leaf D3.** The eigenspaces of the primitive powers of `χ` are independent, so the dimension of
their sum is the sum of their dimensions (the powers `χ^t`, `t < m`, are distinct). Source: Serre,
Linear Representations of Finite Groups, §2.6, Theorem 8 (the canonical decomposition: the isotypic
components of `Res_H V`, here the eigenspaces of distinct characters of `H`, form a direct sum),
citation not checked against the text; `supplier_weightSpaces_independent`. -/
public theorem finrank_iSup_eigen_pow {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℂ ↥(⨆ t ∈ coprimeExponents (orderOf χ), rfd_eigen ρ H (χ ^ t) : Submodule ℂ W) =
      ∑ t ∈ coprimeExponents (orderOf χ), Module.finrank ℂ (rfd_eigen ρ H (χ ^ t)) :=
  finrank_iSup_eigen_pow_aux ρ H χ

/-- **Statement 3.** For a finite group acting on a free abelian group `Λ` of finite rank, the
range of the rational extension of the primitive cyclic projector of `(H, χ)` has dimension
`φ(m) · dim_ℂ (ℂ ⊗ Λ)^{H, χ}`, with `m` the order of `χ`.
Source: G34 v1.5, §4.1 ("all `V_t` have the same dimension `h`") and Proposition 4.6
(`dim P_i = φ(m_i) h_i / 2`, the abelian-variety form of this count), checked against source;
Serre, §12.1, citation not checked against the text. -/
public theorem finrank_range_rationalMap {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (σ : G →* AddMonoid.End Λ) (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℚ (LinearMap.range (rationalMap σ (coeff H χ))) =
      (orderOf χ).totient * Module.finrank ℂ (rfd_eigen (complexAction σ) H χ) :=
  finrank_range_rationalMap_aux σ H χ

example := @finrank_range_rationalMap
example := @finrank_eigen_pow_eq_of_rational
example := @range_sum_coeff_smul

#print axioms coeff_eq_sum_pow
#print axioms eigenProj_mul_eigenProj
#print axioms sum_coeff_smul_eq
#print axioms range_sum_of_orthogonal
#print axioms range_sum_coeff_smul
#print axioms trace_eigenProj
#print axioms aeval_pow_eq_of_aeval_eq
#print axioms exists_trace_eigenProj_eq_aeval
#print axioms finrank_eigen_pow_eq_of_rational
#print axioms complexAction_trace_rat
#print axioms finrank_range_baseChange
#print axioms baseChange_integralAction
#print axioms finrank_iSup_eigen_pow
#print axioms finrank_range_rationalMap

/-! ## A computed instance: `m = 6` on `ℤ[ζ₆] ≅ ℤ²`

`G = H = ℤ/6` acts on `ℤ²` through the companion matrix `A` of `Φ₆ = X² − X + 1` (so `A` acts
as `ζ₆` on `ℤ[ζ₆]`), and `χ` sends the generator to `exp(2πi/6)`. The coefficients
`coeff ⊤ χ` are `2, 1, −1, −2, −1, 1`, the projector is `2 + A − A² − 2A³ − A⁴ + A⁵ = 6`, so its
rational range is all of `ℚ²`: dimension `2 = φ(6) · 1`. Statement 3 then forces
`dim (ℂ²)^{χ} = 1`, and the variant with `m − 1 = 5` in place of `φ(6) = 2` is false here. -/

section Hexagonal

open scoped Matrix

/-- The cyclic homomorphism `k ↦ x ^ k` from `ℤ/n`, for `x ^ n = 1`. -/
def hexPowHom {M : Type*} [Monoid M] (n : ℕ) [NeZero n] (x : M) (hx : x ^ n = 1) :
    Multiplicative (ZMod n) →* M where
  toFun k := x ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

/-- The companion matrix of `Φ₆`. -/
abbrev hexMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 1]

theorem hexMatrix_pow_six : hexMatrix ^ 6 = 1 := by decide

/-- `ℤ/6` acting on `ℤ²` through powers of the companion matrix of `Φ₆`. -/
def hexAction : Multiplicative (ZMod 6) →* AddMonoid.End (Fin 2 → ℤ) :=
  (DistribMulAction.toAddMonoidEnd (Module.End ℤ (Fin 2 → ℤ)) (Fin 2 → ℤ)).comp
    ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℤ ≃ₐ[ℤ] _).toRingEquiv.toMonoidHom.comp
      (hexPowHom 6 hexMatrix hexMatrix_pow_six))

theorem hexAction_apply (g : Multiplicative (ZMod 6)) (x : Fin 2 → ℤ) :
    hexAction g x = (hexMatrix ^ (Multiplicative.toAdd g).val) *ᵥ x := rfl

theorem hexRoot_prim :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))) 6 :=
  Complex.isPrimitiveRoot_exp 6 (by norm_num)

/-- The unit `exp(2πi/6)`. -/
def hexUnit : ℂˣ := (hexRoot_prim.isUnit (by norm_num)).unit

theorem hexUnit_prim : IsPrimitiveRoot hexUnit 6 := hexRoot_prim.isUnit_unit (by norm_num)

/-- The character of `ℤ/6` sending the generator to `exp(2πi/6)`. -/
def hexChar : (⊤ : Subgroup (Multiplicative (ZMod 6))) →* ℂˣ :=
  (hexPowHom 6 hexUnit hexUnit_prim.pow_eq_one).comp (⊤ : Subgroup _).subtype

theorem hexChar_apply (g : (⊤ : Subgroup (Multiplicative (ZMod 6)))) :
    hexChar g = hexUnit ^ (Multiplicative.toAdd (g : Multiplicative (ZMod 6))).val := rfl

theorem hexChar_orderOf : orderOf hexChar = 6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · ext g
    rw [MonoidHom.pow_apply, hexChar_apply, ← pow_mul, mul_comm, pow_mul,
      hexUnit_prim.pow_eq_one, one_pow, MonoidHom.one_apply]
  · intro p hp hdvd h
    have hp6 : p = 2 ∨ p = 3 := by
      rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 from hdvd) with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
    have h1 := congrArg (fun ψ : (⊤ : Subgroup (Multiplicative (ZMod 6))) →* ℂˣ =>
      ψ ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩) h
    simp only [MonoidHom.pow_apply, hexChar_apply, MonoidHom.one_apply] at h1
    rw [← pow_mul, hexUnit_prim.pow_eq_one_iff_dvd] at h1
    rcases hp6 with rfl | rfl <;> revert h1 <;> decide

/-- The coefficient table `2, 1, −1, −2, −1, 1`, as a divisor sum with explicit Möbius values. -/
def hexTable (g : Multiplicative (ZMod 6)) : ℤ :=
  ∑ d ∈ Nat.divisors 6, if 6 ∣ (Multiplicative.toAdd g).val * (6 / d) then
    (d : ℤ) * (if 6 / d = 1 ∨ 6 / d = 6 then 1 else -1) else 0

theorem hexCoeff_eq (g : Multiplicative (ZMod 6)) :
    coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar g = hexTable g := by
  simp only [coeff, dif_pos (Subgroup.mem_top g), hexChar_orderOf, hexTable]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hiff : hexChar ⟨g, Subgroup.mem_top g⟩ ^ (6 / d) = 1 ↔
      6 ∣ (Multiplicative.toAdd g).val * (6 / d) := by
    rw [hexChar_apply, ← pow_mul, hexUnit_prim.pow_eq_one_iff_dvd]
  have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
    have : Nat.divisors 6 = {1, 2, 3, 6} := by decide
    rw [this] at hd
    simpa using hd
  have hμ : ArithmeticFunction.moebius (6 / d) =
      (if 6 / d = 1 ∨ 6 / d = 6 then 1 else -1 : ℤ) := by
    have h6 : ArithmeticFunction.moebius 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by norm_num),
        ArithmeticFunction.moebius_apply_prime Nat.prime_two,
        ArithmeticFunction.moebius_apply_prime Nat.prime_three]
      norm_num
    rcases hd' with rfl | rfl | rfl | rfl
    · simpa using h6
    · simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_three
    · simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two
    · simp
  rw [hμ]
  exact if_congr hiff rfl rfl

theorem hexMatrix_sum :
    ∑ g : Multiplicative (ZMod 6), hexTable g • hexMatrix ^ (Multiplicative.toAdd g).val =
      (6 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

theorem hexProjector_apply (x : Fin 2 → ℤ) :
    Program.G34Native.integralAction hexAction
      (coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar) x = (6 : ℤ) • x := by
  have hc : coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar = hexTable :=
    funext hexCoeff_eq
  rw [hc]
  have key := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M *ᵥ x) hexMatrix_sum
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at key
  have hsum : ∀ s : Finset (Multiplicative (ZMod 6)),
      (∑ g ∈ s, hexTable g • hexAction g) x = ∑ g ∈ s, hexTable g • hexAction g x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  rw [← key]
  exact hsum Finset.univ

theorem hexRational :
    rationalMap hexAction (coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar) =
      (6 : ℚ) • LinearMap.id := by
  have hlin : AddMonoidHom.toIntLinearMap (Program.G34Native.integralAction hexAction
      (coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar)) = (6 : ℤ) • LinearMap.id :=
    LinearMap.ext hexProjector_apply
  rw [rationalMap, hlin, LinearMap.baseChange_smul, LinearMap.baseChange_id]
  exact (Int.cast_smul_eq_zsmul ℚ 6 LinearMap.id).symm.trans (by norm_num)

/-- The computed rational dimension at `m = 6`: the range is all of `ℚ ⊗ ℤ² ≅ ℚ²`. -/
theorem hex_finrank_range :
    Module.finrank ℚ (LinearMap.range (rationalMap hexAction
      (coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar))) = 2 := by
  rw [hexRational, LinearMap.range_smul _ _ (by norm_num), LinearMap.range_id, finrank_top,
    Module.finrank_baseChange, Module.finrank_fin_fun]

/-- Non-vacuity at `m = 6`: statement 3 evaluates to `2 = φ(6) · dim (ℂ²)^{χ}`, which forces
`dim (ℂ²)^{χ} = 1`. -/
example : Module.finrank ℂ
    (rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar) = 1 := by
  have h := finrank_range_rationalMap hexAction (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar
  rw [hex_finrank_range, hexChar_orderOf, show Nat.totient 6 = 2 by decide] at h
  omega

/-! ### The eigenspace side at `m = 6`, evaluated without statement 3

`ℂ ⊗[ℤ] ℤ² ≅ ℂ²` through `TensorProduct.piScalarRight`. The vector `1 ⊗ e₀ − ζ₆ ⊗ e₁` is a
`χ`-eigenvector (since `ζ₆² − ζ₆ + 1 = 0`), and `1 ⊗ e₀` is not one (its image under the generator
is `1 ⊗ e₁`). So `(ℂ²)^{χ}` is neither `⊥` nor `⊤`, and its dimension is `1`. Together with
`hex_finrank_range` this evaluates both sides of statement 3 independently: `2 = φ(6) · 1`. A
halved factor `φ(6)/2 · dim` would force `dim (ℂ²)^{χ} = 2`, that is `(ℂ²)^{χ} = ⊤`, which
`hex_e0_not_mem` excludes. -/

theorem hexComplex_apply (g : Multiplicative (ZMod 6)) (c : ℂ) (x : Fin 2 → ℤ) :
    complexAction hexAction g (c ⊗ₜ[ℤ] x) =
      c ⊗ₜ[ℤ] ((hexMatrix ^ (Multiplicative.toAdd g).val) *ᵥ x) := rfl

theorem hexGen_pow (g : Multiplicative (ZMod 6)) :
    Multiplicative.ofAdd (1 : ZMod 6) ^ (Multiplicative.toAdd g).val = g := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val]

theorem hexUnit_quadratic : ((hexUnit : ℂˣ) : ℂ) ^ 2 - (hexUnit : ℂ) + 1 = 0 := by
  have hz : IsPrimitiveRoot ((hexUnit : ℂˣ) : ℂ) 6 := IsPrimitiveRoot.coe_units_iff.2 hexUnit_prim
  have h6 : ((hexUnit : ℂˣ) : ℂ) ^ 6 = 1 := hz.pow_eq_one
  have h3 : ((hexUnit : ℂˣ) : ℂ) ^ 3 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : ((hexUnit : ℂˣ) : ℂ) ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3' : ((hexUnit : ℂˣ) : ℂ) ^ 3 + 1 = 0 := by
    have hprod : (((hexUnit : ℂˣ) : ℂ) ^ 3 - 1) * (((hexUnit : ℂˣ) : ℂ) ^ 3 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hprod with h | h
    · exact absurd (sub_eq_zero.1 h) h3
    · exact h
  have hprod : (((hexUnit : ℂˣ) : ℂ) + 1) * (((hexUnit : ℂˣ) : ℂ) ^ 2 - (hexUnit : ℂ) + 1) = 0 := by
    linear_combination h3'
  rcases mul_eq_zero.1 hprod with h | h
  · exact absurd (by linear_combination (((hexUnit : ℂˣ) : ℂ) - 1) * h) h2
  · exact h

theorem hexMul_e0 : hexMatrix *ᵥ ![1, 0] = ![0, 1] := by decide

theorem hexMul_e1 : hexMatrix *ᵥ ![0, 1] = ![-1, 1] := by decide

theorem hexE_tmul (c : ℂ) (a b : ℤ) :
    TensorProduct.piScalarRight ℤ ℂ ℂ (Fin 2) (c ⊗ₜ[ℤ] ![a, b]) = ![(a : ℂ) * c, (b : ℂ) * c] := by
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [zsmul_eq_mul]

theorem hexGen_vec :
    complexAction hexAction (Multiplicative.ofAdd 1)
        ((1 : ℂ) ⊗ₜ[ℤ] ![1, 0] - ((hexUnit : ℂˣ) : ℂ) ⊗ₜ[ℤ] ![0, 1]) =
      ((hexUnit : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℤ] ![1, 0] - ((hexUnit : ℂˣ) : ℂ) ⊗ₜ[ℤ] ![0, 1]) := by
  apply (TensorProduct.piScalarRight ℤ ℂ ℂ (Fin 2)).injective
  rw [map_sub (complexAction hexAction (Multiplicative.ofAdd 1)), hexComplex_apply,
    hexComplex_apply,
    show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 6))).val = 1 from rfl, pow_one,
    hexMul_e0, hexMul_e1, map_smul, map_sub, map_sub, hexE_tmul, hexE_tmul, hexE_tmul, hexE_tmul]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Int.cast_zero,
      Int.cast_one, Int.cast_neg]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, Int.cast_zero, Int.cast_one, Int.cast_neg]
    linear_combination hexUnit_quadratic

theorem hex_mem_eigen :
    (1 : ℂ) ⊗ₜ[ℤ] ![1, 0] - ((hexUnit : ℂˣ) : ℂ) ⊗ₜ[ℤ] ![0, 1] ∈
      rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar := by
  refine fun h => ?_
  have hpow : ∀ n : ℕ, (complexAction hexAction (Multiplicative.ofAdd (1 : ZMod 6)) ^ n)
      ((1 : ℂ) ⊗ₜ[ℤ] ![1, 0] - ((hexUnit : ℂˣ) : ℂ) ⊗ₜ[ℤ] ![0, 1]) =
      ((hexUnit : ℂˣ) : ℂ) ^ n •
        ((1 : ℂ) ⊗ₜ[ℤ] ![1, 0] - ((hexUnit : ℂˣ) : ℂ) ⊗ₜ[ℤ] ![0, 1]) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hexGen_vec, smul_smul, ← pow_succ]
  rw [hexChar_apply, Units.val_pow_eq_pow_val, ← hpow, ← map_pow, hexGen_pow]

theorem hex_eigenVec_ne_zero :
    (1 : ℂ) ⊗ₜ[ℤ] ![1, 0] - ((hexUnit : ℂˣ) : ℂ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ) ≠ 0 := by
  intro h0
  have h2 := congrArg (fun w => TensorProduct.piScalarRight ℤ ℂ ℂ (Fin 2) w 0) h0
  simp [hexE_tmul] at h2

theorem hex_e0_not_mem :
    (1 : ℂ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ) ∉
      rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar := by
  intro hmem
  have h1 : complexAction hexAction (Multiplicative.ofAdd 1) ((1 : ℂ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ)) =
      ((hexChar ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩ : ℂˣ) : ℂ) •
        ((1 : ℂ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ)) :=
    hmem ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
  rw [hexComplex_apply,
    show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 6))).val = 1 from rfl, pow_one,
    hexMul_e0] at h1
  have h2 := congrArg (fun w => TensorProduct.piScalarRight ℤ ℂ ℂ (Fin 2) w 1) h1
  simp [hexE_tmul] at h2

/-- The eigenspace dimension at `m = 6`, computed directly: `(ℂ²)^{χ}` is a proper nonzero
subspace of the two-dimensional `ℂ ⊗[ℤ] ℤ²`. -/
theorem hex_finrank_eigen : Module.finrank ℂ
    (rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar) = 1 := by
  have hbot : rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6)))
      hexChar ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨_, hex_mem_eigen, hex_eigenVec_ne_zero⟩
  have htop : rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6)))
      hexChar ≠ ⊤ := fun h => hex_e0_not_mem (h ▸ Submodule.mem_top)
  have hlt := Submodule.finrank_lt htop
  rw [Module.finrank_baseChange, Module.finrank_fin_fun] at hlt
  have hpos : Module.finrank ℂ (rfd_eigen (complexAction hexAction)
      (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar) ≠ 0 :=
    fun h => hbot (Submodule.finrank_eq_zero.1 h)
  omega

/-- A check at `m = 6`: the eigenspace is neither `⊥` nor `⊤`, evaluated directly. -/
example : rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar ≠ ⊥ ∧
    rfd_eigen (complexAction hexAction) ⊤ hexChar ≠ ⊤ :=
  ⟨(Submodule.ne_bot_iff _).2 ⟨_, hex_mem_eigen, hex_eigenVec_ne_zero⟩,
    fun h => hex_e0_not_mem (h ▸ Submodule.mem_top)⟩

/-- Both sides of statement 3 at `m = 6`, each computed without statement 3: the left side is
`hex_finrank_range` (the map is `6 • id`), the right side `φ(6) · 1` uses `hex_finrank_eigen`. -/
example : Module.finrank ℚ (LinearMap.range (rationalMap hexAction
      (coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar))) =
    (orderOf hexChar).totient * Module.finrank ℂ
      (rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar) := by
  rw [hex_finrank_range, hex_finrank_eigen, hexChar_orderOf, show Nat.totient 6 = 2 by decide]

/-- Falsification check at `m = 6`: the halved factor `φ(6)/2 = 1` would give
`2 = 1 · dim (ℂ²)^{χ}`, but the directly computed dimension is `1`. -/
example : Module.finrank ℚ (LinearMap.range (rationalMap hexAction
      (coeff (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar))) ≠
    ((orderOf hexChar).totient / 2) * Module.finrank ℂ
      (rfd_eigen (complexAction hexAction) (⊤ : Subgroup (Multiplicative (ZMod 6))) hexChar) := by
  rw [hex_finrank_range, hex_finrank_eigen, hexChar_orderOf, show Nat.totient 6 = 2 by decide]
  decide

/-- Falsification check at `m = 6`: with `m − 1 = 5` in place of `φ(6) = 2`, statement 3 would
read `2 = 5 · dim (ℂ²)^{χ}`, which no natural number satisfies. -/
example : ¬ ∃ r : ℕ, 2 = (6 - 1) * r := by
  rintro ⟨r, hr⟩
  omega

example : (6 : ℕ).totient * 1 ≠ (6 - 1) * 1 := by decide

end Hexagonal

end HodgeLean.Foundations.PrimitiveCyclicProjector
