module

public import HodgeLean.Adapters.NormalConeB3ConeDim
public import HodgeLean.Adapters.NormalConeB3HerbrandFamily

@[expose] public section

/-! # Diagonal cone coefficient: the truncation of the extended Rees algebra

For ideals `I ≤ K` of a ring `B`, every Laurent polynomial of the extended Rees algebra
`D = B[I t⁻¹, t]` has its coefficients of negative degree in `I`, so reducing coefficients modulo
`K` gives a Laurent polynomial without negative terms, that is a polynomial. This is a ring map
`D → (B/K)[t]`, sending `t` to `X` and `b` to its class.
-/

noncomputable section
namespace HodgeLean.Adapters
open LaurentPolynomial Pointwise

universe u

/-- A Laurent polynomial without terms of negative degree is a polynomial.
Source: Mathlib, `LaurentPolynomial.trunc_C_mul_T`. -/
theorem a3b3_toLaurent_trunc {R : Type u} [CommRing R] (f : LaurentPolynomial R)
    (hf : ∀ n : ℤ, n < 0 → f.coeff n = 0) : Polynomial.toLaurent (trunc f) = f := by
  classical
  conv_rhs => rw [show f = f.coeff.sum (fun n a => C a * T n) by
    ext m
    simp [← single_eq_C_mul_T]]
  conv_lhs => rw [show f = f.coeff.sum (fun n a => C a * T n) by
    ext m
    simp [← single_eq_C_mul_T]]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun n hn => ?_
  have hn0 : 0 ≤ n := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hn) (hf n (not_le.1 h))
  rw [trunc_C_mul_T, if_pos hn0, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
    Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X, T_pow]
  congr 2
  simp [Int.toNat_of_nonneg hn0]

section trunc
variable {B : Type u} [CommRing B] (I K : Ideal B) (hIK : I ≤ K)

include hIK in
/-- The reduction modulo `K` of a Laurent polynomial of the extended Rees algebra of `I ≤ K` has no
terms of negative degree. -/
theorem a3b3_laurentRed_coeff_neg (g : a3cc3_deformationAlgebra I) (n : ℤ) (hn : n < 0) :
    (a3b3_laurentRed K (g : LaurentPolynomial B)).coeff n = 0 := by
  have hg := (a3cc3_mem_deformationAlgebra_iff I _).1 g.2 n
  simp only [a3b3_laurentRed, AddMonoidAlgebra.coeff_mapRingHom, Ideal.Quotient.eq_zero_iff_mem]
  refine hIK (Ideal.pow_le_self ?_ hg)
  omega

/-- The truncation `D → (B/K)[X]` of the extended Rees algebra of `I ≤ K`.
Source: Fulton, *Intersection Theory*, second edition, §5.1 (the family over the line). -/
def a3b3_reesTrunc : a3cc3_deformationAlgebra I →+* Polynomial (B ⧸ K) where
  toFun g := trunc (a3b3_laurentRed K (g : LaurentPolynomial B))
  map_zero' := by simp
  map_one' := by
    rw [show ((1 : a3cc3_deformationAlgebra I) : LaurentPolynomial B) = Polynomial.toLaurent 1 by
      simp, a3b3_laurentRed_toLaurent, Polynomial.map_one, Polynomial.trunc_toLaurent]
  map_add' a b := by simp
  map_mul' a b := by
    have ha := a3b3_toLaurent_trunc (a3b3_laurentRed K (a : LaurentPolynomial B))
      (a3b3_laurentRed_coeff_neg I K hIK a)
    have hb := a3b3_toLaurent_trunc (a3b3_laurentRed K (b : LaurentPolynomial B))
      (a3b3_laurentRed_coeff_neg I K hIK b)
    change trunc (a3b3_laurentRed K ((a : LaurentPolynomial B) * b)) =
      trunc (a3b3_laurentRed K (a : LaurentPolynomial B)) *
        trunc (a3b3_laurentRed K (b : LaurentPolynomial B))
    calc trunc (a3b3_laurentRed K ((a : LaurentPolynomial B) * b))
        = trunc (a3b3_laurentRed K (a : LaurentPolynomial B) *
            a3b3_laurentRed K (b : LaurentPolynomial B)) := by rw [map_mul]
      _ = trunc (Polynomial.toLaurent (trunc (a3b3_laurentRed K (a : LaurentPolynomial B))) *
            Polynomial.toLaurent (trunc (a3b3_laurentRed K (b : LaurentPolynomial B)))) := by
          rw [ha, hb]
      _ = _ := by rw [← map_mul, Polynomial.trunc_toLaurent]

theorem a3b3_reesTrunc_algebraMap (a : B) :
    a3b3_reesTrunc I K hIK (algebraMap B _ a) = Polynomial.C (Ideal.Quotient.mk K a) := by
  change trunc (a3b3_laurentRed K (C a)) = _
  rw [a3b3_laurentRed_C, ← Polynomial.toLaurent_C, Polynomial.trunc_toLaurent]

theorem a3b3_reesTrunc_parameter :
    a3b3_reesTrunc I K hIK (a3cc3_parameter I) = Polynomial.X := by
  change trunc (a3b3_laurentRed K (T 1)) = _
  rw [a3b3_laurentRed_T, ← Polynomial.toLaurent_X, Polynomial.trunc_toLaurent]

theorem a3b3_reesTrunc_surjective : Function.Surjective (a3b3_reesTrunc I K hIK) := by
  intro p
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  refine ⟨Polynomial.aeval (a3cc3_parameter I) q, ?_⟩
  change trunc (a3b3_laurentRed K ((Polynomial.aeval (a3cc3_parameter I) q :
    a3cc3_deformationAlgebra I) : LaurentPolynomial B)) = _
  rw [a3b3_val_aeval_parameter, a3b3_laurentRed_toLaurent, Polynomial.trunc_toLaurent]

end trunc

section herbrand
variable {R κ : Type u} [CommRing R] [Field κ] (τ : R →+* Polynomial κ)

/-- An element acting on `κ[X]` as `X - c` has Herbrand difference one on `κ[X]`.
Source: Mathlib, `Polynomial.irreducible_X_sub_C` and
`PrincipalIdealRing.isMaximal_of_irreducible`. -/
theorem a3b3_herbrand_polynomial (hτ : Function.Surjective τ) (r : R) (c : κ)
    (hr : τ r = Polynomial.X - Polynomial.C c) :
    letI := τ.toAlgebra
    a3e_herbrand r (Polynomial κ) = 1 := by
  letI := τ.toAlgebra
  have hsmul : ∀ (a : R) (p : Polynomial κ), a • p = τ a * p := fun a p => Algebra.smul_def a p
  have hX : (Polynomial.X - Polynomial.C c : Polynomial κ) ≠ 0 := Polynomial.X_sub_C_ne_zero c
  have hker : Module.length R (a3e_kerSMul r (Polynomial κ)) = 0 := by
    rw [Module.length_eq_zero_iff]
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : r • (a : Polynomial κ) = 0 := a.2
    have hb : r • (b : Polynomial κ) = 0 := b.2
    rw [hsmul, hr] at ha hb
    rw [(mul_eq_zero.1 ha).resolve_left hX, (mul_eq_zero.1 hb).resolve_left hX]
  set P : Ideal (Polynomial κ) := Ideal.span {Polynomial.X - Polynomial.C c}
  have hsub : (r • ⊤ : Submodule R (Polynomial κ)) = P.restrictScalars R := by
    ext p
    simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and, P, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hsmul, hr, mul_comm]⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [hsmul, hr, mul_comm]⟩
  have hmax : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
  have hquot : Module.length R (QuotSMulTop r (Polynomial κ)) = 1 := by
    have e := (Submodule.quotEquivOfEq _ _ hsub).trans
      (Submodule.Quotient.restrictScalarsEquiv R P)
    rw [e.length_eq, Module.length_eq_of_surjective (R := Polynomial κ) (S := R) hτ,
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
        (Ideal.isMaximal_def.mp hmax))]
  unfold a3e_herbrand
  rw [hquot, hker]
  rfl

end herbrand


end HodgeLean.Adapters
