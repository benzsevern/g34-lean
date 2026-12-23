module

public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicProjector

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.PrimitiveCyclicAnnihilation

/-!
# The cyclotomic polynomial annihilates the image of a primitive cyclic numerator

Let `ρ` be a rational representation of a finite group `G`, `H ≤ G`, `χ : H →* ℂˣ` of order
`m`, and `E = ∑_h coeff(h) ρ(h⁻¹)` the primitive cyclic numerator (`coeff` the Ramanujan
coefficient of `PrimitiveCyclicProjector`). For `g ∈ H` with `χ(g)` a primitive `m`-th root,
`Φ_m(ρ(g)) · E = 0`: left multiplication by `ρ(g)^k` shifts the coefficients to
`coeff(h g^k) = ∑_t χ(h)^t χ(g)^{kt}` (`coeff_eq_sum_pow`), so the coefficient of `ρ(h⁻¹)` in
`p(ρ(g)) E` is `∑_t χ(h)^t p(χ(g)^t)`, which vanishes for `p = Φ_m` because every `χ(g)^t`,
`(t, m) = 1`, is a primitive `m`-th root. Hence `Φ_m(ρ(g))` kills every `x` with `E x = N x`,
`N ≠ 0`. Claimed: these two statements for every finite group, rational representation,
subgroup, character and element with primitive value.
-/

open Polynomial HodgeLean.Foundations.PrimitiveCyclicProjector

variable {G : Type} [Group G] [Fintype G]

/-- Left multiplication by `ρ(g)^k` shifts the coefficients of the numerator by `g^k`.
Source: reindexing `h ↦ h g^k` (Mathlib `Fintype.sum_equiv`, `Equiv.mulRight`). -/
theorem pow_mul_sum_coeff {V : Type*} [AddCommGroup V] [Module ℚ V] (ρ : Representation ℚ G V)
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) (k : ℕ) :
    ρ g ^ k * ∑ h, (coeff H χ h : ℚ) • ρ h⁻¹ = ∑ h, (coeff H χ (h * g ^ k) : ℚ) • ρ h⁻¹ := by
  rw [← map_pow, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight (g ^ k)) _ _ fun h => ?_
  show _ = ρ (g ^ k) * ((coeff H χ (h * g ^ k) : ℚ) • ρ (h * g ^ k)⁻¹)
  rw [mul_smul_comm, ← map_mul, show g ^ k * (h * g ^ k)⁻¹ = h⁻¹ by group]

/-- **Cyclotomic annihilation.** For `g ∈ H` with `χ(g)` a primitive root of order `m = orderOf χ`,
`Φ_m(ρ(g))` annihilates the primitive cyclic numerator. Source: G34 v1.5, §4.1 (`F_χ = ℚ(ζ_m)` acts
on the image of the primitive projector `P_χ`), checked against source; Serre, *Linear
Representations of Finite Groups*, §12.1, citation not checked against the text;
`PrimitiveCyclicProjector.coeff_eq_sum_pow`, Mathlib `Polynomial.cyclotomic_eq_minpoly_rat`. -/
theorem aeval_cyclotomic_mul_sum_coeff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) (g : H)
    (hg : IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ)) :
    aeval (ρ g) (cyclotomic (orderOf χ) ℚ) * ∑ h, (coeff H χ h : ℚ) • ρ h⁻¹ = 0 := by
  classical
  have hm : 0 < orderOf χ := by
    apply orderOf_pos_iff.mpr
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card H, Fintype.card_pos, ?_⟩
    ext x
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one, map_one]
  set Φ := cyclotomic (orderOf χ) ℚ with hΦ
  have hroot : ∀ t ∈ coprimeExponents (orderOf χ), aeval (((χ g : ℂˣ) : ℂ) ^ t) Φ = 0 := by
    intro t ht
    have ht' : t.Coprime (orderOf χ) := Nat.coprime_comm.mp (Finset.mem_filter.mp ht).2
    rw [hΦ, cyclotomic_eq_minpoly_rat (hg.pow_of_coprime t ht') hm]
    exact minpoly.aeval ℚ _
  have hcoef : ∀ h : G, ∑ i ∈ Finset.range (Φ.natDegree + 1),
      Φ.coeff i * (coeff H χ (h * (g : G) ^ i) : ℚ) = 0 := by
    intro h
    by_cases hh : h ∈ H
    · apply Rat.cast_injective (α := ℂ)
      push_cast
      have hc : ∀ i : ℕ, (coeff H χ (h * (g : G) ^ i) : ℂ) =
          ∑ t ∈ coprimeExponents (orderOf χ),
            ((χ ⟨h, hh⟩ : ℂˣ) : ℂ) ^ t * ((((χ g : ℂˣ) : ℂ) ^ t) ^ i) := by
        intro i
        have hci := coeff_eq_sum_pow H χ (⟨h, hh⟩ * g ^ i)
        rw [show (((⟨h, hh⟩ * g ^ i : H)) : G) = h * (g : G) ^ i from rfl] at hci
        rw [hci]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul,
          ← pow_mul, mul_comm i t]
      simp only [hc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [← mul_zero (((χ ⟨h, hh⟩ : ℂˣ) : ℂ) ^ t), ← hroot t ht, aeval_eq_sum_range,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast]
      ring
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hn : h * (g : G) ^ i ∉ H := by
        intro hm'
        have h' := H.mul_mem hm' (H.inv_mem (H.pow_mem g.2 i))
        rw [mul_inv_cancel_right] at h'
        exact hh h'
      simp only [coeff, dif_neg hn, Int.cast_zero, mul_zero]
  rw [aeval_eq_sum_range, Finset.sum_mul]
  simp only [smul_mul_assoc, pow_mul_sum_coeff, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [← Finset.sum_smul, hcoef h, zero_smul]

/-- `Φ_m(ρ(g))` kills every vector on which the numerator acts by a nonzero integer `N`.
Source: `aeval_cyclotomic_mul_sum_coeff`. -/
theorem aeval_cyclotomic_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) (g : H)
    (hg : IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ)) {N : ℕ} (hN : N ≠ 0) {x : V}
    (hx : (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) x = (N : ℚ) • x) :
    aeval (ρ g) (cyclotomic (orderOf χ) ℚ) x = 0 := by
  have h := LinearMap.congr_fun (aeval_cyclotomic_mul_sum_coeff ρ H χ g hg) x
  rw [Module.End.mul_apply, hx, map_smul, LinearMap.zero_apply] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hN)

#print axioms pow_mul_sum_coeff
#print axioms aeval_cyclotomic_mul_sum_coeff
#print axioms aeval_cyclotomic_apply_eq_zero

end HodgeLean.Foundations.PrimitiveCyclicAnnihilation
