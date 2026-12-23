module

public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicCharacterFactor

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.PrimitiveCyclicNumeratorFixed

/-!
# The `|H|`-eigenspace of a rational primitive cyclic numerator

Let `ρ` be a rational representation of a finite group `G`, `H ≤ G`, `χ : H →* ℂˣ` of order
`m`, and `E = ∑_h coeff(h) ρ(h⁻¹)` the primitive cyclic numerator (`coeff` the Ramanujan
coefficient of `PrimitiveCyclicProjector`). For `g ∈ H` with `χ(g)` a primitive `m`-th root,
`E x = |H| x` holds exactly when every `u ∈ ker χ` fixes `x` and `Φ_m(ρ(g)) x = 0`.

* `⊆`: R1 at `(u, 1)` (`apply_eq_self_of_mem_ker`) and the cyclotomic annihilation
  `aeval_cyclotomic_apply_eq_zero`.
* `⊇`: on a `ker χ`-fixed vector, `ρ(h⁻¹) x = ρ(g)^{e(h)} x` where `χ(g)^{e(h)} = χ(h⁻¹)`, so
  `E x = Q(ρ(g)) x` for `Q = ∑_{h ∈ H} coeff(h) X^{e(h)} ∈ ℚ[X]`. By leaf A and the orthogonality
  of the characters `χ^t χ⁻¹` of `H`, `Q(χ(g)) = |H|` (`sum_coeff_mul_inv_eq_card`); so `Φ_m`, the
  minimal polynomial of `χ(g)` over `ℚ`, divides `Q - |H|` (`cyclotomic_dvd_sub_C_of_aeval_eq`,
  the divisibility helper), and `Q(ρ(g)) x = |H| x` on `ker Φ_m(ρ(g))`
  (`aeval_apply_eq_of_cyclotomic`).

Claimed: these statements for every finite group, rational representation, subgroup, character
and element with primitive character value.
-/

open Polynomial HodgeLean.Foundations.PrimitiveCyclicProjector
  HodgeLean.Foundations.PrimitiveCyclicAnnihilation
  HodgeLean.Foundations.PrimitiveCyclicCharacterFactor

/-- **Divisibility helper.** If a rational polynomial `Q` takes the rational value `q` at a
primitive `m`-th root of unity `ζ ∈ ℂ`, then `Φ_m ∣ Q - q`: `Φ_m` is the minimal polynomial of `ζ`
over `ℚ`. Source: Lang, Algebra, 3rd ed., Chapter VI, §3, Theorem 3.1 (irreducibility of the
cyclotomic polynomial over `ℚ`), citation not checked against the text; Mathlib
`Polynomial.cyclotomic_eq_minpoly_rat`, `minpoly.dvd`. -/
theorem cyclotomic_dvd_sub_C_of_aeval_eq {m : ℕ} (hm : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (Q : ℚ[X]) (q : ℚ) (hQ : aeval ζ Q = (q : ℂ)) :
    cyclotomic m ℚ ∣ Q - C q := by
  rw [cyclotomic_eq_minpoly_rat hζ hm]
  refine minpoly.dvd ℚ ζ ?_
  simp [hQ]

/-- On the kernel of `Φ_m(T)`, a rational polynomial in `T` acts by its value at any primitive
`m`-th root of unity, when that value is rational.
Source: `cyclotomic_dvd_sub_C_of_aeval_eq`. -/
theorem aeval_apply_eq_of_cyclotomic {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : Module.End ℚ V) {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (Q : ℚ[X]) (q : ℚ) (hQ : aeval ζ Q = (q : ℂ)) {x : V}
    (hx : aeval T (cyclotomic m ℚ) x = 0) : aeval T Q x = q • x := by
  obtain ⟨R, hR⟩ := cyclotomic_dvd_sub_C_of_aeval_eq hm hζ Q q hQ
  have h : aeval T (Q - C q) x = 0 := by
    rw [hR, mul_comm, map_mul, Module.End.mul_apply, hx, map_zero]
  rwa [map_sub, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at h

/-- `1 mod m` is one of the exponents prime to `m`.
Source: `Nat.coprime_one_right`; for `m = 1`, `gcd(1, 0) = 1`. -/
theorem one_mod_mem_coprimeExponents {m : ℕ} (hm : 0 < m) :
    1 % m ∈ coprimeExponents m := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  rcases Nat.lt_or_ge 1 m with h | h
  · rw [Nat.mod_eq_of_lt h]
    exact Nat.coprime_one_right m
  · obtain rfl : m = 1 := by omega
    exact Nat.coprime_one_left _

variable {G : Type} [Group G] [Fintype G]

/-- A character of a finite group has positive order.
Source: Lagrange (`pow_card_eq_one`) and Mathlib `orderOf_pos_iff`. -/
theorem orderOf_character_pos (H : Subgroup G) (χ : H →* ℂˣ) : 0 < orderOf χ := by
  classical
  apply orderOf_pos_iff.mpr
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card H, Fintype.card_pos, ?_⟩
  ext x
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one, map_one]

/-- **Orthogonality.** `∑_{h ∈ H} coeff(h) χ(h⁻¹) = |H|`: by leaf A the sum is
`∑_t ∑_h (χ^t χ⁻¹)(h)`, and among the exponents `t` prime to `m` only `t ≡ 1 (mod m)` makes
`χ^t χ⁻¹` trivial. Source: Serre, *Linear Representations of Finite Groups*, §2.3, Theorem 3
(orthogonality of characters), citation not checked against the text; Mathlib `sum_hom_units`,
`PrimitiveCyclicProjector.coeff_eq_sum_pow`. -/
theorem sum_coeff_mul_inv_eq_card (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) :
    ∑ h : H, (coeff H χ h : ℂ) * ((χ h⁻¹ : ℂˣ) : ℂ) = Nat.card H := by
  classical
  have hm := orderOf_character_pos H χ
  have hterm : ∀ (t : ℕ) (h : H), ((χ h : ℂˣ) : ℂ) ^ t * ((χ h⁻¹ : ℂˣ) : ℂ) =
      ((Units.coeHom ℂ).comp (χ ^ t * χ⁻¹)) h := by
    intro t h
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.mul_apply,
      MonoidHom.pow_apply, MonoidHom.inv_apply, map_inv, Units.val_mul, Units.val_pow_eq_pow_val]
  simp only [coeff_eq_sum_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hterm, sum_hom_units]
  rw [Finset.sum_eq_single_of_mem (1 % orderOf χ) (one_mod_mem_coprimeExponents hm),
    if_pos, Nat.card_eq_fintype_card]
  · rw [pow_mod_orderOf, pow_one, mul_inv_cancel, MonoidHom.comp_one]
  · intro t ht htne
    rw [if_neg]
    · simp
    intro hf
    apply htne
    have hψ : χ ^ t * χ⁻¹ = 1 :=
      (MonoidHom.cancel_left (g := Units.coeHom ℂ) Units.val_injective).mp
        (by rw [hf, MonoidHom.comp_one])
    have hmod := pow_eq_pow_iff_modEq.mp ((mul_inv_eq_one.mp hψ).trans (pow_one χ).symm)
    have htlt : t < orderOf χ := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    rw [Nat.ModEq, Nat.mod_eq_of_lt htlt] at hmod
    exact hmod

/-- **R2, `⊇`.** A vector fixed by `ker χ` and killed by `Φ_m(ρ(g))`, for `g ∈ H` with `χ(g)`
primitive of order `m`, is an `|H|`-eigenvector of the primitive cyclic numerator. Source: Serre,
*Linear Representations of Finite Groups*, §2.6 (the isotypic projectors), citation not checked
against the text; `aeval_apply_eq_of_cyclotomic` and `sum_coeff_mul_inv_eq_card`. -/
theorem numerator_apply_eq_of_fixed {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) (g : H)
    (hg : IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ)) {x : V}
    (hfix : ∀ u : H, χ u = 1 → ρ u x = x)
    (hcyc : aeval (ρ g) (cyclotomic (orderOf χ) ℚ) x = 0) :
    (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) x = (Nat.card H : ℚ) • x := by
  classical
  have hm := orderOf_character_pos H χ
  haveI : NeZero (orderOf χ) := ⟨hm.ne'⟩
  have hroot : ∀ h : H, ((χ h⁻¹ : ℂˣ) : ℂ) ^ orderOf χ = 1 := by
    intro h
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  choose e _ he using fun h : H => hg.eq_pow_of_pow_eq_one (hroot h)
  have hshift : ∀ h : H, ρ ((h : G)⁻¹) x = (ρ g ^ e h) x := by
    intro h
    have hu : χ ((g ^ e h)⁻¹ * h⁻¹) = 1 := by
      rw [map_mul, map_inv χ (g ^ e h), map_pow, inv_mul_eq_one]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact he h)
    have hdec : (h : G)⁻¹ = (g : G) ^ e h * (((g ^ e h)⁻¹ * h⁻¹ : H) : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, mul_inv_cancel_left]
    rw [hdec, map_mul, Module.End.mul_apply, hfix _ hu, map_pow]
  have hsum : (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) x =
      aeval (ρ g) (∑ h : H, (coeff H χ h : ℚ) • (X : ℚ[X]) ^ e h) x := by
    rw [LinearMap.sum_apply, ← Fintype.sum_subtype_add_sum_subtype (· ∈ H)]
    have hoff : ∑ h : {y : G // y ∉ H}, ((coeff H χ h : ℚ) • ρ (h : G)⁻¹) x = 0 :=
      Finset.sum_eq_zero fun h _ => by
        simp only [LinearMap.smul_apply, coeff, dif_neg h.2, Int.cast_zero, zero_smul,
          LinearMap.zero_apply]
    rw [hoff, add_zero, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_smul, aeval_X_pow, LinearMap.smul_apply, LinearMap.smul_apply]
    exact congrArg _ (hshift h)
  rw [hsum]
  refine aeval_apply_eq_of_cyclotomic (ρ g) hm hg _ _ ?_ hcyc
  rw [map_sum, Rat.cast_natCast, ← sum_coeff_mul_inv_eq_card H χ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, aeval_X_pow, he h, Rat.smul_def, Rat.cast_intCast]

/-- **R2, pointwise.** For `g ∈ H` with `χ(g)` primitive of order `m = orderOf χ`, the primitive
cyclic numerator acts on `x` by `|H|` exactly when `ker χ` fixes `x` and `Φ_m(ρ(g)) x = 0`. Source:
Serre, *Linear Representations of Finite Groups*, §2.6 (the isotypic projectors), citation not
checked against the text, section number not yet checked; `apply_eq_self_of_mem_ker` (R1),
`aeval_cyclotomic_apply_eq_zero` and `numerator_apply_eq_of_fixed`. -/
theorem numerator_apply_eq_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) (g : H)
    (hg : IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ)) (x : V) :
    (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) x = (Nat.card H : ℚ) • x ↔
      (∀ u : H, χ u = 1 → ρ u x = x) ∧ aeval (ρ g) (cyclotomic (orderOf χ) ℚ) x = 0 := by
  have hN : Nat.card H ≠ 0 := Nat.card_pos.ne'
  constructor
  · intro hx
    exact ⟨fun u hu => apply_eq_self_of_mem_ker ρ H χ (MonoidHom.mem_ker.mpr hu) hN hx,
      aeval_cyclotomic_apply_eq_zero ρ H χ g hg hN hx⟩
  · rintro ⟨hfix, hcyc⟩
    exact numerator_apply_eq_of_fixed ρ H χ g hg hfix hcyc

/-- **R2 `numerator_fixed_iff`.** For `g ∈ H` with `χ(g)` primitive of order `m = orderOf χ`,
`{x | E x = |H| x} = (⋂_{u ∈ ker χ} V^{ρ(u)}) ∩ ker Φ_m(ρ(g))`, in the submodule form that
`SupplierMarkedPrimitiveRange.hPrimitive` reads. Source: Serre, *Linear Representations of Finite
Groups*, §2.6 (the isotypic projectors), citation not checked against the text, section number not
yet checked; `numerator_apply_eq_iff`. -/
theorem numerator_fixed_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) (g : H)
    (hg : IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ)) :
    LinearMap.eqLocus (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) ((Nat.card H : ℚ) • LinearMap.id) =
      (⨅ u : H, ⨅ (_ : χ u = 1), LinearMap.eqLocus (ρ u) LinearMap.id) ⊓
        LinearMap.ker (aeval (ρ g) (cyclotomic (orderOf χ) ℚ)) := by
  ext x
  simp only [LinearMap.mem_eqLocus, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.smul_apply, LinearMap.id_apply]
  exact numerator_apply_eq_iff ρ H χ g hg x

/-- **R2 over a family.** For a predicate `P` on `H` that some element satisfies and whose
elements all have primitive character value, the `|H|`-eigenspace of the numerator is the
`ker χ`-fixed part cut by `ker Φ_m(ρ(g))` for every `g` with `P g`; this is the shape of
`SupplierMarkedPrimitiveRange.hPrimitive` (`P g := χ g` is the standard generator value).
Source: `numerator_apply_eq_iff`, at every `g` with `P g` for `⊆` and at one for `⊇`. -/
theorem numerator_fixed_iff_iInf {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) (P : H → Prop)
    (hP : ∃ g, P g) (hprim : ∀ g, P g → IsPrimitiveRoot ((χ g : ℂˣ) : ℂ) (orderOf χ)) :
    LinearMap.eqLocus (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) ((Nat.card H : ℚ) • LinearMap.id) =
      (⨅ u : H, ⨅ (_ : χ u = 1), LinearMap.eqLocus (ρ u) LinearMap.id) ⊓
        ⨅ g : H, ⨅ (_ : P g), LinearMap.ker (aeval (ρ g) (cyclotomic (orderOf χ) ℚ)) := by
  ext x
  simp only [LinearMap.mem_eqLocus, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.smul_apply, LinearMap.id_apply]
  obtain ⟨g₀, hg₀⟩ := hP
  constructor
  · intro hx
    exact ⟨((numerator_apply_eq_iff ρ H χ g₀ (hprim g₀ hg₀) x).mp hx).1,
      fun g hg => ((numerator_apply_eq_iff ρ H χ g (hprim g hg) x).mp hx).2⟩
  · rintro ⟨hfix, hcyc⟩
    exact (numerator_apply_eq_iff ρ H χ g₀ (hprim g₀ hg₀) x).mpr ⟨hfix, hcyc g₀ hg₀⟩

#print axioms cyclotomic_dvd_sub_C_of_aeval_eq
#print axioms aeval_apply_eq_of_cyclotomic
#print axioms sum_coeff_mul_inv_eq_card
#print axioms numerator_apply_eq_of_fixed
#print axioms numerator_apply_eq_iff
#print axioms numerator_fixed_iff
#print axioms numerator_fixed_iff_iInf

end HodgeLean.Foundations.PrimitiveCyclicNumeratorFixed
