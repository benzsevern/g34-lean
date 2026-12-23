module

public import HodgeLean.Foundations.Library.Representation.PrimitiveCyclicAnnihilation

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.PrimitiveCyclicCharacterFactor

/-!
# The subgroup acts through its character on the image of a primitive cyclic numerator

Let `ρ` be a rational representation of a finite group `G`, `H ≤ G`, `χ : H →* ℂˣ`, and
`E = ∑_h coeff(h) ρ(h⁻¹)` the primitive cyclic numerator (`coeff` the Ramanujan coefficient of
`PrimitiveCyclicProjector`). The coefficient depends on `h ∈ H` only through `χ(h)`
(`coeff_eq_of_character_eq`), so for `u, v ∈ H` with `χ(u) = χ(v)` left multiplication by `ρ(u)` and
by `ρ(v)` shift the coefficients of `E` in the same way: `ρ(u) E = ρ(v) E`. Hence `ρ(u) x = ρ(v) x`
for every `x` on which `E` acts by a nonzero integer (`apply_eq_of_character_eq`), and every
`u ∈ ker χ` fixes such `x` (`apply_eq_self_of_mem_ker`).

Claimed: these statements for every finite group, rational representation, subgroup and
character.
-/

open HodgeLean.Foundations.PrimitiveCyclicProjector HodgeLean.Foundations.PrimitiveCyclicAnnihilation

/-- The primitive cyclic coefficient of `h ∈ H` depends only on `χ(h)`.
Source: the definition of `PrimitiveCyclicProjector.coeff` (a divisor sum in the values
`χ(h)^{m/d}`). -/
theorem coeff_eq_of_character_eq {G : Type*} [Group G] (H : Subgroup G) (χ : H →* ℂˣ)
    {a b : H} (hab : χ a = χ b) : coeff H χ a = coeff H χ b := by
  unfold coeff
  rw [dif_pos a.2, dif_pos b.2]
  simp only [Subtype.coe_eta, hab]

/-- Right translation by elements with equal character values gives equal coefficients.
Source: `coeff_eq_of_character_eq`; off `H` both coefficients are `0`. -/
theorem coeff_mul_eq_of_character_eq {G : Type*} [Group G] (H : Subgroup G) (χ : H →* ℂˣ)
    {u v : H} (huv : χ u = χ v) (h : G) :
    coeff H χ (h * (u : G)) = coeff H χ (h * (v : G)) := by
  by_cases hh : h ∈ H
  · have hc := coeff_eq_of_character_eq H χ (a := ⟨h, hh⟩ * u) (b := ⟨h, hh⟩ * v)
      (by rw [map_mul, map_mul, huv])
    exact hc
  · have hu : h * (u : G) ∉ H := fun hm => hh (by
      have h' := H.mul_mem hm (H.inv_mem u.2)
      rwa [mul_inv_cancel_right] at h')
    have hv : h * (v : G) ∉ H := fun hm => hh (by
      have h' := H.mul_mem hm (H.inv_mem v.2)
      rwa [mul_inv_cancel_right] at h')
    simp only [coeff, dif_neg hu, dif_neg hv]

variable {G : Type} [Group G] [Fintype G]

/-- **R1.** Two elements of `H` with the same character value act in the same way on the left of the
primitive cyclic numerator. Source: Serre, *Linear Representations of Finite Groups*, §2.6 (the
isotypic projector of a character; on its image `H` acts through the character), citation not
checked against the text; `pow_mul_sum_coeff` (reindexing `h ↦ h u`) and
`coeff_mul_eq_of_character_eq`. -/
theorem numerator_mul_eq_of_character_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) {u v : H} (huv : χ u = χ v) :
    ρ u * ∑ h, (coeff H χ h : ℚ) • ρ h⁻¹ = ρ v * ∑ h, (coeff H χ h : ℚ) • ρ h⁻¹ := by
  have hu := pow_mul_sum_coeff ρ H χ (u : G) 1
  have hv := pow_mul_sum_coeff ρ H χ (v : G) 1
  rw [pow_one, pow_one] at hu hv
  rw [hu, hv]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [coeff_mul_eq_of_character_eq H χ huv h]

/-- On a vector where the numerator acts by a nonzero integer, two elements of `H` with the same
character value act in the same way.
Source: `numerator_mul_eq_of_character_eq`. -/
theorem apply_eq_of_character_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) {u v : H} (huv : χ u = χ v)
    {N : ℕ} (hN : N ≠ 0) {x : V} (hx : (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) x = (N : ℚ) • x) :
    ρ u x = ρ v x := by
  have h := LinearMap.congr_fun (numerator_mul_eq_of_character_eq ρ H χ huv) x
  rw [Module.End.mul_apply, Module.End.mul_apply, hx, map_smul, map_smul] at h
  exact smul_right_injective V (Nat.cast_ne_zero.mpr hN) h

/-- On a vector where the numerator acts by a nonzero integer, every element of `ker χ` acts
trivially.
Source: `apply_eq_of_character_eq` at `(u, 1)`. -/
theorem apply_eq_self_of_mem_ker {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (H : Subgroup G) (χ : H →* ℂˣ) {u : H} (hu : u ∈ χ.ker)
    {N : ℕ} (hN : N ≠ 0) {x : V} (hx : (∑ h, (coeff H χ h : ℚ) • ρ h⁻¹) x = (N : ℚ) • x) :
    ρ u x = x := by
  have h := apply_eq_of_character_eq ρ H χ (u := u) (v := 1)
    (by rw [MonoidHom.mem_ker.mp hu, map_one]) hN hx
  rw [OneMemClass.coe_one, map_one, Module.End.one_apply] at h
  exact h

#print axioms coeff_eq_of_character_eq
#print axioms numerator_mul_eq_of_character_eq
#print axioms apply_eq_of_character_eq
#print axioms apply_eq_self_of_mem_ker

end HodgeLean.Foundations.PrimitiveCyclicCharacterFactor
