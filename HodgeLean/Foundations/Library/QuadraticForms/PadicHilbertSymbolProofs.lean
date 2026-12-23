module

public import HodgeLean.Foundations.MeyerRationalS3
import HodgeLean.Foundations.MeyerRationalS2

/-! # Nondegeneracy of the p-adic Hilbert symbol: the valuation and residue argument -/

public section

namespace HodgeLean.Foundations.Library.QuadraticForms.PadicHilbertSymbolProofs

open HodgeLean.Foundations.MeyerRational

/-- An even power of `p` times a square unit is a square. -/
private theorem isSquare_zpow_mul_of_even (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) (m : ℤ)
    (hm : Even m) (hu : IsSquare u) : IsSquare ((p : ℚ_[p]) ^ m * (u : ℚ_[p])) := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨z, rfl⟩ := hu
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℚ_[p]) ^ k * (z : ℚ_[p]), ?_⟩
  rw [zpow_add₀ hp, PadicInt.coe_mul]
  ring

/-- At an odd prime, the uniformizer or a unit of nonsquare residue detects the class. -/
private theorem exists_neg_one_of_odd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (u : ℤ_[p]) (hu : IsUnit u) (m : ℤ)
    (h : ¬ (Even m ∧ IsSquare (PadicInt.toZMod u))) :
    ∃ b : ℚ_[p], b ≠ 0 ∧ binaryNormSymbol ℚ_[p] ((p : ℚ_[p]) ^ m * (u : ℚ_[p])) b = -1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hleg (x : ZMod p) (hx : ¬ IsSquare x) : legendreSym p x.val = -1 := by
    rw [legendreSym.eq_neg_one_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx
  by_cases hm : Even m
  · refine ⟨(p : ℚ_[p]) ^ (1 : ℤ) * ((1 : ℤ_[p]) : ℚ_[p]),
      mul_ne_zero (zpow_ne_zero _ hp0) (by rw [PadicInt.coe_one]; exact one_ne_zero), ?_⟩
    rw [binaryNormSymbol_padic_odd p hp u 1 hu isUnit_one, ite_eq_left (Int.even_iff.mp hm),
      ite_eq_right (by decide)]
    exact hleg _ fun hs => h ⟨hm, hs⟩
  · obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    have hrv : PadicInt.toZMod ((r.val : ℕ) : ℤ_[p]) = r := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hc : IsUnit ((r.val : ℕ) : ℤ_[p]) := by
      refine padic_unit_of_residue_ne_zero p _ fun h0 => hr ?_
      rw [← hrv, h0]
      exact IsSquare.zero
    refine ⟨(p : ℚ_[p]) ^ (0 : ℤ) * (((r.val : ℕ) : ℤ_[p]) : ℚ_[p]),
      mul_ne_zero (zpow_ne_zero _ hp0) (PadicInt.coe_ne_zero.mpr hc.ne_zero), ?_⟩
    rw [binaryNormSymbol_padic_odd p hp u _ hu hc, ite_eq_right fun h0 => hm (Int.even_iff.mpr h0),
      ite_eq_left (by decide), hrv]
    exact hleg r hr

/-- At two, one of `5`, `2` and `-1` detects the class. -/
private theorem exists_neg_one_of_two (u : ℤ_[2]) (hu : IsUnit u) (m : ℤ)
    (h : ¬ (Even m ∧ PadicInt.toZModPow 3 u = 1)) :
    ∃ b : ℚ_[2], b ≠ 0 ∧ binaryNormSymbol ℚ_[2] ((2 : ℚ_[2]) ^ m * (u : ℚ_[2])) b = -1 := by
  have hres : ∀ x : (ZMod (2 ^ 3))ˣ, (x : ZMod (2 ^ 3)) = 1 ∨ (x : ZMod (2 ^ 3)) = 3 ∨
      (x : ZMod (2 ^ 3)) = 5 ∨ (x : ZMod (2 ^ 3)) = 7 := by decide
  obtain ⟨x, hx⟩ := hu.map (PadicInt.toZModPow (p := 2) 3)
  have hcases := hres x
  rw [hx] at hcases
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  by_cases hm : Even m
  · have hm0 := Int.even_iff.mp hm
    rcases hcases with h1 | h3 | h5 | h7
    · exact absurd ⟨hm, h1⟩ h
    · refine ⟨(2 : ℚ_[2]) ^ (0 : ℤ) * ((-1 : ℤ_[2]) : ℚ_[2]), mul_ne_zero (zpow_ne_zero _ h2)
        (PadicInt.coe_ne_zero.mpr isUnit_one.neg.ne_zero), ?_⟩
      rw [binaryNormSymbol_two u (-1) hu isUnit_one.neg, h3, hm0, map_neg, map_one]
      decide
    · refine ⟨(2 : ℚ_[2]) ^ (1 : ℤ) * ((1 : ℤ_[2]) : ℚ_[2]), mul_ne_zero (zpow_ne_zero _ h2)
        (PadicInt.coe_ne_zero.mpr isUnit_one.ne_zero), ?_⟩
      rw [binaryNormSymbol_two u 1 hu isUnit_one, h5, hm0, map_one]
      decide
    · refine ⟨(2 : ℚ_[2]) ^ (0 : ℤ) * ((-1 : ℤ_[2]) : ℚ_[2]), mul_ne_zero (zpow_ne_zero _ h2)
        (PadicInt.coe_ne_zero.mpr isUnit_one.neg.ne_zero), ?_⟩
      rw [binaryNormSymbol_two u (-1) hu isUnit_one.neg, h7, hm0, map_neg, map_one]
      decide
  · have hm1 := Int.not_even_iff.mp hm
    have h5u : IsUnit ((5 : ℕ) : ℤ_[2]) := PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
    refine ⟨(2 : ℚ_[2]) ^ (0 : ℤ) * (((5 : ℕ) : ℤ_[2]) : ℚ_[2]), mul_ne_zero (zpow_ne_zero _ h2)
      (PadicInt.coe_ne_zero.mpr h5u.ne_zero), ?_⟩
    rw [binaryNormSymbol_two u _ hu h5u, hm1, map_natCast]
    rcases hcases with h | h | h | h <;> rw [h] <;> decide

theorem binaryNormSymbol_padic_exists_neg_one_of_not_isSquare_aux
    (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (ha : ¬ IsSquare a) :
    ∃ b : ℚ_[p], b ≠ 0 ∧ binaryNormSymbol ℚ_[p] a b = -1 := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  obtain ⟨u, hu, hau⟩ := padic_unit_decomposition p a ha0
  have hns : ¬ (Even a.valuation ∧ IsSquare u) := fun h =>
    ha (hau ▸ isSquare_zpow_mul_of_even p u a.valuation h.1 h.2)
  rw [hau]
  by_cases hp : p = 2
  · subst hp
    have h := exists_neg_one_of_two u hu a.valuation fun h =>
      hns ⟨h.1, (unit_square_two u hu).mpr h.2⟩
    simpa only [Nat.cast_ofNat] using h
  · exact exists_neg_one_of_odd p hp u hu a.valuation fun h =>
      hns ⟨h.1, (unit_square_odd p hp u hu).mpr h.2⟩

end HodgeLean.Foundations.Library.QuadraticForms.PadicHilbertSymbolProofs
