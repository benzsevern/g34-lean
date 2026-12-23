module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.OrderedSupplierRankProofs

/-!
Implication from a rational rank count to rational coordinates, and from the
local defect and Euler characteristic counts to the numerical supplier rank.
-/

@[expose] public section
noncomputable section

namespace HodgeLean.Foundations

/-- Turn a primitive rational dimension count into the equality needed to
construct rational coordinates.
Source: G34 v1.5, Proposition 4.6, Spaces, classes and degrees; `cyc_finrank_field`. -/
theorem cyclotomic_pi_finrank_eq_of_count
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (order rank : ℕ) [NeZero order]
    (hcount : Module.finrank ℚ V = order.totient * rank) :
    Module.finrank ℚ V = Module.finrank ℚ (Fin rank → cyc_Field order) :=
  cyclotomic_pi_finrank_eq_of_count_aux order rank hcount

/-- Build the rational coordinates from rational bases at the same dimension.
Source: Mathlib, `LinearEquiv.ofFinrankEq`. -/
noncomputable def cyclotomicCoordinatesOfCount
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (order rank : ℕ) [NeZero order]
    (hcount : Module.finrank ℚ V = order.totient * rank) :
    V ≃ₗ[ℚ] (Fin rank → cyc_Field order) :=
  LinearEquiv.ofFinrankEq _ _ (cyclotomic_pi_finrank_eq_of_count order rank hcount)

-- Two independent dimension calculations at order four and rank three.
example :
    Module.finrank ℚ (Fin 6 → ℚ) = 6 ∧
    Module.finrank ℚ (Fin 3 → cyc_Field 4) = 6 ∧ (4 : ℕ).totient * 2 ≠ 6 := by
  refine ⟨Module.finrank_fin_fun ℚ, ?_, by decide⟩
  rw [Module.finrank_pi_fintype, cyc_finrank_field, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] <;> decide

example (h : Module.finrank ℚ (Fin 6 → ℚ) = (4 : ℕ).totient * 3) :
    (Fin 6 → ℚ) ≃ₗ[ℚ] (Fin 3 → cyc_Field 4) :=
  cyclotomicCoordinatesOfCount 4 3 h

/-- Combine the topological multiplicity, the local rank defects, and the
Riemann–Hurwitz count for the subgroup coset action.
Source: G34 v1.5, Proposition 3.1 and §4.1; the coset Riemann–Hurwitz formula. -/
theorem supplier_rank_eq_genus_of_orbit_defects
    (rank index genus : ℕ) (exps : List ℕ) (slots orbits : ℤ)
    (hLocal : (rank : ℤ) + 2 * index = slots - orbits + exps.length)
    (hRH : slots - orbits = 2 * index + 2 * genus - 2) :
    (rank : ℤ) = 2 * genus - 2 + exps.length :=
  supplier_rank_eq_genus_of_orbit_defects_aux rank index genus exps slots orbits hLocal hRH

-- At index one each of the four branch terms fixes its coset. Exponent two
-- in order four gives an involution return. Exponent zero gives a trivial return.
example :
    let exps := ([2, 2, 2, 2] : List ℕ).filter (fun e => e % 4 ≠ 0)
    let expsWithTwoTrivial := ([2, 0, 2, 0] : List ℕ).filter (fun e => e % 4 ≠ 0)
    ((4 : ℤ) - 4 + exps.length - 2 * 1 = 2) ∧
    ((2 : ℤ) * 0 - 2 + exps.length = 2) ∧
    ((4 : ℤ) - 4 = 2 * 1 + 2 * 0 - 2) ∧
    ((4 : ℤ) - 4 + expsWithTwoTrivial.length - 2 * 1 = 0) ∧
    ((2 : ℤ) * 0 - 2 + expsWithTwoTrivial.length = 0) := by
  decide

-- Six generator and inverse-generator branch terms each swap the two cosets.
example :
    let exps := ([1, 3, 1, 3, 1, 3] : List ℕ)
    ((12 : ℤ) - 6 + exps.length - 2 * 2 = 8) ∧
    ((2 : ℤ) * 2 - 2 + exps.length = 8) ∧
    ((12 : ℤ) - 6 = 2 * 2 + 2 * 2 - 2) := by
  decide

end HodgeLean.Foundations
