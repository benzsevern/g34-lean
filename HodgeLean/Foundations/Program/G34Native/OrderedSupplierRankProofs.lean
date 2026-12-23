module
-- shake: keep-all

public import HodgeLean.Foundations.Program.CyclotomicWeilLinear

@[expose] public section

namespace HodgeLean.Foundations

theorem cyclotomic_pi_finrank_eq_of_count_aux
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (order rank : ℕ) [NeZero order]
    (hcount : Module.finrank ℚ V = order.totient * rank) :
    Module.finrank ℚ V = Module.finrank ℚ (Fin rank → cyc_Field order) := by
  rw [hcount, Module.finrank_pi_fintype]
  simp only [cyc_finrank_field, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul]
  exact Nat.mul_comm order.totient rank

theorem supplier_rank_eq_genus_of_orbit_defects_aux
    (rank index genus : ℕ) (exps : List ℕ) (slots orbits : ℤ)
    (hLocal : (rank : ℤ) + 2 * index = slots - orbits + exps.length)
    (hRH : slots - orbits = 2 * index + 2 * genus - 2) :
    (rank : ℤ) = 2 * genus - 2 + exps.length := by
  rw [hRH] at hLocal
  omega

#print axioms cyclotomic_pi_finrank_eq_of_count_aux
#print axioms supplier_rank_eq_genus_of_orbit_defects_aux

end HodgeLean.Foundations
