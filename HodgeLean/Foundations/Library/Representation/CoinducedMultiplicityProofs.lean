module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.SupplierCoinductionTrace
public import HodgeLean.Foundations.Library.Representation.RestrictionMultiplicity

@[expose] public section

noncomputable section
open CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
theorem finrank_intertwining_res_line_eq_coind_aux {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (σ : Representation ℂ G M) :
    Module.finrank ℂ (Representation.IntertwiningMap
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))
      (σ.comp H.subtype)) =
    Module.finrank ℂ (Representation.IntertwiningMap
      (Representation.coind H.subtype
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))) σ) := by
  classical
  set L : Representation ℂ H ℂ :=
    (Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ) with hL
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hI : ∀ g, (Representation.coind H.subtype L).character g =
      papersIndCF H L.character g :=
    fun g => supplier_coinduction_character H (FDRep.of L) g
  have hl : (Module.finrank ℂ (Representation.IntertwiningMap L (σ.comp H.subtype)) : ℂ) =
      papersInner L.character (papersRes H σ.character) := by
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    simp only [papersInner, papersRes, Nat.card_eq_fintype_card]
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv H)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Equiv.inv_apply, inv_inv, mul_comm]
    rfl
  have hr : (Module.finrank ℂ (Representation.IntertwiningMap
      (Representation.coind H.subtype L) σ) : ℂ) =
      papersInner (papersIndCF H L.character) σ.character := by
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    simp only [papersInner, Nat.card_eq_fintype_card]
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Equiv.inv_apply, inv_inv, mul_comm, hI g]
  have hfrob := papers_g34_frobenius H L.character σ.character
    (fun g x => Representation.char_conj σ g x)
  exact_mod_cast hl.trans (hfrob.symm.trans hr.symm)

end HodgeLean.Foundations.Program.G34Native
