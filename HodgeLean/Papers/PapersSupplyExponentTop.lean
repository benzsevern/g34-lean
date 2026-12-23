module

public import HodgeLean.Papers.PapersSupplyDefs

@[expose] public section

namespace HodgeLean.Papers

/-- On a commutative group with `H = ⊤`, the exponents at `g` are the single value `χ g`
(dropped if `0`). -/

theorem papersExps_top {G : Type*} [CommGroup G] [Finite G] {m : ℕ}
    (χ : (⊤ : Subgroup G) →* Multiplicative (ZMod m)) (g : G) :
    papersExps ⊤ χ g = ({Multiplicative.toAdd (χ ⟨g, Subgroup.mem_top g⟩)} : Multiset (ZMod m)).filter (· ≠ 0) := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  let q₀ : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ (⊤ : Subgroup G))) := Quotient.mk'' (1 : G)
  have hsub : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ (⊤ : Subgroup G))), q = q₀ := by
    intro q
    induction q using Quotient.inductionOn' with | h c => exact congrArg _ (Subsingleton.elim _ _)
  have hval : ∀ q, papersLocalMonodromy ⊤ g q = ⟨g, Subgroup.mem_top g⟩ := by
    intro q
    have h1 : Function.minimalPeriod (g • ·) q.out = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
    apply Subtype.ext
    simp only [papersLocalMonodromy, h1, pow_one]
    rw [mul_comm, mul_inv_cancel_left]
  unfold papersExps
  simp only [hval, Multiset.map_const', Finset.card_val, Finset.card_univ]
  rw [Fintype.card_eq_nat_card, Nat.card_eq_one_iff_exists.mpr ⟨q₀, hsub⟩, Multiset.replicate_one]

end HodgeLean.Papers
