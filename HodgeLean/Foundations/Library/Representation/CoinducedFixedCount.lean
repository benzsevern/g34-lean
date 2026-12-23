module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.CoinducedFixedCountProofs

/-!
# Fixed spaces of an element on a representation induced from a line

For a finite group `G`, a subgroup `H`, a linear character `χ : H →* ℂˣ` (as the line
representation `h ↦ (χ h) •`) and `Ind χ := Representation.coind H.subtype χ` (functions
`f : G → ℂ` with `f (h y) = χ h · f y`, with `G` acting by right translation), an element `g ∈ G`
fixes a space whose dimension is the number of `⟨g⟩`-orbits `q` on `G ⧸ H` whose return
`x⁻¹ g^ℓ x ∈ H` (`x` a representative of `q`, `ℓ` the orbit length) lies in `ker χ`.

Claimed, for every `G`, `H`, `χ` and `g`, with Mathlib types only: that count (statement 1);
`dim Ind χ = [G : H]` (statement 2, statement 1 at `g = 1`); no invariants when `χ ≠ 1` (statement
3); and the rank of `Ind χ (g) − 1` as `[G : H]` minus the count (statement 4), the form
`GaloisCurveCover.top_multiplicity_general` consumes. Not claimed: anything about a cover. Consumer:
Unit 7, `hLocal` at `Papers/G34/OrderedSupplierRankChecks.lean:111–112`, through
`Papers/G34/MarkedLocalCount.lean`. Generalizes `supplier_induction_trivial_fixedCosets` (`χ = 1`,
character form).
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- **Fixed space of an element on an induced line.** `dim ker (Ind_H^G χ (g) − 1)` is the number of
`⟨g⟩`-orbits `q` on `G ⧸ H` with `χ (x⁻¹ g^ℓ x) = 1`, where `x = q.out.out` and `ℓ` is the length of
the orbit (the element of Mathlib's transfer formula). Source: Serre, Linear Representations of
Finite Groups, §7.3, Proposition 22 (restriction of an induced representation to `⟨g⟩` splits over
the double cosets `⟨g⟩ x H`), with the Frobenius reciprocity of §7.2, Theorem 13 applied to each
summand, citation not checked against the text (the book is not in the local sources); G34 v1.5, §4,
paragraph after Definition 4.1 (points of `C/H′` over `p_j` are the double cosets `H′\G/⟨g_j⟩`, with
local monodromy `x g_j^ℓ x⁻¹`), checked against source. -/
theorem finrank_ker_coind_line_sub_one {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    Module.finrank ℂ (LinearMap.ker (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) g -
        LinearMap.id)) =
    Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
      χ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out⟩ = 1} :=
  finrank_ker_coind_line_sub_one_aux H χ g

-- Non-vacuity: at `H = ⊥` (so `χ = 1`), `Ind χ` is the regular representation and statement 1
-- reads `dim (ℂ[G])^g = #(⟨g⟩-orbits on G)`, a nonzero count.
set_option maxHeartbeats 400000 in
example {G : Type} [Group G] [Fintype G] (g : G) (χ : (⊥ : Subgroup G) →* ℂˣ) :
    Module.finrank ℂ (LinearMap.ker (Representation.coind (⊥ : Subgroup G).subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) g -
        LinearMap.id)) =
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ (⊥ : Subgroup G)))) := by
  rw [finrank_ker_coind_line_sub_one]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ?_)
  have he : (⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
      QuotientGroup.out_conj_pow_minimalPeriod_mem (⊥ : Subgroup G) g q.out⟩ :
        (⊥ : Subgroup G)) = 1 := Subsingleton.elim _ _
  rw [he, map_one]

set_option maxHeartbeats 400000 in
/-- **Dimension of an induced line.** `dim Ind_H^G χ = [G : H]`. Source: Serre, Linear
Representations of Finite Groups, §7.1 (`dim Ind = [G : H] · dim W`), citation not checked against
the text; statement 1 at `g = 1`. -/
theorem finrank_coindV_line {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℂ (Representation.coindV H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))) =
    Nat.card (G ⧸ H) :=
  finrank_coindV_line_aux H χ

example {G : Type} [Group G] [Fintype G] (χ : (⊤ : Subgroup G) →* ℂˣ) :
    Module.finrank ℂ (Representation.coindV (⊤ : Subgroup G).subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))) = 1 := by
  rw [finrank_coindV_line]
  exact Subgroup.index_top

set_option maxHeartbeats 400000 in
/-- **No invariants on a nontrivial induced line.** For `χ ≠ 1`, `(Ind_H^G χ)^G = 0`. Source: Serre,
Linear Representations of Finite Groups, §7.2, Theorem 13 (Frobenius reciprocity:
`⟨1, Ind χ⟩_G = ⟨1, χ⟩_H = 0`), citation not checked against the text; the proof is direct (an
invariant `f` is constant, and `f (h) = χ h · f 1`). -/
theorem coind_line_invariants_eq_bot {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (hχ : χ ≠ 1) :
    (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp χ))).invariants = ⊥ :=
  coind_line_invariants_eq_bot_aux H χ hχ

-- Falsification check: the hypothesis `χ ≠ 1` is needed. At `H = ⊤` and `χ = 1` the constant
-- function `1` is a nonzero invariant (this is the `+ 2` for the
-- trivial character in `hLocal`).
example {G : Type} [Group G] [Fintype G] :
    (Representation.coind (⊤ : Subgroup G).subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (1 : (⊤ : Subgroup G) →* ℂˣ)))).invariants ≠ ⊥ := by
  intro hbot
  let f : Representation.coindV (⊤ : Subgroup G).subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (1 : (⊤ : Subgroup G) →* ℂˣ))) :=
    ⟨fun _ => 1, fun h y => by
      change (1 : ℂ) = (((1 : (⊤ : Subgroup G) →* ℂˣ) h : ℂˣ) : ℂ) * 1
      rw [MonoidHom.one_apply, Units.val_one, mul_one]⟩
  have hmem : f ∈ (Representation.coind (⊤ : Subgroup G).subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (1 : (⊤ : Subgroup G) →* ℂˣ)))).invariants := fun _ => rfl
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 : (1 : ℂ) = 0 := congrFun (congrArg Subtype.val hmem) 1
  exact one_ne_zero h1

set_option maxHeartbeats 400000 in
/-- **Rank of `Ind χ (g) − 1`.** In `ℤ`: `rk (Ind_H^G χ (g) − 1) = [G : H] − #{q | χ (x⁻¹ g^ℓ x) = 1}`,
the term `GaloisCurveCover.top_multiplicity_general` sums over the branch points.
Source: statements 1 and 2 and rank–nullity; G34 v1.5, §4, paragraph after Definition 4.1,
checked against source. -/
theorem finrank_range_coind_line_sub_one {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    (Module.finrank ℂ (LinearMap.range (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) g -
        LinearMap.id)) : ℤ) =
    (Nat.card (G ⧸ H) : ℤ) -
      Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
        χ ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out⟩ = 1} :=
  finrank_range_coind_line_sub_one_aux H χ g

-- At `g = 1` the rank is `0`: every orbit is a point and every return is `1`.
example {G : Type} [Group G] [Fintype G] (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℂ (LinearMap.range (Representation.coind H.subtype
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ)) 1 -
        LinearMap.id)) = 0 := by
  rw [map_one, Module.End.one_eq_id, sub_self, LinearMap.range_zero, finrank_bot]

#print axioms finrank_ker_coind_line_sub_one
#print axioms finrank_coindV_line
#print axioms coind_line_invariants_eq_bot
#print axioms finrank_range_coind_line_sub_one

end HodgeLean.Foundations.Program.G34Native
