module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Representation.CoinducedMultiplicityProofs

/-!
# Frobenius reciprocity in dimensions for a subgroup character

For a finite group `G`, a subgroup `H`, a linear character `χ : H →* ℂˣ` (as the line
representation `h ↦ (χ h) •`) and any finite-dimensional complex representation `σ` of `G`, the
`H`-maps from `χ` into the restriction `σ|_H` and the `G`-maps from Mathlib's coinduced
representation `Representation.coind H.subtype χ` into `σ` have the same dimension.

Claimed: that equality, for every `G`, `H`, `χ` and `σ`, stated with Mathlib types only. Not
claimed: anything about a particular cover or representation. Consumer: Unit 7, which feeds
`ρ := Representation.coind H.subtype χ` into `GaloisCurveCover.top_multiplicity_general`
(`Library/Curves/GeneralChevalleyWeil.lean`) through `g32x_homG_top_finrank`. The agreement of the
left side with `papersMult` is compiled on the Papers side
(`Papers/G34/GeneralChevalleyWeilChecks.lean`).
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- **Frobenius reciprocity in dimensions.** `dim Hom_H(χ, σ|_H) = dim Hom_G(Ind_H^G χ, σ)`, with
`Ind_H^G χ` the coinduced representation (isomorphic to the induced one for finite index). Source:
Serre, Linear Representations of Finite Groups, GTM 42, Springer 1977, §7.2, Theorem 13 (Frobenius
reciprocity), citation not checked against the text (the book is not in the local sources); G34
v1.5, Theorem 5.1, proof ("by Frobenius reciprocity `𝖺(Ind_{H′}^G χ) = a(χ)`"), checked against
source; `papers_g34_frobenius`, `supplier_coinduction_character` and
`Representation.card_inv_mul_sum_char_mul_char_eq_finrank`. -/
theorem finrank_intertwining_res_line_eq_coind {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (σ : Representation ℂ G M) :
    Module.finrank ℂ (Representation.IntertwiningMap
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))
      (σ.comp H.subtype)) =
    Module.finrank ℂ (Representation.IntertwiningMap
      (Representation.coind H.subtype
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))) σ) :=
  finrank_intertwining_res_line_eq_coind_aux H χ σ

-- At `H = ⊤` and `χ = 1` both sides are the dimension of the `G`-invariants of `σ`. The
-- orientation matters at a nonreal `χ`: at `G = H = μ₃` and `σ` the line `ζ ↦ ζ`, the left side
-- is `1` at `χ = id` and `0` at `χ⁻¹` (both compiled below), so a version with `χ⁻¹` on one
-- side only is false.
example {G : Type} [Group G] [Fintype G] {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (σ : Representation ℂ G M) :
    Module.finrank ℂ (Representation.IntertwiningMap
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (1 : (⊤ : Subgroup G) →* ℂˣ)))
      (σ.comp (⊤ : Subgroup G).subtype)) =
    Module.finrank ℂ (Representation.IntertwiningMap
      (Representation.coind (⊤ : Subgroup G).subtype
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp (1 : (⊤ : Subgroup G) →* ℂˣ)))) σ) :=
  finrank_intertwining_res_line_eq_coind ⊤ 1 σ

-- Evidence at `G = H = μ₃` (`μ₃ = rootsOfUnity 3 ℂ`, `H = ⊤`), `χ` the standard character
-- `ζ ↦ ζ` (the subtype of `μ₃` in `ℂˣ`, restricted to `⊤`) and `σ` the line `ζ ↦ ζ`. Both sides
-- are evaluated independently of `finrank_intertwining_res_line_eq_coind`: the left side by
-- Mathlib's character formula on `⊤`, the right side by evaluation at `1`, an isomorphism of
-- `Representation.coind ⊤.subtype (L χ)` with `σ`, followed by the character formula on `μ₃`.
-- Both equal `1`, so the equality is not an instance of `0 = 0`.
set_option maxHeartbeats 400000 in
example [Fintype (rootsOfUnity 3 ℂ)] :
    Module.finrank ℂ (Representation.IntertwiningMap
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
        ((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)))
      (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
          (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)) = 1 ∧
    Module.finrank ℂ (Representation.IntertwiningMap
      (Representation.coind (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
          ((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype))))
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype))) = 1 := by
  classical
  have hchar : ∀ {K : Type} [Group K] (ψ : K →* ℂˣ) (k : K),
      Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp ψ)) k =
        ((ψ k : ℂˣ) : ℂ) := by
    intro K _ ψ k
    change LinearMap.trace ℂ ℂ (Algebra.lmul ℂ ℂ ((ψ k : ℂˣ) : ℂ)) = _
    rw [← Algebra.trace_apply, Algebra.trace_self_apply]
  have hG : Nat.card (rootsOfUnity 3 ℂ) = 3 := Complex.card_rootsOfUnity 3
  have hH : Nat.card (⊤ : Subgroup (rootsOfUnity 3 ℂ)) = 3 := by
    rw [Subgroup.card_top, hG]
  have : Invertible (Nat.card (rootsOfUnity 3 ℂ) : ℂ) :=
    invertibleOfNonzero (by rw [hG]; norm_num)
  have : Invertible (Nat.card (⊤ : Subgroup (rootsOfUnity 3 ℂ)) : ℂ) :=
    invertibleOfNonzero (by rw [hH]; norm_num)
  constructor
  · -- left side: `(1/3) ∑_h h · h⁻¹ = 1`
    have hL : (Module.finrank ℂ (Representation.IntertwiningMap
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
          ((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)))
        (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
            (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)) : ℂ) = 1 := by
      rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
      have e1 : ∀ h : (⊤ : Subgroup (rootsOfUnity 3 ℂ)),
          Representation.character (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
            ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
              (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype) h *
          Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
            ((Units.coeHom ℂ).comp
              ((rootsOfUnity 3 ℂ).subtype.comp
                (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype))) h⁻¹ = 1 := by
        intro h
        rw [show Representation.character (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
            ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
              (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype) h =
            Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
              ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype))
                ((⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype h) from rfl, hchar, hchar]
        simp
      simp only [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [Fintype.card_eq_nat_card, hH]
      norm_num
    exact_mod_cast hL
  · -- right side: `coind ⊤.subtype (L χ) ≅ σ` by evaluation at `1`, then `(1/3) ∑_g g · g⁻¹ = 1`
    let ev : Representation.coindV (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
          ((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype))) ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => f.1 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨fun g => ((g : ℂˣ) : ℂ) * x, by
          intro k g
          change ((((⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype k * g : rootsOfUnity 3 ℂ) :
              ℂˣ) : ℂ) * x = ((((⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype k :
                rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) * (((g : ℂˣ) : ℂ) * x)
          rw [Subgroup.coe_mul, Units.val_mul, mul_assoc]⟩
        left_inv := fun f => Subtype.ext (funext fun g => by
          have h := (Representation.mem_coindV _ _ _).mp f.2 ⟨g, Subgroup.mem_top g⟩ 1
          rw [mul_one] at h
          exact h.symm)
        right_inv := fun x => by
          change (((1 : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) * x = x
          rw [OneMemClass.coe_one, Units.val_one, one_mul] }
    have he : ∀ g : rootsOfUnity 3 ℂ,
        ev.toLinearMap ∘ₗ (Representation.coind (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype
          ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
            ((rootsOfUnity 3 ℂ).subtype.comp
              (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)))) g =
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)) g ∘ₗ ev.toLinearMap := by
      intro g
      refine LinearMap.ext fun f => ?_
      have h := (Representation.mem_coindV _ _ _).mp f.2 ⟨g, Subgroup.mem_top g⟩ 1
      rw [mul_one] at h
      change f.1 (1 * g) = ((g : ℂˣ) : ℂ) * f.1 1
      rw [one_mul]
      exact h
    have hc := Representation.char_iso (Representation.Equiv.mk ev he)
    have hR : (Module.finrank ℂ (Representation.IntertwiningMap
        (Representation.coind (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype
          ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
            ((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype))))
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype))) : ℂ) = 1 := by
      rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank, hc]
      have e2 : ∀ g : rootsOfUnity 3 ℂ,
          Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
            ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)) g *
          Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
            ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)) g⁻¹ = 1 := by
        intro g
        rw [hchar, hchar]
        simp
      simp only [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [Fintype.card_eq_nat_card, hG]
      norm_num
    exact_mod_cast hR

-- Companion at `χ⁻¹`: the left side is `(1/3) ∑_h h²`, the sum of a nontrivial character of
-- `μ₃`, so it is `0`. A version of the statement with `χ⁻¹` on one side only would give `0 = 1`.
set_option maxHeartbeats 400000 in
example [Fintype (rootsOfUnity 3 ℂ)] :
    Module.finrank ℂ (Representation.IntertwiningMap
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
        ((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)⁻¹))
      (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
          (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)) = 0 := by
  classical
  have hchar : ∀ {K : Type} [Group K] (ψ : K →* ℂˣ) (k : K),
      Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp ψ)) k =
        ((ψ k : ℂˣ) : ℂ) := by
    intro K _ ψ k
    change LinearMap.trace ℂ ℂ (Algebra.lmul ℂ ℂ ((ψ k : ℂˣ) : ℂ)) = _
    rw [← Algebra.trace_apply, Algebra.trace_self_apply]
  have hH : Nat.card (⊤ : Subgroup (rootsOfUnity 3 ℂ)) = 3 := by
    rw [Subgroup.card_top, Complex.card_rootsOfUnity 3]
  have : Invertible (Nat.card (⊤ : Subgroup (rootsOfUnity 3 ℂ)) : ℂ) :=
    invertibleOfNonzero (by rw [hH]; norm_num)
  let f : (⊤ : Subgroup (rootsOfUnity 3 ℂ)) →* ℂ := (Units.coeHom ℂ).comp
    (((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype) ^ 2)
  have hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h2 : ((hζ.toRootsOfUnity : ℂˣ) : ℂ) ^ 2 ≠ 1 := by
    rw [IsPrimitiveRoot.val_toRootsOfUnity_coe]
    exact hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hf : f ≠ 1 := by
    intro hf1
    have h1 := congrArg (fun F : (⊤ : Subgroup (rootsOfUnity 3 ℂ)) →* ℂ =>
      F ⟨hζ.toRootsOfUnity, Subgroup.mem_top _⟩) hf1
    simp only [f, MonoidHom.comp_apply, MonoidHom.pow_apply, Units.coeHom_apply,
      Units.val_pow_eq_pow_val, MonoidHom.one_apply] at h1
    exact h2 h1
  have hsum : ∑ h : (⊤ : Subgroup (rootsOfUnity 3 ℂ)), f h = 0 := sum_hom_units_eq_zero f hf
  have hL : (Module.finrank ℂ (Representation.IntertwiningMap
      ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp
        ((rootsOfUnity 3 ℂ).subtype.comp (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)⁻¹))
      (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
        ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
          (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)) : ℂ) = 0 := by
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    have e3 : ∀ h : (⊤ : Subgroup (rootsOfUnity 3 ℂ)),
        Representation.character (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
            (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype) h *
        Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp
            ((rootsOfUnity 3 ℂ).subtype.comp
              (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype)⁻¹)) h⁻¹ = f h := by
      intro h
      rw [show Representation.character (((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
          ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)).comp
            (⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype) h =
          Representation.character ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp
            ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype))
              ((⊤ : Subgroup (rootsOfUnity 3 ℂ)).subtype h) from rfl, hchar, hchar]
      simp [f, sq]
    simp only [e3, hsum, mul_zero]
  exact_mod_cast hL

#print axioms finrank_intertwining_res_line_eq_coind

end HodgeLean.Foundations.Program.G34Native
