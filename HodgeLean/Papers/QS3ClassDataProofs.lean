module

public import HodgeLean.Papers.QS3ExponentTransport
public import HodgeLean.Papers.QS3Simplicity

public import HodgeLean.Papers.PapersSupplyExponentTop

@[expose] public section

/-! # QS3 supplier class data

Finite invariance clauses of Lemma 4.2, without geometric supplier inputs.
-/

set_option maxHeartbeats 200000

noncomputable section
namespace HodgeLean.Papers

open Multiplicative

abbrev C := Multiplicative (ZMod 3)
abbrev H : Subgroup C := ⊤
abbrev χ : H →* C := H.subtype
abbrev branches : List C :=
  [ofAdd 1, ofAdd 2, ofAdd 1, ofAdd 2, ofAdd 1, ofAdd 2]

theorem exponent_one : papersExps H χ (ofAdd 1) = {1} := by
  rw [papersExps_top]
  decide

theorem exponent_two : papersExps H χ (ofAdd 2) = {2} := by
  rw [papersExps_top]
  decide

theorem genus_zero : skelg34_genus H branches = 0 := by
  let : Subsingleton (C ⧸ H) := QuotientGroup.subsingleton_quotient_top
  have hc (g : C) :
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (C ⧸ H))) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨Quotient.mk'' (1 : C ⧸ H), ?_⟩
    intro y
    induction y using Quotient.inductionOn' with
    | h c => exact congrArg _ (Subsingleton.elim _ _)
  norm_num [skelg34_genus, branches, hc, Nat.card_unique]

theorem exponent_list : (papersExpsList H χ branches).Perm [1, 2, 1, 2, 1, 2] := by
  apply Multiset.coe_eq_coe.mp
  have ht : papersExpsTuple H χ branches = {1} + {2} + {1} + {2} + {1} + {2} := by
    simp [papersExpsTuple, branches, exponent_one, exponent_two]
  rw [papersExpsList, ht, Multiset.coe_toList]
  rfl

/-- Riemann–Hurwitz genus depends only on the branch conjugacy classes.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_genus_aux {G : Type*} [Group G] [Finite G] {r : ℕ}
    (H : Subgroup G) (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    skelg34_genus H (List.ofFn gs) = skelg34_genus H (List.ofFn gs') := by
  have hc (i : Fin r) :
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (gs i)) (G ⧸ H))) =
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (gs' i)) (G ⧸ H))) := by
    obtain ⟨c, he⟩ := isConj_iff.mp (hg i)
    rw [← he]
    exact Nat.card_congr (qs3_orbitEquiv H c (gs i))
  unfold skelg34_genus
  simp only [List.length_ofFn, List.map_ofFn]
  congr 3
  exact congrArg List.ofFn (funext hc)

example : skelg34_genus H branches = 0 := genus_zero

/-- Changing branch representatives and the cyclic generator transports the exponent multiset.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_exponents_aux {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    papersExpsTuple H χ' (List.ofFn gs') =
      (papersExpsTuple H χ (List.ofFn gs)).map (fun x => (a : ZMod m) * x) := by
  have he (i : Fin r) : papersExps H χ' (gs' i) =
      (papersExps H χ (gs i)).map (fun x => (a : ZMod m) * x) := by
    obtain ⟨c, hc⟩ := isConj_iff.mp (hg i)
    rw [← hc, qs3_exps_conj, qs3_exps_scale H χ χ' a hχ]
  unfold papersExpsTuple
  simp only [List.map_ofFn]
  have hl : List.ofFn (papersExps H χ' ∘ gs') =
      (List.ofFn (papersExps H χ ∘ gs)).map
        (Multiset.map (fun x => (a : ZMod m) * x)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext he)
  rw [hl]
  generalize List.ofFn (papersExps H χ ∘ gs) = L
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Multiset.map_add, ih]

example : (papersExps H χ (ofAdd 1)).map (fun x => (2 : ZMod 3) * x) =
    papersExps H χ (ofAdd 2) := by
  rw [exponent_one, exponent_two, Multiset.map_singleton]
  decide

/-- The number of ramified supplier points is invariant.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_branchCount_aux {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    (papersExpsList H χ (List.ofFn gs)).length = (papersExpsList H χ' (List.ofFn gs')).length := by
  have he := congrArg Multiset.card (qs3_exponents_aux H χ χ' a hχ gs gs' hg)
  simpa only [papersExpsList, Multiset.length_toList, Multiset.card_map] using he.symm

example : (papersExpsList H χ branches).length = 6 := by
  simpa using exponent_list.length_eq

/-- The integer h = 2q − 2 + s is invariant.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_dimension_aux {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    (2 * (skelg34_genus H (List.ofFn gs) : ℤ) - 2 + (papersExpsList H χ (List.ofFn gs)).length) =
      (2 * (skelg34_genus H (List.ofFn gs') : ℤ) - 2 + (papersExpsList H χ' (List.ofFn gs')).length) := by
  rw [qs3_genus_aux H gs gs' hg, qs3_branchCount_aux H χ χ' a hχ gs gs' hg]

example : (2 * (skelg34_genus H branches : ℤ) - 2 +
    (papersExpsList H χ branches).length) = 4 := by
  rw [genus_zero, exponent_list.length_eq]
  norm_num

/-- Supplier admissibility is independent of these choices.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_admissibility_aux {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i))
    (hm : 3 ≤ m) (hsurj : Function.Surjective χ) :
    SupplierAdmissible m (skelg34_genus H (List.ofFn gs)) (papersExpsList H χ (List.ofFn gs)) ↔
      SupplierAdmissible m (skelg34_genus H (List.ofFn gs')) (papersExpsList H χ' (List.ofFn gs')) := by
  letI : NeZero m := ⟨by omega⟩
  have hs : IsSimpleExps m (papersExpsList H χ (List.ofFn gs)) ↔
      IsSimpleExps m (papersExpsList H χ' (List.ofFn gs')) := by
    unfold papersExpsList
    rw [qs3_exponents_aux H χ χ' a hχ gs gs' hg]
    exact qs3_simple_multiset a _
  unfold SupplierAdmissible
  rw [qs3_dimension_aux H χ χ' a hχ gs gs' hg]
  exact and_congr Iff.rfl (and_congr Iff.rfl hs)

example : SupplierAdmissible 3 (skelg34_genus H branches)
    (papersExpsList H χ branches) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [genus_zero, exponent_list.length_eq]; norm_num
  · rw [genus_zero, exponent_list.length_eq]; norm_num
  · refine ⟨[(1, 2), (1, 2), (1, 2)], ?_, ?_⟩
    · exact exponent_list.symm
    · decide

end HodgeLean.Papers
