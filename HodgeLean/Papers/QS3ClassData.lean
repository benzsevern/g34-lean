module

public import HodgeLean.Papers.QS3ClassDataProofs

@[expose] public section

/-! # QS3 supplier class data

Finite invariance clauses of Lemma 4.2, without geometric supplier inputs.
-/

set_option maxHeartbeats 200000

noncomputable section
namespace HodgeLean.Papers

open Multiplicative

/-- Riemann–Hurwitz genus depends only on the branch conjugacy classes.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_genus {G : Type*} [Group G] [Finite G] {r : ℕ}
    (H : Subgroup G) (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    skelg34_genus H (List.ofFn gs) = skelg34_genus H (List.ofFn gs') := qs3_genus_aux H gs gs' hg

example : skelg34_genus H branches = 0 := genus_zero

/-- Changing branch representatives and the cyclic generator transports the exponent multiset.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_exponents {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    papersExpsTuple H χ' (List.ofFn gs') =
      (papersExpsTuple H χ (List.ofFn gs)).map (fun x => (a : ZMod m) * x) := qs3_exponents_aux H χ χ' a hχ gs gs' hg

example : (papersExps H χ (ofAdd 1)).map (fun x => (2 : ZMod 3) * x) =
    papersExps H χ (ofAdd 2) := by
  rw [exponent_one, exponent_two, Multiset.map_singleton]
  decide

/-- The number of ramified supplier points is invariant.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_branchCount {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    (papersExpsList H χ (List.ofFn gs)).length = (papersExpsList H χ' (List.ofFn gs')).length := qs3_branchCount_aux H χ χ' a hχ gs gs' hg

example : (papersExpsList H χ branches).length = 6 := by
  simpa using exponent_list.length_eq

/-- The integer h = 2q − 2 + s is invariant.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_dimension {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i)) :
    (2 * (skelg34_genus H (List.ofFn gs) : ℤ) - 2 + (papersExpsList H χ (List.ofFn gs)).length) =
      (2 * (skelg34_genus H (List.ofFn gs') : ℤ) - 2 + (papersExpsList H χ' (List.ofFn gs')).length) := qs3_dimension_aux H χ χ' a hχ gs gs' hg

example : (2 * (skelg34_genus H branches : ℤ) - 2 +
    (papersExpsList H χ branches).length) = 4 := by
  rw [genus_zero, exponent_list.length_eq]
  norm_num

/-- Supplier admissibility is independent of these choices.
Source: Severn, QS3 / G34 v1.5 (21 October 2026), Lemma 4.2, printed p. 8;
HexagonMath 2610.00387v2, `weil-qsqrt3-v1.5.tex`. -/
theorem qs3_admissibility {G : Type*} [Group G] [Finite G] {m r : ℕ}
    (H : Subgroup G) (χ χ' : H →* Multiplicative (ZMod m))
    (a : (ZMod m)ˣ)
    (hχ : ∀ x, Multiplicative.toAdd (χ' x) = a * Multiplicative.toAdd (χ x))
    (gs gs' : Fin r → G) (hg : ∀ i, IsConj (gs i) (gs' i))
    (hm : 3 ≤ m) (hsurj : Function.Surjective χ) :
    SupplierAdmissible m (skelg34_genus H (List.ofFn gs)) (papersExpsList H χ (List.ofFn gs)) ↔
      SupplierAdmissible m (skelg34_genus H (List.ofFn gs')) (papersExpsList H χ' (List.ofFn gs')) := qs3_admissibility_aux H χ χ' a hχ gs gs' hg hm hsurj

example : SupplierAdmissible 3 (skelg34_genus H branches)
    (papersExpsList H χ branches) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [genus_zero, exponent_list.length_eq]; norm_num
  · rw [genus_zero, exponent_list.length_eq]; norm_num
  · refine ⟨[(1, 2), (1, 2), (1, 2)], ?_, ?_⟩
    · exact exponent_list.symm
    · decide

end HodgeLean.Papers
