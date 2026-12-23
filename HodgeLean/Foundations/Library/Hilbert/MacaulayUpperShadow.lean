module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadowProofs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Upper shadows of multisets

Implication from degree-slice complements and multiset upper-shadow minimization
to the finite Macaulay successor comparison. The scope is unbounded exponents
on a finite variable set, in one pair of adjacent degrees.
-/

/-- Choose the initial segment of a prescribed size in the degree slice.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the segment operator L. -/
theorem exists_monomialColexInitial_card_eq {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d k : ℕ)
    (hk : k ≤ (monomialDegreeSlice σ d).card) :
    ∃ I : Finset (σ →₀ ℕ), I.card = k ∧ (∀ m ∈ I, m.degree = d) ∧
      IsMonomialColexInitial e d I :=
  exists_monomialColexInitial_card_eq_aux e d k hk

example {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d k : ℕ)
    (hk : k ≤ (monomialDegreeSlice σ d).card) :
    ∃ I : Finset (σ →₀ ℕ), I.card = k ∧ (∀ m ∈ I, m.degree = d) ∧
      IsMonomialColexInitial e d I :=
  exists_monomialColexInitial_card_eq e d k hk

/-- Successors and the upper shadow of the lower complement partition the next slice.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the operator P. -/
theorem card_monomialColexSuccessors_add_card_upperShadow {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (B : Finset (σ →₀ ℕ)) :
    (monomialColexSuccessors d B).card +
      (monomialUpperShadow d (monomialDegreeSlice σ d \ B)).card =
        (monomialDegreeSlice σ (d + 1)).card :=
  card_monomialColexSuccessors_add_card_upperShadow_aux d B

example {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (B : Finset (σ →₀ ℕ)) :
    (monomialColexSuccessors d B).card +
      (monomialUpperShadow d (monomialDegreeSlice σ d \ B)).card =
        (monomialDegreeSlice σ (d + 1)).card :=
  card_monomialColexSuccessors_add_card_upperShadow d B

/-- A terminal segment minimizes the upper shadow among equally sized multiset families.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the unrestricted Macaulay inclusion. -/
theorem card_monomialUpperShadow_le_of_colex_compl {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (A L : Finset (σ →₀ ℕ))
    (hA : A ⊆ monomialDegreeSlice σ d) (hL : L ⊆ monomialDegreeSlice σ d)
    (hcard : L.card = A.card)
    (hterminal : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L)) :
    (monomialUpperShadow d L).card ≤ (monomialUpperShadow d A).card :=
  card_monomialUpperShadow_le_of_colex_compl_aux e d A L hA hL hcard hterminal

example {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (A L : Finset (σ →₀ ℕ))
    (hA : A ⊆ monomialDegreeSlice σ d) (hL : L ⊆ monomialDegreeSlice σ d)
    (hcard : L.card = A.card)
    (hterminal : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L)) :
    (monomialUpperShadow d L).card ≤ (monomialUpperShadow d A).card :=
  card_monomialUpperShadow_le_of_colex_compl e d A L hA hL hcard hterminal

namespace MacaulayUpperShadowProofs

/-- Deleting a fixed coordinate identifies the degree-`d + k` fiber with
the degree-`d` slice on the other variables.
Source: Mermin, Compressed ideals, Notation 2.5, coordinate slices. -/
theorem fixedExponentDegreeFiber {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d k : ℕ) :
    let incl : {j : σ // j ≠ i} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
    (monomialDegreeSlice σ (d + k)).filter (fun m => m i = k) =
      (monomialDegreeSlice {j : σ // j ≠ i} d).image
        (fun m => m.embDomain incl + Finsupp.single i k) :=
  fixedExponentDegreeFiber_aux i d k

example {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d k : ℕ) :
    let incl : {j : σ // j ≠ i} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
    (monomialDegreeSlice σ (d + k)).filter (fun m => m i = k) =
      (monomialDegreeSlice {j : σ // j ≠ i} d).image
        (fun m => m.embDomain incl + Finsupp.single i k) :=
  fixedExponentDegreeFiber i d k

/-- Within a fixed-exponent fiber, shadowing commutes with deleting the
fixed coordinate.
Source: Mermin, Compressed ideals, proof of Theorem 2.9, multiplication by a variable other than the fixed variable. -/
theorem fixedExponentUpperShadow {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d k : ℕ) (A : Finset ({j : σ // j ≠ i} →₀ ℕ)) :
    let incl : {j : σ // j ≠ i} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
    let liftExponent : ({j : σ // j ≠ i} →₀ ℕ) → (σ →₀ ℕ) :=
      fun m => m.embDomain incl + Finsupp.single i k
    (monomialUpperShadow (d + k) (A.image liftExponent)).filter (fun m => m i = k) =
      (monomialUpperShadow d A).image liftExponent :=
  fixedExponentUpperShadow_aux i d k A

example {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d k : ℕ) (A : Finset ({j : σ // j ≠ i} →₀ ℕ)) :
    let incl : {j : σ // j ≠ i} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
    let liftExponent : ({j : σ // j ≠ i} →₀ ℕ) → (σ →₀ ℕ) :=
      fun m => m.embDomain incl + Finsupp.single i k
    (monomialUpperShadow (d + k) (A.image liftExponent)).filter (fun m => m i = k) =
      (monomialUpperShadow d A).image liftExponent :=
  fixedExponentUpperShadow i d k A

section

local notation "i₀" => (0 : Fin 2)
local notation "j₁" => (⟨1, by decide⟩ : {j : Fin 2 // j ≠ i₀})

example :
    Finsupp.single i₀ 2 + Finsupp.single 1 1 ∈
      (monomialDegreeSlice (Fin 2) (1 + 2)).filter (fun m => m i₀ = 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  exact Finset.mem_filter.mpr ⟨by simp [monomialDegreeSlice, map_add, Finsupp.degree_single],
    by simp [Finsupp.add_apply, Finsupp.single_eq_of_ne h10]⟩

example :
    let incl : {j : Fin 2 // j ≠ i₀} ↪ Fin 2 := ⟨Subtype.val, Subtype.val_injective⟩
    let liftExponent := fun m : {j : Fin 2 // j ≠ i₀} →₀ ℕ =>
      m.embDomain incl + Finsupp.single i₀ 2
    liftExponent (Finsupp.single j₁ 2) ∈
      (monomialUpperShadow (1 + 2) (({Finsupp.single j₁ 1} :
        Finset ({j : Fin 2 // j ≠ i₀} →₀ ℕ)).image liftExponent)).filter
          (fun m => m i₀ = 2) := by
  classical
  dsimp only
  rw [fixedExponentUpperShadow i₀ 1 2]
  refine Finset.mem_image.mpr ⟨Finsupp.single j₁ 2, ?_, rfl⟩
  simp only [monomialUpperShadow, Finset.mem_filter]
  refine ⟨?_, j₁, ?_, ?_⟩
  · simp [monomialDegreeSlice, Finsupp.degree_single]
  · simp
  · have hstep : Finsupp.single j₁ (1 : ℕ) + Finsupp.single j₁ 1 =
        Finsupp.single j₁ 2 := (Finsupp.single_add j₁ (1 : ℕ) 1).symm
    rw [← hstep, add_tsub_cancel_right]
    exact Finset.mem_singleton_self _

end

/-- The shadow fiber is the union of its within-fiber shadow and the previous
fiber multiplied by the fixed variable.
Source: Mermin, Compressed ideals, proof of Theorem 2.9, multiplication by the fixed variable and by the other variables. -/
theorem fixedExponentShadowDecomposition {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (A : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d)
    (i : σ) (k : ℕ) :
    (monomialUpperShadow d A).filter (fun m => m i = k) =
      (monomialUpperShadow d (A.filter (fun m => m i = k))).filter (fun m => m i = k) ∪
        if 1 ≤ k then
          (A.filter (fun m => m i = k - 1)).image (fun m => m + Finsupp.single i 1)
        else ∅ :=
  fixedExponentShadowDecomposition_aux d A hA i k

example {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (A : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d)
    (i : σ) (k : ℕ) :
    (monomialUpperShadow d A).filter (fun m => m i = k) =
      (monomialUpperShadow d (A.filter (fun m => m i = k))).filter (fun m => m i = k) ∪
        if 1 ≤ k then
          (A.filter (fun m => m i = k - 1)).image (fun m => m + Finsupp.single i 1)
        else ∅ :=
  fixedExponentShadowDecomposition d A hA i k

end MacaulayUpperShadowProofs

end HodgeLean.Foundations.Library.Hilbert
