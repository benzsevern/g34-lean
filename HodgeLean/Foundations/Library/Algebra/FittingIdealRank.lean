module

public import HodgeLean.Foundations.Library.Algebra.FittingIdealBaseChange
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

/-! # Rank conditions on Fitting ideals

The rank `r` Fitting conditions on a finite module `M` are `Fit_k M = 0` for `k < r` and
`Fit_r M = R` (`IsFittingRank`). Over a local ring they hold exactly when `M ≅ R^r`
(`isFittingRank_iff_nonempty_linearEquiv`); over any commutative ring they hold exactly when every
localization `R_p ⊗[R] M` at a prime is free of rank `r` (`isFittingRank_iff_localization`).

Source: The Stacks Project, Tag 07ZD (Lemma 15.8.7, a finite module is finite locally free of rank
`r` iff `Fit_{r-1} = 0` and `Fit_r = R`) and Tag 07ZC (Lemma 15.8.8 in the local case), version of
2026; citation not checked against the text.

Scope: algebra only. The ideal sheaves of Fitting ideals and the rank strata on schemes are not
stated here.
-/

noncomputable section

open Matrix TensorProduct

namespace HodgeLean.Foundations.Library.Fitting

variable {R : Type*} [CommRing R]

section Minor

variable {F : Type*} [AddCommGroup F] [Module R F]

/-- A square matrix of positive size with entries in an ideal has its determinant in it. -/
theorem det_mem_of_forall_mem (I : Ideal R) {j : ℕ} (A : Matrix (Fin (j + 1)) (Fin (j + 1)) R)
    (h : ∀ a b, A a b ∈ I) : A.det ∈ I := by
  rw [det_succ_row_zero]
  exact Submodule.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (h 0 b))

/-- If every functional takes its values on `K` in `I`, the minors of positive size lie in `I`. -/
theorem minorIdeal_succ_le_of_forall (K : Submodule R F) (I : Ideal R)
    (h : ∀ v ∈ K, ∀ φ : Module.Dual R F, φ v ∈ I) (j : ℕ) : minorIdeal K (j + 1) ≤ I := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨v, φ, rfl⟩
  exact det_mem_of_forall_mem I _ fun a b => h _ (v a).2 (φ b)

/-- A submodule of `R^n` whose `1 × 1` minors vanish is zero. -/
theorem eq_bot_of_minorIdeal_one {n : ℕ} (K : Submodule R (Fin n → R))
    (h : minorIdeal K 1 = ⊥) : K = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  funext i
  have hdet := det_mem_minorIdeal K (fun _ : Fin 1 => (⟨v, hv⟩ : K))
    fun _ => (LinearMap.proj i : (Fin n → R) →ₗ[R] R)
  rw [h, Ideal.mem_bot, det_unique, of_apply, LinearMap.proj_apply] at hdet
  exact hdet

/-- Over a local ring, if some ideal of minors of positive size of `K ⊆ R^n` is the unit ideal,
some vector of `K` has a unit coordinate. -/
theorem exists_isUnit_apply_of_minorIdeal_eq_top [IsLocalRing R] {n j : ℕ}
    (K : Submodule R (Fin n → R)) (h : minorIdeal K (j + 1) = ⊤) :
    ∃ v ∈ K, ∃ i, IsUnit (v i) := by
  by_contra hne
  push_neg at hne
  have hle : minorIdeal K (j + 1) ≤ IsLocalRing.maximalIdeal R := by
    refine minorIdeal_succ_le_of_forall K _ (fun v hv φ => ?_) j
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_right _ _
      ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hne v hv i)))
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle

end Minor

section Shorten

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Insertion of a zero coordinate at `i`, as a linear map `R^m → R^{m+1}`.

Source: The Stacks Project, Tag 07ZC (Lemma 15.8.8, proof: over a local ring a relation with a
unit coordinate removes one generator), version of 2026; citation not checked against the text. -/
def insertZero {m : ℕ} (i : Fin (m + 1)) : (Fin m → R) →ₗ[R] (Fin (m + 1) → R) where
  toFun x := Fin.insertNth i 0 x
  map_add' x y := by
    funext k
    cases k using Fin.succAboveCases i with
    | x => simp only [Fin.insertNth_apply_same, Pi.add_apply, add_zero]
    | p j => simp only [Fin.insertNth_apply_succAbove, Pi.add_apply]
  map_smul' c x := by
    funext k
    cases k using Fin.succAboveCases i with
    | x => simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, mul_zero,
        RingHom.id_apply]
    | p j => simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, RingHom.id_apply]

theorem insertZero_apply {m : ℕ} (i : Fin (m + 1)) (x : Fin m → R) :
    insertZero i x = Fin.insertNth i (0 : R) x := rfl

/-- A surjection `R^{m+1} → M` whose kernel contains a vector with a unit coordinate can be
shortened to a surjection `R^m → M`. -/
theorem exists_surjective_of_isUnit_apply {m : ℕ} (f : (Fin (m + 1) → R) →ₗ[R] M)
    (hf : Function.Surjective f) (v : Fin (m + 1) → R) (hv : f v = 0) (i : Fin (m + 1))
    (hu : IsUnit (v i)) : ∃ g : (Fin m → R) →ₗ[R] M, Function.Surjective g := by
  refine ⟨f ∘ₗ insertZero i, fun y => ?_⟩
  obtain ⟨w, rfl⟩ := hf y
  let c : R := w i * ↑hu.unit⁻¹
  refine ⟨fun j => w (i.succAbove j) - c * v (i.succAbove j), ?_⟩
  have hx : insertZero i (fun j => w (i.succAbove j) - c * v (i.succAbove j)) = w - c • v := by
    funext k
    cases k using Fin.succAboveCases i with
    | x =>
      have hc : c * v i = w i := by
        simp only [c, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [insertZero_apply, Fin.insertNth_apply_same, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hc, sub_self]
    | p j =>
      rw [insertZero_apply, Fin.insertNth_apply_succAbove, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [LinearMap.comp_apply, hx, map_sub, map_smul, hv, smul_zero, sub_zero]

end Shorten

section Rank

variable (R) (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The rank `r` Fitting conditions: `Fit_k M = 0` for every `k < r` and `Fit_r M = R`.

Source: The Stacks Project, Tag 07ZD (Lemma 15.8.7), version of 2026; citation not checked against
the text. -/
def IsFittingRank (r : ℕ) : Prop :=
  (∀ k < r, fittingIdeal R M k = ⊥) ∧ fittingIdeal R M r = ⊤

variable {R M}

theorem fittingIdeal_monotone : Monotone (fittingIdeal R M) :=
  monotone_nat_of_le_succ fittingIdeal_le_succ

/-- For positive rank the conditions are `Fit_{r-1} M = 0` and `Fit_r M = R`, as in Stacks. -/
theorem isFittingRank_succ_iff (s : ℕ) :
    IsFittingRank R M (s + 1) ↔ fittingIdeal R M s = ⊥ ∧ fittingIdeal R M (s + 1) = ⊤ := by
  refine ⟨fun h => ⟨h.1 s (Nat.lt_succ_self s), h.2⟩, fun h => ⟨fun k hk => ?_, h.2⟩⟩
  rw [eq_bot_iff, ← h.1]
  exact fittingIdeal_monotone (Nat.le_of_lt_succ hk)

theorem isFittingRank_zero_iff : IsFittingRank R M 0 ↔ fittingIdeal R M 0 = ⊤ :=
  ⟨fun h => h.2, fun h => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), h⟩⟩

theorem isFittingRank_congr {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (e : M ≃ₗ[R] N) (r : ℕ) : IsFittingRank R M r ↔ IsFittingRank R N r := by
  simp only [IsFittingRank, fittingIdeal_congr e]

/-- The free module of rank `r` satisfies the rank `r` conditions. -/
theorem isFittingRank_pi (r : ℕ) : IsFittingRank R (Fin r → R) r :=
  ⟨fun _ hk => fittingIdeal_pi_of_lt hk, fittingIdeal_pi_of_le le_rfl⟩

theorem isFittingRank_of_linearEquiv {r : ℕ} (e : M ≃ₗ[R] (Fin r → R)) : IsFittingRank R M r :=
  (isFittingRank_congr e r).2 (isFittingRank_pi r)

/-- Over a local ring, a surjection from `R^n` with `n ≤ r` and the rank `r` conditions is an
isomorphism, and then `n = r`. -/
theorem nonempty_linearEquiv_of_surjective_of_le [IsLocalRing R] {r : ℕ}
    (h : IsFittingRank R M r) {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    (hn : n ≤ r) : Nonempty (M ≃ₗ[R] (Fin r → R)) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · have hK : LinearMap.ker f = ⊥ := by
      cases n with
      | zero =>
        rw [eq_bot_iff]
        intro v _
        rw [Submodule.mem_bot]
        exact Subsingleton.elim v 0
      | succ s =>
        have hs := h.1 s (Nat.lt_succ_self s)
        rw [fittingIdeal_eq_minorIdeal f hf, show s + 1 - s = 1 by omega] at hs
        exact eq_bot_of_minorIdeal_one _ hs
    exact ⟨(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.1 hK, hf⟩).symm⟩
  · exfalso
    have htop := fittingIdeal_eq_top_of_le f hf (le_refl n)
    rw [h.1 n hlt] at htop
    exact bot_ne_top htop

/-- Over a local ring, a surjection from `R^{m+1}` with `r < m + 1` and the rank `r` conditions
can be shortened. -/
theorem exists_surjective_of_lt [IsLocalRing R] {r : ℕ} (h : IsFittingRank R M r) {m : ℕ}
    (f : (Fin (m + 1) → R) →ₗ[R] M) (hf : Function.Surjective f) (hm : r < m + 1) :
    ∃ g : (Fin m → R) →ₗ[R] M, Function.Surjective g := by
  have htop := h.2
  rw [fittingIdeal_eq_minorIdeal f hf, show m + 1 - r = (m - r) + 1 by omega] at htop
  obtain ⟨v, hv, i, hu⟩ := exists_isUnit_apply_of_minorIdeal_eq_top _ htop
  exact exists_surjective_of_isUnit_apply f hf v hv i hu

/-- Over a local ring, the rank `r` conditions give `M ≅ R^r`.

Source: The Stacks Project, Tag 07ZD (Lemma 15.8.7), version of 2026; citation not checked against
the text. -/
theorem nonempty_linearEquiv_of_isFittingRank [IsLocalRing R] {r : ℕ}
    (h : IsFittingRank R M r) : Nonempty (M ≃ₗ[R] (Fin r → R)) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  induction n with
  | zero => exact nonempty_linearEquiv_of_surjective_of_le h f hf (Nat.zero_le r)
  | succ m ih =>
    by_cases hm : m + 1 ≤ r
    · exact nonempty_linearEquiv_of_surjective_of_le h f hf hm
    · obtain ⟨g, hg⟩ := exists_surjective_of_lt h f hf (by omega)
      exact ih g hg

/-- Over a local ring, a finite module satisfies the rank `r` Fitting conditions iff it is free
of rank `r`.

Source: The Stacks Project, Tag 07ZD (Lemma 15.8.7), version of 2026; citation not checked against
the text. -/
theorem isFittingRank_iff_nonempty_linearEquiv [IsLocalRing R] (r : ℕ) :
    IsFittingRank R M r ↔ Nonempty (M ≃ₗ[R] (Fin r → R)) :=
  ⟨nonempty_linearEquiv_of_isFittingRank, fun ⟨e⟩ => isFittingRank_of_linearEquiv e⟩

end Rank

section Local

/-- An ideal is the unit ideal iff its localization at every prime is. -/
theorem eq_top_iff_forall_map_localization (I : Ideal R) :
    I = ⊤ ↔ ∀ (p : Ideal R) [p.IsPrime],
      I.map (algebraMap R (Localization.AtPrime p)) = ⊤ := by
  refine ⟨fun h p _ => by rw [h, Ideal.map_top], fun h => ?_⟩
  by_contra hne
  obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hne
  have hmap := h p
  revert hmap
  rw [imp_false, ← ne_eq,
    IsLocalization.map_algebraMap_ne_top_iff_disjoint p.primeCompl]
  rw [Set.disjoint_left]
  intro x hx hxI
  exact hx (hIp hxI)

/-- An ideal is zero iff its localization at every prime is. -/
theorem eq_bot_iff_forall_map_localization (I : Ideal R) :
    I = ⊥ ↔ ∀ (p : Ideal R) [p.IsPrime],
      I.map (algebraMap R (Localization.AtPrime p)) = ⊥ := by
  refine ⟨fun h p _ => by rw [h, Ideal.map_bot], fun h => ?_⟩
  exact ideal_eq_bot_of_localization' I fun J hJ => h J

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The rank `r` Fitting conditions localize. -/
theorem isFittingRank_iff_forall_localization (r : ℕ) :
    IsFittingRank R M r ↔ ∀ (p : Ideal R) [p.IsPrime],
      IsFittingRank (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M) r := by
  simp only [IsFittingRank, fittingIdeal_baseChange]
  constructor
  · intro h p _
    exact ⟨fun k hk => (eq_bot_iff_forall_map_localization _).1 (h.1 k hk) p,
      (eq_top_iff_forall_map_localization _).1 h.2 p⟩
  · intro h
    exact ⟨fun k hk => (eq_bot_iff_forall_map_localization _).2 fun p _ => (h p).1 k hk,
      (eq_top_iff_forall_map_localization _).2 fun p _ => (h p).2⟩

/-- A finite module satisfies the rank `r` Fitting conditions iff its localization at every prime
is free of rank `r`.

Source: The Stacks Project, Tag 07ZD (Lemma 15.8.7), version of 2026; citation not checked against
the text. -/
theorem isFittingRank_iff_localization (r : ℕ) :
    IsFittingRank R M r ↔ ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((Localization.AtPrime p ⊗[R] M) ≃ₗ[Localization.AtPrime p]
        (Fin r → Localization.AtPrime p)) := by
  rw [isFittingRank_iff_forall_localization]
  exact forall_congr' fun p => forall_congr' fun _ => isFittingRank_iff_nonempty_linearEquiv r

end Local

end HodgeLean.Foundations.Library.Fitting
