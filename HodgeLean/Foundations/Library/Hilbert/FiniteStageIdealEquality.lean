module
-- shake: keep-all

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Span

/-! # Finite-stage equality of finitely generated polynomial ideals

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), §8.5
(Thm. 8.5.2: modules and ideals of finite presentation agreeing over a limit agree at a stage),
citation not checked against the text.

`span_eq_descends_to_fg_subalgebra`: two finite families of polynomials over an `R`-algebra `A`
that span the same ideal of `A[x]` already have coefficients in one finitely generated
`R`-subalgebra `A₀ ⊆ A`, and their lifts span the same ideal of `A₀[x]`. This is the elementary
algebraic half of the descent of an equality of two finitely presented closed subschemes of `ℙᴺ_A`
to a finitely generated stage; the passage from ideal sheaves to (saturated) homogeneous ideals is
not part of this file.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Library.Hilbert

/-- Two finite families of polynomials over an `R`-algebra `A` spanning the same ideal of `A[x]`
lift to a finitely generated `R`-subalgebra `A₀ ⊆ A`, where the lifts span the same ideal.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), §8.5, Thm. 8.5.2 (equality of finitely
presented ideals over a filtered colimit of rings holds at a stage), here for polynomial ideals
and the directed union of finitely generated subalgebras; citation not checked against the text. -/
theorem span_eq_descends_to_fg_subalgebra {R A σ ι κ : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Fintype ι] [Fintype κ]
    (f : ι → MvPolynomial σ A) (g : κ → MvPolynomial σ A)
    (h : Ideal.span (Set.range f) = Ideal.span (Set.range g)) :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧
      ∃ (f₀ : ι → MvPolynomial σ A₀) (g₀ : κ → MvPolynomial σ A₀),
        (∀ i, MvPolynomial.map A₀.val.toRingHom (f₀ i) = f i) ∧
        (∀ k, MvPolynomial.map A₀.val.toRingHom (g₀ k) = g k) ∧
        Ideal.span (Set.range f₀) = Ideal.span (Set.range g₀) := by
  classical
  -- Each `f i` is an `A[x]`-combination of the `g k`, and conversely.
  have hf : ∀ i, ∃ c : κ → MvPolynomial σ A, ∑ k, c k • g k = f i := fun i => by
    have hmem : f i ∈ Ideal.span (Set.range g) := by
      rw [← h]
      exact Ideal.subset_span (Set.mem_range_self i)
    exact (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ A)).1 hmem
  have hg : ∀ k, ∃ d : ι → MvPolynomial σ A, ∑ i, d i • f i = g k := fun k => by
    have hmem : g k ∈ Ideal.span (Set.range f) := by
      rw [h]
      exact Ideal.subset_span (Set.mem_range_self k)
    exact (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ A)).1 hmem
  choose c hc using hf
  choose d hd using hg
  -- All coefficients involved.
  let C : Finset A :=
    (Finset.univ.biUnion fun i => (f i).coeffs) ∪ (Finset.univ.biUnion fun k => (g k).coeffs) ∪
      (Finset.univ.biUnion fun i => Finset.univ.biUnion fun k => (c i k).coeffs) ∪
      (Finset.univ.biUnion fun k => Finset.univ.biUnion fun i => (d k i).coeffs)
  let A₀ : Subalgebra R A := Algebra.adjoin R (C : Set A)
  have hlift : ∀ p : MvPolynomial σ A, p.coeffs ⊆ C →
      ∃ p₀ : MvPolynomial σ A₀, MvPolynomial.map A₀.val.toRingHom p₀ = p := by
    intro p hp
    have hmem : p ∈ Set.range (MvPolynomial.map A₀.val.toRingHom) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      exact ⟨⟨a, Algebra.subset_adjoin (hp ha)⟩, rfl⟩
    exact hmem
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) A₀.val.toRingHom) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  have hCf : ∀ i, (f i).coeffs ⊆ C := fun i a ha => by
    simp only [C, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl ⟨i, ha⟩))
  have hCg : ∀ k, (g k).coeffs ⊆ C := fun k a ha => by
    simp only [C, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨k, ha⟩))
  have hCc : ∀ i k, (c i k).coeffs ⊆ C := fun i k a ha => by
    simp only [C, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨i, k, ha⟩)
  have hCd : ∀ k i, (d k i).coeffs ⊆ C := fun k i a ha => by
    simp only [C, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨k, i, ha⟩
  choose f₀ hf₀ using fun i => hlift (f i) (hCf i)
  choose g₀ hg₀ using fun k => hlift (g k) (hCg k)
  choose c₀ hc₀ using fun i k => hlift (c i k) (hCc i k)
  choose d₀ hd₀ using fun k i => hlift (d k i) (hCd k i)
  refine ⟨A₀, Subalgebra.fg_adjoin_finset C, f₀, g₀, hf₀, hg₀, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have heq : f₀ i = ∑ k, c₀ i k • g₀ k := hinj (by
      rw [hf₀, map_sum]
      simp only [smul_eq_mul, map_mul, hc₀, hg₀]
      rw [← hc i]
      simp only [smul_eq_mul])
    rw [heq]
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c₀ i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have heq : g₀ k = ∑ i, d₀ k i • f₀ i := hinj (by
      rw [hg₀, map_sum]
      simp only [smul_eq_mul, map_mul, hd₀, hf₀]
      rw [← hd k]
      simp only [smul_eq_mul])
    rw [heq]
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨d₀ k, rfl⟩

/-- Finitely many inclusions `𝔟ⱼ A[x] ⊆ 𝔟'ⱼ A[x]` between extensions of finitely generated ideals of
`R[x]` already hold over one finitely generated `R`-subalgebra `B ⊆ A`.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), §8.5, Thm. 8.5.2 (relations between finitely
presented modules over a filtered colimit of rings hold at a stage), here for the directed union of
finitely generated subalgebras; citation not checked against the text. -/
theorem map_le_descends_to_fg_subalgebra {R A σ κ : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Finite κ] (𝔟 𝔟' : κ → Ideal (MvPolynomial σ R)) (hfg : ∀ j, (𝔟 j).FG)
    (hfg' : ∀ j, (𝔟' j).FG)
    (h : ∀ j, (𝔟 j).map (MvPolynomial.map (algebraMap R A)) ≤
      (𝔟' j).map (MvPolynomial.map (algebraMap R A))) :
    ∃ B : Subalgebra R A, B.FG ∧ ∀ j, (𝔟 j).map (MvPolynomial.map (algebraMap R B)) ≤
      (𝔟' j).map (MvPolynomial.map (algebraMap R B)) := by
  classical
  have := Fintype.ofFinite κ
  choose s hs₀ using hfg
  choose s' hs'₀ using hfg'
  have hs : ∀ j, Ideal.span (s j : Set (MvPolynomial σ R)) = 𝔟 j := hs₀
  have hs' : ∀ j, Ideal.span (s' j : Set (MvPolynomial σ R)) = 𝔟' j := hs'₀
  -- Each generator of `𝔟 j`, extended to `A`, is an `A[x]`-combination of those of `𝔟' j`.
  have hcomb : ∀ j (a : s j), ∃ c : s' j → MvPolynomial σ A,
      ∑ b, c b • MvPolynomial.map (algebraMap R A) (b : MvPolynomial σ R) =
        MvPolynomial.map (algebraMap R A) (a : MvPolynomial σ R) := by
    intro j a
    have hmem : MvPolynomial.map (algebraMap R A) (a : MvPolynomial σ R) ∈
        Ideal.span (Set.range fun b : s' j =>
          MvPolynomial.map (algebraMap R A) (b : MvPolynomial σ R)) := by
      have ha : (a : MvPolynomial σ R) ∈ 𝔟 j := by
        rw [← hs j]
        exact Ideal.subset_span a.2
      have h1 := h j (Ideal.mem_map_of_mem _ ha)
      rw [← hs' j, Ideal.map_span, Set.image_eq_range] at h1
      exact h1
    exact (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ A)).1 hmem
  choose c hc using hcomb
  let C : Finset A := Finset.univ.biUnion fun j => Finset.univ.biUnion fun a : s j =>
    Finset.univ.biUnion fun b : s' j => (c j a b).coeffs
  let B : Subalgebra R A := Algebra.adjoin R (C : Set A)
  have hBA : (algebraMap B A).comp (algebraMap R B) = algebraMap R A := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap B A)) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  have hlift : ∀ j a b, ∃ c₀ : MvPolynomial σ B,
      MvPolynomial.map (algebraMap B A) c₀ = c j a b := by
    intro j a b
    rw [← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    refine ⟨⟨x, Algebra.subset_adjoin ?_⟩, rfl⟩
    simp only [C, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion]
    exact ⟨j, a, b, hx⟩
  choose c₀ hc₀ using hlift
  refine ⟨B, Subalgebra.fg_adjoin_finset C, fun j => ?_⟩
  rw [← hs j, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  have heq : MvPolynomial.map (algebraMap R B) a =
      ∑ b, c₀ j ⟨a, ha⟩ b • MvPolynomial.map (algebraMap R B) (b : MvPolynomial σ R) := by
    apply hinj
    rw [map_sum, MvPolynomial.map_map, hBA, ← hc j ⟨a, ha⟩]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, smul_eq_mul, map_mul, hc₀, MvPolynomial.map_map, hBA]
  rw [heq]
  refine Submodule.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ ?_
  have hb : (b : MvPolynomial σ R) ∈ 𝔟' j := by
    rw [← hs' j]
    exact Ideal.subset_span b.2
  exact Ideal.mem_map_of_mem _ hb

#print axioms span_eq_descends_to_fg_subalgebra
#print axioms map_le_descends_to_fg_subalgebra

end HodgeLean.Foundations.Library.Hilbert
