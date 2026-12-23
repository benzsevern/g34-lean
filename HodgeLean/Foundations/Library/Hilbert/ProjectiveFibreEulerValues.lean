module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerDefs
public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs

import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_OrderedAffineCover_nonempty_of_compactSpace
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Program.SchoenSelectedGeometryProjectiveSubscheme

/-! # Uniqueness of fibre Euler values

An Euler value on a fixed ordered affine cover does not depend on the chosen
truncation of the vanishing tail, and fibres of embedded projective families
over a field carry an ordered affine cover, so their Euler values are unique.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerValues

universe u

private theorem sum_range_eq_of_tail_zero {g : ℕ → ℤ} {N L : ℕ} (hNL : N ≤ L)
    (hg : ∀ q ≥ N, g q = 0) :
    ∑ q ∈ Finset.range L, g q = ∑ q ∈ Finset.range N, g q := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr hNL) ?_
  intro q _ hqN
  exact hg q (Nat.le_of_not_lt fun h => hqN (Finset.mem_range.mpr h))

/-- Two Euler values on the same ordered affine cover coincide.
Source: Stacks Project (2026), §33.33, Definition 33.33.1 (finite Euler sums). -/
theorem hasOrderedCechEulerValue_unique {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {M : X.Modules} {K : X.OrderedAffineCover} {χ₁ χ₂ : ℤ}
    (h₁ : HasOrderedCechEulerValue f M K χ₁) (h₂ : HasOrderedCechEulerValue f M K χ₂) :
    χ₁ = χ₂ := by
  obtain ⟨-, -, N₁, ht₁, hχ₁⟩ := h₁
  obtain ⟨-, -, N₂, ht₂, hχ₂⟩ := h₂
  have key : ∀ N : ℕ, N ≤ max N₁ N₂ →
      (∀ q ≥ N, Subsingleton ((Scheme.Modules.toOModulePresheaf f M).HSucc K q)) →
      ∑ q ∈ Finset.range (max N₁ N₂), (-1 : ℤ) ^ (q + 1) *
          (Module.finrank k ((Scheme.Modules.toOModulePresheaf f M).HSucc K q) : ℤ) =
        ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) *
          (Module.finrank k ((Scheme.Modules.toOModulePresheaf f M).HSucc K q) : ℤ) := by
    intro N hN ht
    refine sum_range_eq_of_tail_zero hN fun q hq => ?_
    haveI := ht q hq
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  calc χ₁ = _ := hχ₁
    _ = _ := congrArg
        (fun z => (Module.finrank k ((Scheme.Modules.toOModulePresheaf f M).H0 K) : ℤ) + z)
        ((key N₁ (le_max_left _ _) ht₁).symm.trans (key N₂ (le_max_right _ _) ht₂))
    _ = χ₂ := hχ₂.symm

/-- The fibre of an embedded family at a field point is projective over the field. Source: Hartshorne, Algebraic
Geometry (1977), Chapter II, §4, Exercise 4.9 (composites and base changes of projective morphisms), citation not
checked against the text. -/
theorem projectiveFibre_isProjective (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S) :
    IsProjective ((I.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom s) := by
  letI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  letI : IsProjective (pullback.snd (degreeProjectiveSpace n).hom s) :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  exact HodgeLean.Foundations.Program.s0_projective_comp_closedImmersion _ _

/-- The fibre of an embedded family at a field point is quasi-compact. Source: Hartshorne, Algebraic Geometry (1977),
Chapter II, §4, Theorem 4.9 (projective morphisms are proper), citation not checked against the text. -/
theorem projectiveFibre_compactSpace (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S) :
    CompactSpace (I.comap (productMap (degreeProjectiveSpace n) t)).subscheme := by
  letI := projectiveFibre_isProjective n I K t
  letI : IsProper ((I.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom s) := IsProjective.isProper
  exact QuasiCompact.compactSpace_of_compactSpace
    ((I.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom s)

/-- The Euler value of a degree twist on a fibre at a field point is unique.
Source: Stacks Project (2026), §33.33, Definition 33.33.1 (finite Euler sums). -/
theorem projectiveFibreEulerValue_unique (n : ℕ) {S : Over (Spec ↧ℂ)}
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ S)
    (d : ℕ) {χ₁ χ₂ : ℤ} (h₁ : projectiveFibreEulerValue n I K t d χ₁)
    (h₂ : projectiveFibreEulerValue n I K t d χ₂) : χ₁ = χ₂ := by
  haveI := projectiveFibre_compactSpace n I K t
  obtain ⟨K'⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace
    (I.comap (productMap (degreeProjectiveSpace n) t)).subscheme
  exact hasOrderedCechEulerValue_unique (h₁ K') (h₂ K')

#print axioms hasOrderedCechEulerValue_unique
#print axioms projectiveFibre_isProjective
#print axioms projectiveFibre_compactSpace
#print axioms projectiveFibreEulerValue_unique

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerValues
