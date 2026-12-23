module

public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Euler identities for finite complexes and finite projective modules

The bodies of `boundedComplexEulerIdentity_aux` and `finiteProjectiveEulerRankLocallyConstant_aux`
(`FibreEulerConstancyProofs`), kept in a module without statements so that fibre Euler
statements built on them import no open module.
-/

@[expose] public section

noncomputable section

open BigOperators
open scoped TensorProduct
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
  (BoundedComplexEulerIdentity FiniteProjectiveEulerRankLocallyConstant)

namespace HodgeLean.Foundations.Library.BaseChange.FiniteEulerIdentities

universe u

/-- The Euler sum of cohomology equals the Euler sum of the terms of a bounded complex of finite
vector spaces.
Source: Stacks Project (2026), §33.33, Lemma 33.33.2 for alternating dimension additivity. -/
theorem boundedComplexEulerIdentity : BoundedComplexEulerIdentity.{u} := by
  intro k _ C δ N hδ hC htail
  have (i : ℕ) : Module.Finite k (C i) := hC i
  let Z (i : ℕ) := LinearMap.ker (δ i)
  let B (i : ℕ) := LinearMap.range (δ i)
  let H (i : ℕ) := Z (i + 1) ⧸ (B i).comap (Z (i + 1)).subtype
  have hquot (i : ℕ) :
      (Module.finrank k (H i) : ℤ) + Module.finrank k (B i) =
        Module.finrank k (Z (i + 1)) := by
    have hle : B i ≤ Z (i + 1) := LinearMap.range_le_ker_iff.mpr (hδ i)
    have he := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have h := ((B i).comap (Z (i + 1)).subtype).finrank_quotient_add_finrank
    rw [he] at h
    exact_mod_cast h
  have hterm (i : ℕ) :
      (Module.finrank k (B i) : ℤ) + Module.finrank k (Z i) =
        Module.finrank k (C i) := by
    exact_mod_cast (δ i).finrank_range_add_finrank_ker
  have hsum (n : ℕ) :
      (Module.finrank k (Z 0) : ℤ) +
        (∑ q ∈ Finset.range n, (-1 : ℤ) ^ (q + 1) * (Module.finrank k (H q) : ℤ)) =
      (∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (Module.finrank k (C i) : ℤ)) +
        (-1 : ℤ) ^ n * (Module.finrank k (Z n) : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
      have hstep :
          (Module.finrank k (Z n) : ℤ) - Module.finrank k (H n) =
            (Module.finrank k (C n) : ℤ) - Module.finrank k (Z (n + 1)) := by
        linarith only [hquot n, hterm n]
      simp only [pow_succ]
      linear_combination ((-1 : ℤ) ^ n) * hstep
  have : Subsingleton (C N) := htail N le_rfl
  have : Subsingleton (Z N) := inferInstance
  simpa only [Module.finrank_zero_of_subsingleton (R := k) (M := Z N),
    Nat.cast_zero, mul_zero, add_zero] using hsum N

/-- The alternating sum of the fibre dimensions of finitely many finite projective modules is
locally constant on the spectrum.
Source: Stacks Project (2026), Lemma 10.78.2 (Tag 00NX), finite projective modules are locally free
of locally constant rank, citation not checked against the text. -/
theorem finiteProjectiveEulerRankLocallyConstant :
    FiniteProjectiveEulerRankLocallyConstant.{u} := by
  intro R _ C N hC
  have h (i : ℕ) : IsLocallyConstant (fun p : PrimeSpectrum R =>
      (-1 : ℤ) ^ i *
        (Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] C i) : ℤ)) := by
    have : Module.Finite R (C i) := (hC i).1
    have : Module.Projective R (C i) := (hC i).2
    have := Module.finitePresentation_of_projective (R := R) (M := C i)
    have := Module.Flat.of_projective (R := R) (M := C i)
    have hr := (Module.isLocallyConstant_rankAtStalk (R := R) (M := C i)).comp
      (fun r : ℕ => (-1 : ℤ) ^ i * (r : ℤ))
    convert hr using 1
    funext p
    exact congrArg (fun r : ℕ => (-1 : ℤ) ^ i * (r : ℤ))
      (p.asIdeal.finrank_fiber_eq_rankAtStalk (M := C i))
  classical
  have hs (s : Finset ℕ) : IsLocallyConstant (fun p : PrimeSpectrum R =>
      ∑ i ∈ s, (-1 : ℤ) ^ i *
        (Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] C i) : ℤ)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact IsLocallyConstant.of_constant _ (fun _ _ => rfl)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).comp₂ ih (· + ·)
  exact hs (Finset.range N)

#print axioms boundedComplexEulerIdentity
#print axioms finiteProjectiveEulerRankLocallyConstant

end HodgeLean.Foundations.Library.BaseChange.FiniteEulerIdentities
