module

public import HodgeLean.Foundations.Library.Hilbert.CechExactSequence
public import HodgeLean.Foundations.Library.Hilbert.RegularitySteps
public import HodgeLean.Foundations.Library.Hilbert.IdealCech
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Euler additivity for finite native Čech cohomology -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The alternating sum of the actual finite cohomology dimensions. -/
def nativeCechEuler {n : ℕ} (D : GradedModule ℂ n) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i * Module.finrank ℂ (GradedModule.H D i)

/-- Rank cancellation in a finite long exact sequence, grouped in triples. -/
theorem alternating_rank_cancellation (a b c r s u : ℕ → ℚ)
    (hfirst : a 0 = r 0)
    (hA : ∀ i, a (i + 1) = u i + r (i + 1))
    (hB : ∀ i, b i = r i + s i)
    (hC : ∀ i, c i = s i + u i) (N : ℕ) (hlast : u N = 0) :
    (∑ i ∈ Finset.range (N + 1), (-1 : ℚ) ^ i * (a i - b i + c i)) = 0 := by
  have hsum : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ i * (a i - b i + c i)) =
        (-1 : ℚ) ^ k * u k := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        one_mul, hfirst, hB, hC]
      ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hA k, hB (k + 1), hC (k + 1), pow_succ]
      ring
  rw [hsum, hlast, mul_zero]

/-- Checked: native Euler characteristics are additive in a degreewise short
exact sequence of finitely generated graded modules. All terms are the actual
quotient cohomology groups, including H⁰.
Source: Hartshorne III.4, long exact cohomology sequence and Euler additivity. -/
theorem nativeCechEuler_additive {n : ℕ} {A B C : GradedModule ℂ n}
    (f : GradedModule.Hom A B) (g : GradedModule.Hom B C)
    (hf : ∀ i, Function.Injective (GradedModule.Hom.cochainMap f i))
    (hg : ∀ i, Function.Surjective (GradedModule.Hom.cochainMap g i))
    (hex : ∀ i, LinearMap.range (GradedModule.Hom.cochainMap f i) =
      LinearMap.ker (GradedModule.Hom.cochainMap g i))
    (hA : GradedModule.IsFG A) (hB : GradedModule.IsFG B)
    (hC : GradedModule.IsFG C) :
    nativeCechEuler B = nativeCechEuler A + nativeCechEuler C := by
  haveI : ∀ i, Module.Finite ℂ (GradedModule.H A i) :=
    fun i => GradedModule.finite_cohomology_of_isFG A hA i
  haveI : ∀ i, Module.Finite ℂ (GradedModule.H B i) :=
    fun i => GradedModule.finite_cohomology_of_isFG B hB i
  haveI : ∀ i, Module.Finite ℂ (GradedModule.H C i) :=
    fun i => GradedModule.finite_cohomology_of_isFG C hC i
  let F := fun i => GradedModule.Hom.HMap f i
  let G := fun i => GradedModule.Hom.HMap g i
  let δ := cechConnecting f g hf hg hex
  let a := fun i => (Module.finrank ℂ (GradedModule.H A i) : ℚ)
  let b := fun i => (Module.finrank ℂ (GradedModule.H B i) : ℚ)
  let c := fun i => (Module.finrank ℂ (GradedModule.H C i) : ℚ)
  let r := fun i => (Module.finrank ℂ (LinearMap.range (F i)) : ℚ)
  let s := fun i => (Module.finrank ℂ (LinearMap.range (G i)) : ℚ)
  let u := fun i => (Module.finrank ℂ (LinearMap.range (δ i)) : ℚ)
  have hfirst : a 0 = r 0 := by
    have hfi : Function.Injective (F 0) := by
      intro x y hxy
      apply Subtype.ext
      apply hf 0
      exact congrArg Subtype.val hxy
    dsimp only [a, r]
    exact_mod_cast (LinearMap.finrank_range_of_inj hfi).symm
  have hAr : ∀ i, a (i + 1) = u i + r (i + 1) := by
    intro i
    have h := (F (i + 1)).finrank_range_add_finrank_ker
    rw [← cech_exact_connecting_left f g hf hg hex i] at h
    have h' : Module.finrank ℂ (GradedModule.H A (i + 1)) =
        Module.finrank ℂ (LinearMap.range (δ i)) +
          Module.finrank ℂ (LinearMap.range (F (i + 1))) := by
      dsimp only [F, G, δ] at h ⊢
      omega
    dsimp only [a, u, r]
    exact_mod_cast h'
  have hBr : ∀ i, b i = r i + s i := by
    intro i
    have h := (G i).finrank_range_add_finrank_ker
    rw [← cech_exact_middle f g hf hg hex i] at h
    have h' : Module.finrank ℂ (GradedModule.H B i) =
        Module.finrank ℂ (LinearMap.range (F i)) +
          Module.finrank ℂ (LinearMap.range (G i)) := by
      dsimp only [F, G, δ] at h ⊢
      omega
    dsimp only [b, r, s]
    exact_mod_cast h'
  have hCr : ∀ i, c i = s i + u i := by
    intro i
    have h := (δ i).finrank_range_add_finrank_ker
    rw [← cech_exact_connecting_right f g hf hg hex i] at h
    have h' : Module.finrank ℂ (GradedModule.H C i) =
        Module.finrank ℂ (LinearMap.range (G i)) +
          Module.finrank ℂ (LinearMap.range (δ i)) := by
      dsimp only [F, G, δ] at h ⊢
      omega
    dsimp only [c, s, u]
    exact_mod_cast h'
  have hlast : u n = 0 := by
    haveI := GradedModule.subsingleton_cohomology_of_lt A (Nat.lt_succ_self n)
    dsimp only [u]
    exact_mod_cast (Module.finrank_zero_of_subsingleton :
      Module.finrank ℂ (LinearMap.range (δ n)) = 0)
  have h := alternating_rank_cancellation a b c r s u hfirst hAr hBr hCr n hlast
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  change nativeCechEuler A - nativeCechEuler B + nativeCechEuler C = 0 at h
  linarith

/-- Checked: the Euler difference of two adjacent ideal twists is the Euler
characteristic of the actual native hyperplane restriction.
Source: Hartshorne III.4, Euler additivity; Nitsure §2, hyperplane sequence. -/
theorem native_hyperplane_euler_difference {n : ℕ} (D : GradedModule ℂ n)
    (hD : GradedModule.IsFG D) (v : Fin (n + 1) → ℂ)
    (hinj : Function.Injective (linearEquationOperator D v))
    (hstrict : ∀ t a, linearEquationOperator D v a ∈ D.grade (t + 1) → a ∈ D.grade t)
    (t : ℤ) :
    nativeCechEuler (D.shift (t + 1)) - nativeCechEuler (D.shift t) =
      nativeCechEuler ((linearHyperplane D v).shift (t + 1)) := by
  obtain ⟨σ⟩ := hD
  let σQ := mapGradedPresentation σ (linearHyperplaneMap D v) (by
    rintro d a ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩)
  have hf := fun i => (hyperplane_cochain_exact_aux D v hinj hstrict t i).1
  have hg := fun i => (hyperplane_cochain_exact_aux D v hinj hstrict t i).2.1
  have hex := fun i => (hyperplane_cochain_exact_aux D v hinj hstrict t i).2.2
  have he := nativeCechEuler_additive (linearEquationTwistHom D v t)
    ((linearHyperplaneMap D v).shift (t + 1)) hf hg hex
    ⟨shiftGradedPresentation σ t⟩ ⟨shiftGradedPresentation σ (t + 1)⟩
    ⟨shiftGradedPresentation σQ (t + 1)⟩
  linarith

#print axioms native_hyperplane_euler_difference

#print axioms nativeCechEuler
#print axioms alternating_rank_cancellation
#print axioms nativeCechEuler_additive
end HodgeLean.Foundations.Library.Hilbert
