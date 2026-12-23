module

public import HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphicStepsProofs

/-! # Steps of the holomorphy of continuous roots of monic polynomials

Scope. Four one-step statements whose composite is
`MonicRootHolomorphic.differentiableOn_of_continuousOn_monic_root` (step L3.2a of the G34 Q0
unit 8 split): (1) a monic polynomial over a characteristic-zero factorial ring divides a power of
a monic polynomial with nonzero discriminant; (2) a continuous simple root is complex
differentiable; (3) a continuous function that is complex differentiable off the zeros of an
analytic function, not locally zero, on a connected open subset of `ℂ^n` is complex
differentiable there; (4) near a point, a root of a monic polynomial with analytic coefficients
is a root of one whose roots are simple off such a zero set; and (4a) a monic polynomial over
the analytic germs at a point with nonzero discriminant has representatives, indexed by
`Fin` of its degree, whose fibre roots are simple off the zeros of an analytic function.
Claimed here: the statements only; the composite is not wired in this module. Statements 1–4 use
Mathlib imports only; 4a uses the germ ring `AnalyticDivisorAlgebraic11.AnalyticGermAt`.
-/

public section

open Filter Topology Polynomial

namespace HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphicSteps

/-- Step 1 (squarefree reduction). A monic polynomial over a characteristic-zero unique
factorization domain divides a power of a monic polynomial with nonzero discriminant.
Consumer: `exists_local_simple_root_reduction_aux` (`MonicRootHolomorphicStepsProofs.lean:62`),
applied to the analytic germ ring at a point.
Source: Lang, *Algebra* (3rd ed., 2002), Ch. IV, §2 (Gauss lemma) and §8 (discriminant and
separability; citation not checked against the text). -/
theorem exists_monic_discr_ne_zero_dvd_pow {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CharZero R] {A : R[X]} (hA : A.Monic) :
    ∃ (B : R[X]) (m : ℕ), B.Monic ∧ B.discr ≠ 0 ∧ A ∣ B ^ m :=
  exists_monic_discr_ne_zero_dvd_pow_aux hA

#print axioms exists_monic_discr_ne_zero_dvd_pow

/-- Step 2 (simple roots). A continuous root of a monic polynomial with complex-differentiable
coefficients is complex differentiable at a point where it is a simple root.
Consumer: `MonicRootHolomorphic.differentiableOn_of_continuousOn_monic_root_aux`
(`MonicRootHolomorphicProofs.lean:20`), off the zero set of step 4.
Source: Gunning–Rossi, *Analytic Functions of Several Complex Variables* (1965), Ch. I, §B,
Theorem 4 (implicit functions; citation not checked against the text). -/
theorem differentiableAt_of_continuousAt_simple_root {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : ℕ} (a : Fin d → E → ℂ) (f : E → ℂ) {x : E}
    (ha : ∀ i, DifferentiableAt ℂ (a i) x) (hf : ContinuousAt f x)
    (hroot : ∀ᶠ z in 𝓝 x, f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ) = 0)
    (hsimple : (d : ℂ) * f x ^ (d - 1) + ∑ i : Fin d, (i : ℂ) * a i x * f x ^ ((i : ℕ) - 1) ≠ 0) :
    DifferentiableAt ℂ f x :=
  differentiableAt_of_continuousAt_simple_root_aux a f ha hf hroot hsimple

#print axioms differentiableAt_of_continuousAt_simple_root

/-- Step 3 (Riemann extension, continuous form). A function continuous on a connected open
subset of `ℂ^n` and complex differentiable off the zeros of an analytic function that is not
locally zero at one point is complex differentiable on the whole set.
Consumer: `MonicRootHolomorphic.differentiableOn_of_continuousOn_monic_root_aux`
(`MonicRootHolomorphicProofs.lean:20`), on the neighbourhood of step 4.
Source: Gunning–Rossi, *Analytic Functions of Several Complex Variables* (1965), Ch. III, §C
(Riemann extension theorem across an analytic subset, as cited at
`AnalyticGermRemmertStein.lean:19`; citation not checked against the text). -/
theorem differentiableOn_of_continuousOn_of_differentiableAt_off_zeros {n : ℕ}
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) (hconn : IsPreconnected V)
    (δ : (Fin n → ℂ) → ℂ) (hδ : AnalyticOnNhd ℂ δ V) {q : Fin n → ℂ} (hq : q ∈ V)
    (hne : ¬ (δ =ᶠ[𝓝 q] fun _ ↦ 0)) (f : (Fin n → ℂ) → ℂ) (hf : ContinuousOn f V)
    (hd : ∀ x ∈ V, δ x ≠ 0 → DifferentiableAt ℂ f x) :
    DifferentiableOn ℂ f V :=
  differentiableOn_of_continuousOn_of_differentiableAt_off_zeros_aux hV hconn δ hδ hq hne f hf hd

#print axioms differentiableOn_of_continuousOn_of_differentiableAt_off_zeros

/-- Step 4 (local reduction). Near a point, a pointwise root of a monic polynomial with analytic
coefficients is a pointwise root of a monic polynomial with analytic coefficients whose roots are
simple off the zeros of an analytic function that is not locally zero at the point. Consumer:
`MonicRootHolomorphic.differentiableOn_of_continuousOn_monic_root_aux`
(`MonicRootHolomorphicProofs.lean:20`), at each point of `U`. Source: Gunning–Rossi, *Analytic
Functions of Several Complex Variables* (1965), Ch. II, §B, Theorems 3–6 (the germ ring is
factorial) and Definition 1 (discriminant; citation not checked against the text). -/
theorem exists_local_simple_root_reduction {k d : ℕ} {U : Set (Fin k → ℂ)} (hU : IsOpen U)
    (a : Fin d → (Fin k → ℂ) → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U) (f : (Fin k → ℂ) → ℂ)
    (hroot : ∀ z ∈ U, f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ) = 0)
    {p : Fin k → ℂ} (hp : p ∈ U) :
    ∃ (e : ℕ) (b : Fin e → (Fin k → ℂ) → ℂ) (δ : (Fin k → ℂ) → ℂ) (V : Set (Fin k → ℂ)),
      IsOpen V ∧ IsPreconnected V ∧ p ∈ V ∧ V ⊆ U ∧ (∀ i, AnalyticOnNhd ℂ (b i) V) ∧
      AnalyticOnNhd ℂ δ V ∧ ¬ (δ =ᶠ[𝓝 p] fun _ ↦ 0) ∧
      (∀ z ∈ V, f z ^ e + ∑ i : Fin e, b i z * f z ^ (i : ℕ) = 0) ∧
      ∀ z ∈ V, δ z ≠ 0 →
        (e : ℂ) * f z ^ (e - 1) + ∑ i : Fin e, (i : ℂ) * b i z * f z ^ ((i : ℕ) - 1) ≠ 0 :=
  exists_local_simple_root_reduction_aux hU a ha f hroot hp

#print axioms exists_local_simple_root_reduction

/-- Step 4a (representatives with simple fibre roots). For a monic polynomial over the analytic
germs at `p` with nonzero discriminant, there are representatives near `p` of its coefficients,
indexed by `Fin B.natDegree`, and an analytic function not locally zero at `p`, such that every
root of a fibre is simple where that function is nonzero.
Consumer: `exists_local_simple_root_reduction_aux` (`MonicRootHolomorphicStepsProofs.lean`,
through `exists_fin_representatives_simple_roots_aux`), applied to the polynomial of step 1.
Source: Gunning–Rossi, *Analytic Functions of Several Complex Variables* (1965), Ch. II, §B,
Definition 1 (discriminant; citation not checked against the text). -/
theorem exists_fin_representatives_simple_roots {k : ℕ} (p : Fin k → ℂ)
    (B : Polynomial (AnalyticDivisorAlgebraic11.AnalyticGermAt k p)) (hB : B.Monic)
    (hD : B.discr ≠ 0) :
    ∃ (b : Fin B.natDegree → (Fin k → ℂ) → ℂ) (δ : (Fin k → ℂ) → ℂ) (W : Set (Fin k → ℂ)),
      W ∈ 𝓝 p ∧ (∀ i, AnalyticOnNhd ℂ (b i) W) ∧ AnalyticOnNhd ℂ δ W ∧ ¬ (δ =ᶠ[𝓝 p] fun _ ↦ 0) ∧
      (∀ i : Fin B.natDegree, @Filter.Germ.ofFun (Fin k → ℂ) ℂ (𝓝 p) (b i) = (B.coeff i).1) ∧
      ∀ z ∈ W, δ z ≠ 0 → ∀ w : ℂ,
        w ^ B.natDegree + ∑ i : Fin B.natDegree, b i z * w ^ (i : ℕ) = 0 →
        (B.natDegree : ℂ) * w ^ (B.natDegree - 1) +
          ∑ i : Fin B.natDegree, (i : ℂ) * b i z * w ^ ((i : ℕ) - 1) ≠ 0 :=
  exists_fin_representatives_simple_roots_aux p B hB hD

#print axioms exists_fin_representatives_simple_roots

end HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphicSteps
