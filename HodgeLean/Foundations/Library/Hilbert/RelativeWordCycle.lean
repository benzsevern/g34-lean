module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeWordCycleProofs

/-! # Effective cycles from ordered relative component tuples

Implication from integral embedded component fibres and surjective word sources
to effectivity and coverage for the cycle incidence consumer.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- Every ordered tuple gives an effective cycle on the fibre of its projection.
Source: Fulton, Intersection Theory, §1.3 and §1.5, and `codimensionCycleSubgroup.single_apply`. -/
theorem relativeWordCycle_effective
    {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    (w : List ι) (p : P w) (x : X (cover w p).1) :
    0 ≤ relativeWordCycle component cover w p x :=
  relativeWordCycle_effective_aux component cover w p x

example
    {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    (w : List ι) (p : P w) (x : X (cover w p).1) :
    0 ≤ relativeWordCycle component cover w p x :=
  relativeWordCycle_effective component cover w p x

/-- Surjective word sources and integral component coverage give every effective cycle with its multiplicities.
Source: `coveredWordProduct_zero`, `coveredWordProduct_append`, and `effectiveCycleCoverage_of_zero_single_add`. -/
theorem relativeWordCycle_coverage
    {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    [∀ m, CompactSpace (X m)]
    (hsurj : ∀ w, Function.Surjective (cover w))
    (hcomponent : ∀ m (x : X m), Order.coheight x = d m →
      ∃ i, ∃ a : A i m, (component i m a).point.val = x)
    (m : M) (c : codimensionCycleSubgroup (X m) (d m)) (hc : ∀ x, 0 ≤ c x) :
    ∃ w, ∃ p : P w, ∃ h : (cover w p).1 = m, (h ▸ relativeWordCycle component cover w p) = c :=
  relativeWordCycle_coverage_aux component cover hsurj hcomponent m c hc

example
    {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    [∀ m, CompactSpace (X m)]
    (hsurj : ∀ w, Function.Surjective (cover w))
    (hcomponent : ∀ m (x : X m), Order.coheight x = d m →
      ∃ i, ∃ a : A i m, (component i m a).point.val = x)
    (m : M) (c : codimensionCycleSubgroup (X m) (d m)) (hc : ∀ x, 0 ≤ c x) :
    ∃ w, ∃ p : P w, ∃ h : (cover w p).1 = m, (h ▸ relativeWordCycle component cover w p) = c :=
  relativeWordCycle_coverage component cover hsurj hcomponent m c hc

end HodgeLean.Foundations.Library.Hilbert
