module

public import HodgeLean.Foundations.Library.Hilbert.EffectiveCycleCoverageProofs

/-! # Effective cycle coverage from generators

Implication from fibrewise zero, singleton and addition witnesses to coverage of effective cycles on
compact fibres. The existence of the relative geometric witnesses is not proved in this file. -/

@[expose] public section

open AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- Zero, singleton and addition witnesses give coverage with integral multiplicities.
Source: Fulton, Intersection Theory, §1.3, and `codimensionCycleSubgroup.single_apply`. -/
theorem effectiveCycleCoverage_of_zero_single_add
    {M : Type*} (X : M → Scheme.{u}) (d : M → ℕ) [∀ m, CompactSpace (X m)]
    {ι : Type*} {P : ι → Type*} (π : ∀ i, P i → M)
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (hzero : ∀ m, ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = 0)
    (hsingle : ∀ m (x : X m) (hx : Order.coheight x = d m),
      ∃ i, ∃ p : P i, ∃ h : π i p = m,
        (h ▸ cycle i p) = codimensionCycleSubgroup.single x hx 1)
    (hadd : ∀ m (a b : codimensionCycleSubgroup (X m) (d m)),
      (∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = a) →
      (∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = b) →
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = a + b)
    (m : M) (c : codimensionCycleSubgroup (X m) (d m)) (hc : ∀ x, 0 ≤ c x) :
    ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = c :=
  effectiveCycleCoverage_of_zero_single_add_aux X d π cycle hzero hsingle hadd m c hc

example
    {M : Type*} (X : M → Scheme.{u}) (d : M → ℕ) [∀ m, CompactSpace (X m)]
    {ι : Type*} {P : ι → Type*} (π : ∀ i, P i → M)
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (hzero : ∀ m, ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = 0)
    (hsingle : ∀ m (x : X m) (hx : Order.coheight x = d m),
      ∃ i, ∃ p : P i, ∃ h : π i p = m,
        (h ▸ cycle i p) = codimensionCycleSubgroup.single x hx 1)
    (hadd : ∀ m (a b : codimensionCycleSubgroup (X m) (d m)),
      (∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = a) →
      (∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = b) →
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = a + b)
    (m : M) (c : codimensionCycleSubgroup (X m) (d m)) (hc : ∀ x, 0 ≤ c x) :
    ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = c :=
  effectiveCycleCoverage_of_zero_single_add X d π cycle hzero hsingle hadd m c hc

end HodgeLean.Foundations.Library.Hilbert
