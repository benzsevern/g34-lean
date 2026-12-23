module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

/-! # Local comparison of continuous families of projections -/

noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Library

/-- The comparison operator of two projections intertwines them. -/
theorem idempotent_comparison_intertwines {R : Type*} [Ring R]
    (p q : R) (hp : p * p = p) (hq : q * q = q) :
    p * (p * q + (1 - p) * (1 - q)) =
      (p * q + (1 - p) * (1 - q)) * q := by
  rw [mul_add, ← mul_assoc, hp]
  have hleft : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have hright : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  rw [← mul_assoc, hleft, zero_mul, add_zero, add_mul, mul_assoc, hq,
    mul_assoc, hright, mul_zero, add_zero]

/-- At equal projections, the comparison operator is the identity. -/
theorem idempotent_comparison_self {R : Type*} [Ring R]
    (p : R) (hp : p * p = p) :
    p * p + (1 - p) * (1 - p) = 1 := by
  noncomm_ring [hp]

/-- A continuous family of projections is locally intertwined with its
value at the reference point by invertible operators. This comparison
also applies when the projection has a nontrivial kernel. -/
theorem continuous_idempotent_local_intertwiner
    {X R : Type*} [TopologicalSpace X] [NormedRing R]
    [HasSummableGeomSeries R]
    (p : X → R) (a : X) (hc : ContinuousAt p a)
    (hp : ∀ᶠ x in 𝓝 a, p x * p x = p x)
    (ha : p a * p a = p a) :
    ∀ᶠ x in 𝓝 a, ∃ t : Rˣ, p x * (t : R) = (t : R) * p a := by
  let t : X → R := fun x ↦ p x * p a + (1 - p x) * (1 - p a)
  have ht : ContinuousAt t a :=
    (hc.mul continuousAt_const).add
      ((continuousAt_const.sub hc).mul continuousAt_const)
  have ht0 : t a = 1 := idempotent_comparison_self (p a) ha
  have hu : IsUnit (t a) := ht0 ▸ isUnit_one
  have hunit : ∀ᶠ x in 𝓝 a, IsUnit (t x) :=
    ht.eventually (Units.isOpen.mem_nhds hu)
  filter_upwards [hp, hunit] with x hx hux
  obtain ⟨u, hu⟩ := hux
  refine ⟨u, ?_⟩
  rw [hu]
  exact idempotent_comparison_intertwines (p x) (p a) hx ha

#print axioms idempotent_comparison_intertwines
#print axioms idempotent_comparison_self
#print axioms continuous_idempotent_local_intertwiner
end HodgeLean.Foundations.Library
