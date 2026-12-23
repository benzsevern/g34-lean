module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! # Powers of a redundant homogeneous coordinate

The power identity is the denominator-clearing input to affine Čech
acyclicity on the extra chart. The exponents may differ between charts.
-/
noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a power of a linear combination belongs to the ideal generated
by independently prescribed powers of its terms. This is the finite-cover
radical argument, over an arbitrary commutative ring.
Source: Hartshorne II.2, Proposition 2.2, the distinguished-open cover criterion. -/
theorem linearCombination_power_partition {R ι : Type*} [CommRing R] [Fintype ι]
    (x a : ι → R) (r : ι → ℕ) :
    ∃ N : ℕ, ∃ b : ι → R,
      ∑ j, b j * x j ^ r j = (∑ j, a j * x j) ^ N := by
  let J : Ideal R := Ideal.span (Set.range (fun j => x j ^ r j))
  have hx : ∀ j, x j ∈ J.radical := by
    intro j
    exact ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩
  have hs : (∑ j, a j * x j) ∈ J.radical :=
    Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hx j))
  obtain ⟨N, hN⟩ := hs
  exact ⟨N, Ideal.mem_span_range_iff_exists_fun.mp hN⟩

/-- Checked: if a finite family generates the unit ideal up to radical,
any prescribed powers still generate the unit ideal. The result gives actual
coefficients, as needed for a Čech contracting calculation.
Source: Hartshorne II.2, Proposition 2.2, distinguished-open covers of an affine. -/
theorem unitIdeal_power_partition {R ι : Type*} [CommRing R] [Fintype ι]
    (x : ι → R) (r : ι → ℕ)
    (h : (Ideal.span (Set.range x)).radical = ⊤) :
    ∃ b : ι → R, ∑ j, b j * x j ^ r j = 1 := by
  let J : Ideal R := Ideal.span (Set.range (fun j => x j ^ r j))
  have hle : Ideal.span (Set.range x) ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩
  have hone : (1 : R) ∈ J.radical := by
    have hrad := Ideal.radical_mono hle
    rw [h, Ideal.radical_idem] at hrad
    exact hrad trivial
  obtain ⟨N, hN⟩ := hone
  rw [one_pow] at hN
  exact Ideal.mem_span_range_iff_exists_fun.mp hN

/-- Checked: in a chart where a linear combination is a unit, every family
of powers of the original coordinates has a partition of one.
Source: Hartshorne II.2 and III.4, the distinguished-open cover of the extra chart. -/
theorem linearCombination_unit_power_partition {R ι : Type*} [CommRing R] [Fintype ι]
    (x a : ι → R) (r : ι → ℕ) (h : IsUnit (∑ j, a j * x j)) :
    ∃ b : ι → R, ∑ j, b j * x j ^ r j = 1 := by
  obtain ⟨N, b, hb⟩ := linearCombination_power_partition x a r
  obtain ⟨u, hu⟩ := h.pow N
  refine ⟨fun j => (↑u⁻¹ : R) * b j, ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, hb, ← hu, Units.inv_mul]

#print axioms linearCombination_power_partition
#print axioms unitIdeal_power_partition
#print axioms linearCombination_unit_power_partition
end HodgeLean.Foundations.Library.Hilbert
