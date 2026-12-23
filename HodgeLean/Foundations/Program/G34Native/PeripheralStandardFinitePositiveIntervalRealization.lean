module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalStemAssembly
public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralSingletonInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralPrefixInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffineComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardUniversal
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBaseCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

@[expose] public section

/-! # Positive finite-block interval twists on the literal standard frame -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A positive finite-block interval twist in the explicit standard frame retains its based
sphere representative and one common conjugator. The nondegenerate finite-block
case uses the inverse radial map uniformly, without changing the algebraic sign flag.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §§9.1–9.3. -/
theorem peripheral_standard_finite_positive_interval_realization_aux {n : ℕ} (hn : 1 ≤ n)
    (s : PeripheralIntervalAction (peripheralStandardTuple n))
    (hs : s.negative = false) (hr : s.right < Fin.last (n + 1)) :
    ∃ (E : PeripheralBasedHomeomorph (peripheralStandardBranch n) (peripheralStandardBase n))
      (g : FundamentalGroup
        ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ))
        (peripheralStandardBase n)),
      ∀ x, s.hom x = g * E.induced x * g⁻¹ := by
  have hp := peripheral_standard_tuple_product n
  have hu := peripheral_standard_universal_of_free_finite n (peripheral_standard_finite_universal n)
  by_cases hsingle : s.left = s.right
  · refine ⟨PeripheralBasedHomeomorph.refl _ _, 1, ?_⟩
    intro x
    rw [peripheral_singleton_interval_hom _ hp hu s hsingle,
      PeripheralBasedHomeomorph.refl_induced]
    simp only [MonoidHom.id_apply, one_mul, inv_one, mul_one]
  by_cases hunit : peripheralIntervalProduct (peripheralStandardTuple n) s.left s.right = 1
  · refine ⟨PeripheralBasedHomeomorph.refl _ _, 1, ?_⟩
    intro x
    rw [peripheral_unit_boundary_interval_hom _ hp hu s hunit,
      PeripheralBasedHomeomorph.refl_induced]
    simp only [MonoidHom.id_apply, one_mul, inv_one, mul_one]
  by_cases hprefix : s.left.val = 0 ∧ s.right.val + 2 = n + 2
  · obtain ⟨g, hg⟩ := peripheral_prefix_interval_inner _ hp hu s hprefix.1 hprefix.2
    refine ⟨PeripheralBasedHomeomorph.refl _ _, g, ?_⟩
    intro x
    rw [PeripheralBasedHomeomorph.refl_induced]
    exact hg x
  by_cases hone : n = 1
  · subst n
    obtain ⟨g, hg⟩ := peripheral_three_interval_inner _ hp hu s
    refine ⟨PeripheralBasedHomeomorph.refl _ _, g, ?_⟩
    intro x
    rw [PeripheralBasedHomeomorph.refl_induced]
    exact hg x
  · exact peripheral_standard_interval_stem_assembly hn s hs hr

end HodgeLean.Foundations.Program.G34Native
