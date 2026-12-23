module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardImageIntervalRealization
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedCellComparison
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalRealizationTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralMarkedConfiguration
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralSingletonInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralPrefixInterval
public import HodgeLean.Foundations.Program.G34Native.PeripheralPositiveIntervalRealization

@[expose] public section

/-! # Interval realization on retained geometric sphere cells -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A signed interval twist is realized on the retained cell decomposition whose
adjacent arc classes are the supplied peripheral generators. The characteristic
maps and arcs belong to this very tuple.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1 and §§9.1–9.3;
Hatcher, Algebraic Topology, §2.2, characteristic maps of surface cells. -/
theorem peripheral_cell_interval_realization_aux {r : ℕ} (hr : 3 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (δ j) = v j)
    (hl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = δ j)
    (C : PeripheralBaseCells b y δ) (s : PeripheralIntervalAction δ) :
    ∃ (E : PeripheralBasedHomeomorph b y)
      (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y),
      ∀ x, s.hom x = g * E.induced x * g⁻¹ := by
  refine peripheral_interval_realization_of_positive δ hp hu ?_ s
  intro s hspositive
  by_cases hsingleton : s.left = s.right
  · refine ⟨PeripheralBasedHomeomorph.refl b y, 1, ?_⟩
    intro x
    rw [peripheral_singleton_interval_hom δ hp hu s hsingleton,
      PeripheralBasedHomeomorph.refl_induced]
    simp only [MonoidHom.id_apply, one_mul, inv_one, mul_one]
  by_cases hunit : peripheralIntervalProduct δ s.left s.right = 1
  · refine ⟨PeripheralBasedHomeomorph.refl b y, 1, ?_⟩
    intro x
    rw [peripheral_unit_boundary_interval_hom δ hp hu s hunit,
      PeripheralBasedHomeomorph.refl_induced]
    simp only [MonoidHom.id_apply, one_mul, inv_one, mul_one]
  by_cases hprefix : s.left.val = 0 ∧ s.right.val + 2 = r
  · obtain ⟨g, hg⟩ := peripheral_prefix_interval_inner δ hp hu s hprefix.1 hprefix.2
    refine ⟨PeripheralBasedHomeomorph.refl b y, g, ?_⟩
    intro x
    rw [PeripheralBasedHomeomorph.refl_induced]
    exact hg x
  by_cases hthree : r = 3
  · subst r
    obtain ⟨g, hg⟩ := peripheral_three_interval_inner δ hp hu s
    refine ⟨PeripheralBasedHomeomorph.refl b y, g, ?_⟩
    intro x
    rw [PeripheralBasedHomeomorph.refl_induced]
    exact hg x
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    obtain ⟨e, heq, hy, _⟩ := peripheral_marked_configuration_aux
      (peripheralStandardBranch n) b (peripheral_standard_branch_injective n) hb
      (peripheralStandardBase n) y
    subst b
    have hy' : peripheralComplementHomeomorph (peripheralStandardBranch n) e
        (peripheralStandardBase n) = y := Subtype.ext hy
    subst y
    let D := peripheralStandardImageCells n e
    let H := peripheralBasedCellComparison (by omega) C D
    have hH (j) : H.induced (δ j) = peripheralStandardImageTuple n e j :=
      peripheral_based_cell_comparison_generator (by omega) C D j
    exact peripheral_positive_interval_realization_transport δ
      (peripheralStandardImageTuple n e) H hH
      (fun t ht => peripheral_standard_image_positive_interval_realization_aux
        (n := n) (by omega) e t ht) s hspositive

end HodgeLean.Foundations.Program.G34Native
