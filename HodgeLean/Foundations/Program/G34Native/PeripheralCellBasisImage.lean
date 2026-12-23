module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCellsMap
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoLocalImage
public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationMap

@[expose] public section

/-! # Moving cells and their positive peripheral presentation together -/
set_option maxHeartbeats 400000
noncomputable section
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Transport the cells, the universal presentation and positive lassos using the same
ambient homeomorphism. Only inverse coordinate germs at the marks are required. -/
theorem peripheral_cell_basis_image {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (δ j) = v j)
    (hl : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = δ j)
    (B : PeripheralBaseCells b y δ) (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : ∀ j, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e (b j))) :
    ∃ γ : Fin r → FundamentalGroup
        ((Set.range (e ∘ b))ᶜ : Set (OnePoint ℂ)) (peripheralComplementHomeomorph b e y),
      (List.ofFn γ).reverse.prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H),
        (List.ofFn v).reverse.prod = 1 →
        ∃! φ : FundamentalGroup ((Set.range (e ∘ b))ᶜ : Set (OnePoint ℂ))
          (peripheralComplementHomeomorph b e y) →* H, ∀ j, φ (γ j) = v j) ∧
      (∀ j, ∃ L : PeripheralLasso (Set.range (e ∘ b))
          (peripheralComplementHomeomorph b e y) (e (b j)),
        FundamentalGroup.fromPath ⟦L.loop⟧ = γ j) ∧
      Nonempty (PeripheralBaseCells (e ∘ b) (peripheralComplementHomeomorph b e y) γ) := by
  let eB := peripheralComplementHomeomorph b e
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map eB y
  obtain ⟨hp', hu'⟩ := peripheral_presentation_map δ hp hu g
  have hmap (p : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y) :
      g p = FundamentalGroup.map ⟨eB, eB.continuous⟩ y p := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep p.toPath
    have hp : FundamentalGroup.fromPath ⟦a⟧ = p := congrArg FundamentalGroup.fromPath ha
    rw [← hp]
    exact hg a
  refine ⟨fun j => g (δ j), hp', hu', ?_, ?_⟩
  · intro j
    obtain ⟨L, hL⟩ := hl j
    obtain ⟨M, hM⟩ := peripheral_lasso_image_at e eB (fun _ => rfl) (he j) L
    refine ⟨M, ?_⟩
    rw [hM, ← hg, hL]
  · have C := B.map e
    have ht : (fun j => FundamentalGroup.map ⟨eB, eB.continuous⟩ y (δ j)) =
        (fun j => g (δ j)) := funext (fun j => (hmap (δ j)).symm)
    change PeripheralBaseCells (e ∘ b) (eB y)
      (fun j => FundamentalGroup.map ⟨eB, eB.continuous⟩ y (δ j)) at C
    rw [ht] at C
    exact ⟨C⟩

#print axioms peripheral_cell_basis_image
end HodgeLean.Foundations.Program.G34Native
