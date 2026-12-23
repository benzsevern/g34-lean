module

public import HodgeLean.Foundations.Program.G34Native.PeripheralInverseBoundaryRealization

@[expose] public section

/-! # The opposite crossing formula from the inverse sphere map -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Inversion transports the common conjugator to every generator at once. -/
theorem peripheral_inverse_crossing_formula {r : ℕ}
    {b : Fin r → OnePoint ℂ} {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    (δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →* H,
        ∀ j, φ (δ j) = v j)
    (s : PeripheralIntervalAction δ) (hs : s.negative = false)
    (E : PeripheralBasedHomeomorph b y)
    (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hE : ∀ i, E.induced (δ i) = g⁻¹ *
      (if s.left ≤ i ∧ i ≤ s.right then
        (peripheralIntervalProduct δ s.left s.right)⁻¹ * δ i *
          peripheralIntervalProduct δ s.left s.right else δ i) * g) :
    ∃ h, ∀ i, E.symm.induced (δ i) = h⁻¹ *
      (if s.left ≤ i ∧ i ≤ s.right then
        peripheralIntervalProduct δ s.left s.right * δ i *
          (peripheralIntervalProduct δ s.left s.right)⁻¹ else δ i) * h := by
  refine ⟨(s.hom g)⁻¹, ?_⟩
  intro i
  have h := peripheral_inverse_boundary_realization δ hp hu s hs E g hE (δ i)
  rw [s.on_generator, hs] at h
  simp only [Bool.false_eq_true, ite_false] at h
  calc
    E.symm.induced (δ i) = s.hom g *
        ((s.hom g)⁻¹ * E.symm.induced (δ i) * ((s.hom g)⁻¹)⁻¹) *
          (s.hom g)⁻¹ := by group
    _ = _ := by rw [← h]; group

#print axioms peripheral_inverse_crossing_formula
end HodgeLean.Foundations.Program.G34Native
