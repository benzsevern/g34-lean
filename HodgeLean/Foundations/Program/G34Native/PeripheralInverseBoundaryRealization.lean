module

public import HodgeLean.Foundations.Program.G34Native.PeripheralOuterInverse
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalBoundary

@[expose] public section

/-! # Uniform inverse radial representatives for algebraic interval actions -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Inverse-boundary action on generators supplies the positive algebraic action
using the inverse sphere map and the original sign flag. -/
theorem peripheral_inverse_boundary_realization {r : ℕ}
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
    ∀ x, s.hom x = (s.hom g)⁻¹ * E.symm.induced x * ((s.hom g)⁻¹)⁻¹ := by
  have heq : s.hom.comp E.induced = (MulAut.conj (s.hom g)⁻¹).toMonoidHom := by
    apply peripheral_presentation_hom_ext δ hp hu
    intro i
    change s.hom (E.induced (δ i)) = (s.hom g)⁻¹ * δ i * ((s.hom g)⁻¹)⁻¹
    rw [hE i, map_mul, map_mul, map_inv]
    split_ifs with hi
    · simp only [map_mul, map_inv, s.boundary]
      rw [s.on_generator, ite_eq_left hi, hs]
      simp only [Bool.false_eq_true, ite_false]
      group
    · rw [s.on_generator, hs]
      simp only [hi, ite_false]
      group
  intro x
  have h := DFunLike.congr_fun heq (E.symm.induced x)
  change s.hom (E.induced (E.symm.induced x)) = _ at h
  have hcancel : E.induced (E.symm.induced x) = x :=
    DFunLike.congr_fun E.symm_induced_inverse.2 x
  rw [hcancel] at h
  exact h

#print axioms peripheral_inverse_boundary_realization
end HodgeLean.Foundations.Program.G34Native
