module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoLocalImage
public import HodgeLean.Foundations.Program.G34Native.PeripheralFiniteSphereConfiguration
public import HodgeLean.Foundations.Program.G34Native.PeripheralRegularPointIndex

@[expose] public section

/-! # Moving finite labelled sphere configurations with local complex coordinates -/
set_option maxHeartbeats 400000
noncomputable section
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Move two injective finite labelled configurations and their regular base points by
one sphere homeomorphism, with inverse holomorphic coordinate germs at every mark.
The map need not be globally holomorphic.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §§1.2.6, 1.3,
isotopy extension and change of coordinates; local coordinate translations. -/
theorem peripheral_marked_configuration_aux {r : ℕ}
    (a b : Fin r → OnePoint ℂ) (ha : Function.Injective a) (hb : Function.Injective b)
    (x : {z : OnePoint ℂ // z ∉ Set.range a})
    (y : {z : OnePoint ℂ // z ∉ Set.range b}) :
    ∃ e : OnePoint ℂ ≃ₜ OnePoint ℂ,
      e ∘ a = b ∧ e (x : OnePoint ℂ) = y ∧
      ∀ j, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (b j) := by
  let A : Option (Fin r) → OnePoint ℂ := fun i => i.elim (x : OnePoint ℂ) a
  let B : Option (Fin r) → OnePoint ℂ := fun i => i.elim (y : OnePoint ℂ) b
  have hA : Function.Injective A := peripheral_regular_option_injective a ha x x.2
  have hB : Function.Injective B := peripheral_regular_option_injective b hb y y.2
  obtain ⟨e, he, hh⟩ := peripheral_finite_sphere_configuration A B hA hB
  exact ⟨e, funext (fun j => he (some j)), he none, fun j => hh (some j)⟩

#print axioms peripheral_marked_configuration_aux
end HodgeLean.Foundations.Program.G34Native
