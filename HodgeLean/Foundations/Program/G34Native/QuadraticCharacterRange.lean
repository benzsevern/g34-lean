module

public import HodgeLean.Foundations.Program.G34Native.QuadraticCharacterMap

@[expose] public section

/-! # The exact image of quadratic-linear characters -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable {V Λ : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Λ] {a : ℚ}
  (J : {j : Module.End ℚ V // j ∘ₗ j = a • LinearMap.id})
  (f : V →ₗ[ℚ] (Λ →+ ℚ))

/-- The image retains exactly the rational imaginary character and the original
quadratic precomposition equation. Both directions use the same normalization.
Source: van Geemen, LNM 1594, §5; Bourbaki, Algebra, Ch. II, §1. -/
theorem mem_quadraticCharacterMap_range_iff (j : Λ →+ Λ)
    (hj : ∀ u z, f (J.1 u) z = f u (j z))
    (χ : Λ →+ QuadraticAlgebra ℚ a 0) :
    χ ∈ LinearMap.range (quadraticCharacterMap J f) ↔
      ((QuadraticAlgebra.imₗ a 0 : QuadraticAlgebra ℚ a 0 →ₗ[ℚ] ℚ).toAddMonoidHom.comp χ ∈
        LinearMap.range f) ∧
      (∀ z, χ (j z) = (QuadraticAlgebra.omega : QuadraticAlgebra ℚ a 0) * χ z) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨WithJ.equiv J u, ?_⟩, quadraticCharacterMap_precomp J f j hj u⟩
    rfl
  · rintro ⟨⟨u, hu⟩, hχ⟩
    refine ⟨(WithJ.equiv J).symm u, ?_⟩
    apply AddMonoidHom.ext
    intro z
    apply QuadraticAlgebra.ext
    · change f (J.1 u) z = (χ z).re
      rw [hj, hu]
      change (χ (j z)).im = (χ z).re
      have he := congrArg QuadraticAlgebra.im (hχ z)
      simpa only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, zero_mul, one_mul, zero_add, add_zero] using he
    · change f u z = (χ z).im
      exact congrArg (fun ψ : Λ →+ ℚ => ψ z) hu

#print axioms mem_quadraticCharacterMap_range_iff
end HodgeLean.Foundations.Program.G34Native
