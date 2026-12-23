module

public import HodgeLean.Foundations.Program.LocalSystemExteriorPowerProofs

/-! # Exterior powers of rational local systems

Implication from a rational local system to its exterior power with transport
induced by the original system. The geometric construction of the first
cohomology system is a separate input.
-/

@[expose] public section

open HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Program

/-- Apply the exterior-power functor to the original transport, retaining the
identification at every fibre.
Source: Mathlib `exteriorPower.map_id`, `exteriorPower.map_comp`, and
`HodgeLean.Foundations.Singular.exteriorPowerEquiv`. -/
theorem exteriorPower_localSystem
    {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) (n : ℕ) :
    ∃ (K : d1_LocalSystem B)
      (e : ∀ b, (⋀[ℚ]^n (L.fiber b)) ≃ₗ[ℚ] K.fiber b),
      ∀ {b b'} (γ : Path.Homotopic.Quotient b b'),
        (e b).trans (K.transport γ) =
          (exteriorPowerEquiv (L.transport γ) n).trans (e b') :=
  exteriorPower_localSystem_aux L n

example {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) :
    ∃ (K : d1_LocalSystem B) (e : ∀ b, (⋀[ℚ]^8 (L.fiber b)) ≃ₗ[ℚ] K.fiber b),
      ∀ {b b'} (γ : Path.Homotopic.Quotient b b'),
        (e b).trans (K.transport γ) =
          (exteriorPowerEquiv (L.transport γ) 8).trans (e b') :=
  exteriorPower_localSystem L 8

end HodgeLean.Foundations.Program
