module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedInverse
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

@[expose] public section

/-! # The common conjugator when inverting an outer representative -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The inverse sphere representative uses the image of the inverse common
conjugator; the same element works on every based group element. -/
theorem peripheral_outer_inverse_formula {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    (s t : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y →*
      FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (hts : t.comp s = MonoidHom.id _) (E : PeripheralBasedHomeomorph b y)
    (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y)
    (ht : ∀ x, t x = g * E.induced x * g⁻¹) :
    ∀ x, s x = (E.symm.induced g)⁻¹ * E.symm.induced x * ((E.symm.induced g)⁻¹)⁻¹ := by
  intro x
  have hsx : t (s x) = x := DFunLike.congr_fun hts x
  have hcancel : E.symm.induced (E.induced (s x)) = s x :=
    DFunLike.congr_fun E.symm_induced_inverse.1 (s x)
  have h := congrArg E.symm.induced (ht (s x))
  rw [hsx] at h
  simp only [map_mul, map_inv, hcancel] at h
  rw [h]
  group

end HodgeLean.Foundations.Program.G34Native
