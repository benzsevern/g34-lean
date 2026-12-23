module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusBased

@[expose] public section

/-! # Literal induced action on loops outside the twisting annulus -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A based sphere homeomorphism fixes the class of every loop it fixes pointwise. -/
theorem PeripheralBasedHomeomorph.induced_fixed_loop {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}} (E : PeripheralBasedHomeomorph b y)
    (p : Path y y) (hp : ∀ t, E.sphere (p t : OnePoint ℂ) = p t) :
    E.induced (FundamentalGroup.fromPath ⟦p⟧) = FundamentalGroup.fromPath ⟦p⟧ := by
  rw [PeripheralBasedHomeomorph.induced, FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath
    ⟦(p.map E.punctured.continuous).cast E.punctured_base.symm E.punctured_base.symm⟧ =
      FundamentalGroup.fromPath ⟦p⟧
  have heq : (p.map E.punctured.continuous).cast
      E.punctured_base.symm E.punctured_base.symm = p := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact hp t
  rw [heq]

/-- An actual annular sphere twist fixes every based loop lying in its two
pointwise fixed complementary regions, in the retained sphere coordinate.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular support. -/
theorem peripheral_annulus_induced_fixed_loop {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b}) (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (inner outer : ℝ) (hio : inner < outer)
    (hb : ∀ i (w : ℂ), (w : OnePoint ℂ) = e (b i) →
      ‖w‖ ≤ inner ∨ outer ≤ ‖w‖)
    (hy : ∀ w : ℂ, (w : OnePoint ℂ) = e y → ‖w‖ ≤ inner ∨ outer ≤ ‖w‖)
    (p : Path y y)
    (hp : ∀ t (w : ℂ), (w : OnePoint ℂ) = e (p t : OnePoint ℂ) →
      ‖w‖ ≤ inner ∨ outer ≤ ‖w‖) :
    (peripheralAnnulusBased b y e inner outer hio hb hy).induced
      (FundamentalGroup.fromPath ⟦p⟧) = FundamentalGroup.fromPath ⟦p⟧ := by
  apply PeripheralBasedHomeomorph.induced_fixed_loop
  intro t
  apply e.injective
  rw [peripheral_annulus_based_coordinate]
  exact peripheral_annulus_sphere_fixed hio _ (hp t)

end HodgeLean.Foundations.Program.G34Native
