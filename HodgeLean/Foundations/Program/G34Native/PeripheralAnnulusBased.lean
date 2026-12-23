module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusSupport
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph

@[expose] public section

/-! # Based annular sphere homeomorphisms in a retained coordinate -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An annulus avoiding the labelled points and base point gives an actual based
sphere homeomorphism, conjugated through the specified sphere coordinate.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular twists. -/
def peripheralAnnulusBased {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (inner outer : ℝ) (hio : inner < outer)
    (hb : ∀ i (w : ℂ), (w : OnePoint ℂ) = e (b i) →
      ‖w‖ ≤ inner ∨ outer ≤ ‖w‖)
    (hy : ∀ w : ℂ, (w : OnePoint ℂ) = e y → ‖w‖ ≤ inner ∨ outer ≤ ‖w‖) :
    PeripheralBasedHomeomorph b y where
  sphere := e.trans ((peripheralRadialSphere (peripheralAnnulusAngle inner outer)
    (peripheral_annulus_angle_continuous inner outer)).trans e.symm)
  branch i := by
    change e.symm (peripheralRadialSphere (peripheralAnnulusAngle inner outer)
      (peripheral_annulus_angle_continuous inner outer) (e (b i))) = b i
    rw [peripheral_annulus_sphere_fixed hio _ (hb i), e.symm_apply_apply]
  base := by
    change e.symm (peripheralRadialSphere (peripheralAnnulusAngle inner outer)
      (peripheral_annulus_angle_continuous inner outer) (e y)) = y
    rw [peripheral_annulus_sphere_fixed hio _ hy, e.symm_apply_apply]

/-- In the retained coordinate, the sphere action is exactly the radial twist. -/
theorem peripheral_annulus_based_coordinate {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (inner outer : ℝ) (hio : inner < outer)
    (hb : ∀ i (w : ℂ), (w : OnePoint ℂ) = e (b i) →
      ‖w‖ ≤ inner ∨ outer ≤ ‖w‖)
    (hy : ∀ w : ℂ, (w : OnePoint ℂ) = e y → ‖w‖ ≤ inner ∨ outer ≤ ‖w‖)
    (z : OnePoint ℂ) :
    e ((peripheralAnnulusBased b y e inner outer hio hb hy).sphere z) =
      peripheralRadialSphere (peripheralAnnulusAngle inner outer)
        (peripheral_annulus_angle_continuous inner outer) (e z) := by
  exact e.apply_symm_apply _

end HodgeLean.Foundations.Program.G34Native
