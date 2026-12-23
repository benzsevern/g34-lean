module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPlaneConfiguration

@[expose] public section

/-! # Holomorphic inverse germs of the compactified plane matching map -/
set_option maxHeartbeats 400000
noncomputable section
open Filter Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A plane translation germ gives a holomorphic inverse germ at the image point
in the sphere compactification. -/
theorem peripheral_onePoint_inverse_holomorphic (e : ℂ ≃ₜ ℂ) (a b : ℂ)
    (hab : e a = b) (he : e =ᶠ[𝓝 a] (fun z => z + (b - a))) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.onePointCongr.symm (b : OnePoint ℂ) := by
  have hi := peripheral_translation_germ_inverse e a (b - a) he
  rw [hab] at hi
  let T := (Homeomorph.addRight (a - b)).onePointCongr
  have H : e.onePointCongr.symm =ᶠ[𝓝 (b : OnePoint ℂ)] T := by
    rw [OnePoint.nhds_coe_eq]
    change ∀ᶠ z : ℂ in 𝓝 b,
      ((e.symm z : ℂ) : OnePoint ℂ) = ((z + (a - b) : ℂ) : OnePoint ℂ)
    filter_upwards [hi] with z hz
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    rw [hz]
    abel
  exact (RiemannRochTop_sphere_translation_holomorphic (a - b)).contMDiffAt.congr_of_eventuallyEq H

#print axioms peripheral_onePoint_inverse_holomorphic
end HodgeLean.Foundations.Program.G34Native
