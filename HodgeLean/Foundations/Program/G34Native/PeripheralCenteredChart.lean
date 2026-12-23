module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso

@[expose] public section

/-! # Centered holomorphic sphere coordinates with a holomorphic inverse -/

set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Center a manifold chart while retaining the holomorphic inverse germ.
Source: the complex sphere atlas and translation of its coordinate. -/
theorem peripheral_centered_inverse_chart (b : OnePoint ℂ) :
    ∃ d : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
      b ∈ d.source ∧ d b = 0 ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm 0 := by
  let φ := chartAt ℂ b
  let d := φ.trans (Homeomorph.addRight (-φ b)).toOpenPartialHomeomorph
  have hb : b ∈ d.source := ⟨mem_chart_source ℂ b, Set.mem_univ _⟩
  have hd0 : d b = 0 := by
    change φ b + -φ b = 0
    exact add_neg_cancel _
  refine ⟨d, hb, hd0, ?_⟩
  have hφ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ.symm (φ b) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b)
      (φ.map_source (mem_chart_source ℂ b))
  have hφ' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ.symm ((0 : ℂ) - -φ b) := by
    simpa only [zero_sub, neg_neg] using hφ
  change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => φ.symm (z - -φ b)) 0
  exact hφ'.comp 0 (contMDiffAt_id.sub contMDiffAt_const)

#print axioms peripheral_centered_inverse_chart

end HodgeLean.Foundations.Program.G34Native
