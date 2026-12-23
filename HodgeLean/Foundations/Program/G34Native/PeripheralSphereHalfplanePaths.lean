module

public import HodgeLean.Foundations.Program.G34Native.PeripheralWeakHalfplanePaths
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

/-! # Half-plane detours transported through an affine chart -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An affine chart transports weak half-plane path comparisons with both
original endpoints and path representatives retained. -/
theorem peripheral_chart_halfplane_paths_homotopic {X : Type} [TopologicalSpace X]
    (A : Set ℂ) (hA : ∀ z ∈ A, z.im = 0)
    (J : {z : ℂ // z ∉ A} ≃ₜ X) {x y : X} (p q : Path x y)
    (ε : ℝ) (hε : ε ≠ 0)
    (hp : ∀ t, 0 ≤ ε * (J.symm (p t) : ℂ).im)
    (hq : ∀ t, 0 ≤ ε * (J.symm (q t) : ℂ).im) : p.Homotopic q := by
  have h := peripheral_weak_halfplane_paths_homotopic A hA
    (p.map J.symm.continuous) (q.map J.symm.continuous) ε hε hp hq
  have h' := (h.map ⟨J, J.continuous⟩).pathCast
    (J.apply_symm_apply x).symm (J.apply_symm_apply y).symm
  have ep : (((p.map J.symm.continuous).map J.continuous).cast
      (J.apply_symm_apply x).symm (J.apply_symm_apply y).symm) = p := by
    apply Path.ext
    funext t
    exact J.apply_symm_apply (p t)
  have eq : (((q.map J.symm.continuous).map J.continuous).cast
      (J.apply_symm_apply x).symm (J.apply_symm_apply y).symm) = q := by
    apply Path.ext
    funext t
    exact J.apply_symm_apply (q t)
  rwa [ep, eq] at h'

end HodgeLean.Foundations.Program.G34Native
