module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalProjection

@[expose] public section

/-! # Flat derivatives along analytic curves -/
noncomputable section
open Topology Manifold
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

/-- The flat-coordinate derivative satisfies the chain rule along a curve.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1, the flat connection. -/
theorem boundary_flatDeriv_curve_comp
    {E B H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (σ : ℂ → H) (F : B → H) (f : ℂ → B) (b : ℂ)
    (hev : σ =ᶠ[𝓝 b] (F ∘ f))
    (hF : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ H) → ℂ)
      (d1_coord H ∘ F) (f b))
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f b) (v : ℂ) :
    d1_flatDeriv ℂ σ b v = d1_flatDeriv E F (f b)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, E) f b v) := by
  have hev' : (d1_coord H ∘ σ) =ᶠ[𝓝 b] ((d1_coord H ∘ F) ∘ f) := by
    filter_upwards [hev] with z hz
    simp only [Function.comp_apply, hz]
  unfold d1_flatDeriv
  rw [hev'.mfderiv_eq, mfderiv_comp b hF hf]
  rfl

#print axioms boundary_flatDeriv_curve_comp

/-- Griffiths transversality along a holomorphic curve with a local
holomorphic left inverse. A graph projection extends the slice section
inside the same period chart before taking its flat derivative.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1. -/
theorem boundary_periodMap_curve_derivative
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    (V : d1_PolarizedVHS E B) (U : Set B) (hU : IsSimplyConnected U)
    (hUo : IsOpen U) (b₀ : U) (p : ℤ)
    (W : Set ℂ) (hWo : IsOpen W) (D : Set B) (hDo : IsOpen D)
    (hDU : D ⊆ U) (hDchart : D ⊆ d1_chartDomain V U hU b₀ p 1)
    (σ : ℂ → V.L.cFiber b₀) (hσ : d1_IsHolomorphicOn ℂ σ W)
    (f : ℂ → B) (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω f W)
    (R : B → ℂ) (hR : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω R D)
    (hfD : Set.MapsTo f W D) (hRW : Set.MapsTo R D W)
    (hRf : ∀ z ∈ W, R (f z) = z)
    (hσF : ∀ z ∈ W, σ z ∈ d1_periodMap V U hU b₀ (f z) p)
    (b : ℂ) (hb : b ∈ W) (v : ℂ) :
    d1_flatDeriv ℂ σ b v ∈ d1_periodMap V U hU b₀ (f b) (p - 1) := by
  let P := fun y ↦ d1_graphProjection V.weight (d1_refFiltration V b₀)
    (d1_periodMap V U hU b₀ y) p
  let F := fun y ↦ P y (σ (R y))
  have hcomp : d1_IsHolomorphicOn E (σ ∘ R) D := hσ.comp hR hRW
  have hF : d1_IsHolomorphicOn E F D :=
    boundary_graphProjection_action_holomorphic V U hU hUo b₀ p D hDchart (σ ∘ R) hcomp
  have hc : ∀ y ∈ D, IsCompl (d1_periodMap V U hU b₀ y p)
      ((d1_refFiltration V b₀ (V.weight - p + 1)).map (HodgeBlocks.sigmaQ _)) := by
    intro y hy
    simpa only [Fin.val_zero, Int.ofNat_zero, add_zero] using
      (interior_subset (hDchart hy)).2 (0 : Fin 1)
  have hmem : ∀ y ∈ D, F y ∈ d1_periodMap V U hU b₀ y p := by
    intro y hy
    simp only [F, P, d1_graphProjection, hc y hy, ↓reduceDIte, LinearMap.comp_apply]
    exact Subtype.prop _
  have heq : ∀ z ∈ W, F (f z) = σ z := by
    intro z hz
    simp only [F, P, hRf z hz, d1_graphProjection, hc _ (hfD hz), ↓reduceDIte]
    exact Submodule.projection_apply_of_mem_left (hc _ (hfD hz)) (hσF z hz)
  have hev : σ =ᶠ[𝓝 b] (F ∘ f) := by
    filter_upwards [hWo.mem_nhds hb] with z hz
    exact (heq z hz).symm
  have hd := boundary_flatDeriv_curve_comp σ F f b hev
    ((hF.contMDiffAt (hDo.mem_nhds (hfD hb))).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hWo.mem_nhds hb)).mdifferentiableAt (by simp)) v
  rw [hd]
  exact d1_periodMap_horizontal V U hU hUo b₀ D hDo hDU p F hF hmem
    (f b) (hfD hb) _

#print axioms boundary_periodMap_curve_derivative
end HodgeLean.Foundations.Program
