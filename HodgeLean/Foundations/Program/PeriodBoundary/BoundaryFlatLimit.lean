module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryCommonFrames

@[expose] public section

/-!
# Flat automorphisms preserve the common limit

This uses invariant subspaces directly, without requiring an extended frame
in which the flat action already has constant coefficients.
-/

noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

variable {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- Mapping converging Grassmannian frames by a fixed linear equivalence
commutes with the limit.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5;
Schmid, Invent. Math. 22 (1973), (4.12). -/
theorem boundary_subspaceTendsto_map {G : X → Submodule ℂ H} {l : Filter X}
    {F : Submodule ℂ H} (h : e1_SubspaceTendsto G l F) (e : H ≃ₗ[ℂ] H) :
    e1_SubspaceTendsto (fun x ↦ (G x).map e.toLinearMap) l (F.map e.toLinearMap) := by
  obtain ⟨r, σ, τ, hli, hspan, hev, ht⟩ := h
  have hmap : ∀ v : Fin r → H,
      Submodule.span ℂ (Set.range fun i ↦ e (v i)) =
        (Submodule.span ℂ (Set.range v)).map e.toLinearMap := by
    intro v
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨r, fun i x ↦ e (σ i x), fun i ↦ e (τ i),
    hli.map' e.toLinearMap (LinearEquiv.ker e), ?_, ?_, ?_⟩
  · rw [hmap, hspan]
  · filter_upwards [hev] with x hx
    rw [hmap, hx]
  · intro i
    let L := (d1_coord H).toLinearMap ∘ₗ e.toLinearMap ∘ₗ (d1_coord H).symm.toLinearMap
    have hc : Continuous L := LinearMap.continuous_of_finiteDimensional L
    simpa only [L, Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hc.continuousAt.tendsto.comp (ht i)

/-- B2: eventual flat invariance passes to the common limit. Applied to
nonzero elements of K this retains the K-action on the whole rational
complexification, before either embedding summand is selected.
Source: Schmid, Invent. Math. 22 (1973), (4.12); uniqueness of the
Grassmannian limit. -/
theorem boundary_limit_flat_invariant {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot]
    {F : Submodule ℂ H} (h : e1_SubspaceTendsto G l F) (e : H ≃ₗ[ℂ] H)
    (he : ∀ᶠ x in l, (G x).map e.toLinearMap = G x) : F.map e.toLinearMap = F := by
  apply e1_subspaceTendsto_unique _ h
  obtain ⟨r, σ, τ, hli, hspan, hev, ht⟩ := boundary_subspaceTendsto_map h e
  exact ⟨r, σ, τ, hli, hspan, (hev.and he).mono fun x hx ↦ hx.1.trans hx.2, ht⟩

end HodgeLean.Foundations.Program
