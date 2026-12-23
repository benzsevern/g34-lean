module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

/-! # Cauchy limits from eventually uniform interior approximations -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

/-- A map admitting convergent approximations with eventually uniform
errors tending to zero maps its source filter to a Cauchy filter.
Source: Bourbaki, General Topology, ch. II, §3, Cauchy criterion;
the triangle inequality. -/
theorem boundary_cauchy_map_of_approximations {X E : Type*} [PseudoMetricSpace E]
    (F : Filter X) [F.NeBot] (f : X → E) (g : ℕ → X → E) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ m, ∃ y : E, Tendsto (g m) F (𝓝 y))
    (happrox : ∀ᶠ m : ℕ in atTop, ∀ᶠ x in F, dist (f x) (g m x) ≤ e m) :
    Cauchy (map f F) := by
  apply Metric.cauchy_iff.mpr
  refine ⟨by infer_instance, ?_⟩
  intro ε hε
  have herr : ∀ᶠ m : ℕ in atTop, e m < ε / 8 :=
    he.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm, hem⟩ := (happrox.and herr).exists
  obtain ⟨y, hy⟩ := hg m
  have hnear : ∀ᶠ x in F, dist (g m x) y < ε / 8 :=
    hy.eventually (Metric.ball_mem_nhds y (by linarith))
  let A := {x : X | dist (f x) (g m x) ≤ e m ∧ dist (g m x) y < ε / 8}
  refine ⟨f '' A, ?_, ?_⟩
  · change f ⁻¹' (f '' A) ∈ F
    filter_upwards [hm, hnear] with x hx hn
    exact ⟨x, ⟨hx, hn⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    have h1 := dist_triangle (f x) (g m x) (f z)
    have h2 := dist_triangle (g m x) y (f z)
    have h3 := dist_triangle y (g m z) (f z)
    rw [dist_comm y (g m z), dist_comm (g m z) (f z)] at h3
    dsimp only [A, Set.mem_setOf_eq] at hx hz
    linarith [hx.1, hx.2, hz.1, hz.2]

#print axioms boundary_cauchy_map_of_approximations

/-- Cauchy behavior on a subset transfers literally between its subtype
filter and the ambient filter restricted to that subset.
Source: Mathlib `Filter.subtype_coe_map_comap` and `Filter.map_map`. -/
theorem boundary_cauchy_map_subtype {X E : Type*} [UniformSpace E]
    (I : Set X) (F : Filter X) (f : X → E) (g : I → E)
    (heq : ∀ u : I, f u.val = g u)
    (hc : Cauchy (map g (comap Subtype.val F))) :
    Cauchy (map f (F ⊓ 𝓟 I)) := by
  rw [← subtype_coe_map_comap I F, Filter.map_map]
  have hfg : f ∘ (Subtype.val : I → X) = g := funext heq
  rw [hfg]
  exact hc

#print axioms boundary_cauchy_map_subtype

end HodgeLean.Foundations.Program
