module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryExtensionRanks
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section


/-! # Flag limits from Cauchy reference projections -/
noncomputable section
open Topology Filter
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]

/-- Pointwise Cauchy reference projections of a compact-dual-valued map
have a common flag limit in that same compact dual. Compactness supplies
one simultaneous cluster flag, and Cauchy projections make it a limit.
Source: Bourbaki, General Topology, ch. II, §3, Cauchy filters and compact
sets; Griffiths--Harris, ch. 1, §5, the compact flag manifold. -/
theorem boundary_flag_limit_of_projection_cauchy
    (w : ℤ) (Q : LinearMap.BilinForm ℚ H) (ranks : ℤ → ℕ)
    {X : Type*} (F : Filter X) [F.NeBot] (Φ : X → d1b_Flag H)
    (hΦ : ∀ᶠ x in F, Φ x ∈ d1b_CompactDual w Q ranks)
    (hc : ∀ p : ℤ, Cauchy (Filter.map (fun x ↦ d1b_proj (Φ x p)) F)) :
    ∃ G ∈ d1b_CompactDual w Q ranks, Tendsto Φ F (𝓝 G) := by
  have htarget : Filter.map Φ F ≤ 𝓟 (d1b_CompactDual w Q ranks) :=
    Filter.le_principal_iff.mpr hΦ
  obtain ⟨G, hG, hcluster⟩ := (d1b_isCompact_compactDual w Q ranks).exists_mapClusterPt htarget
  refine ⟨G, hG, ?_⟩
  apply (Topology.IsInducing.induced (d1b_flagEmbedding H)).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro p
  have hcont : Continuous (fun G : d1b_Flag H ↦ d1b_proj (G p)) :=
    PeriodDomainGeometryGeo_continuous_proj p
  have hclusterp := MapClusterPt.continuousAt_comp hcont.continuousAt hcluster
  exact le_nhds_of_cauchy_adhp (hc p) hclusterp

#print axioms boundary_flag_limit_of_projection_cauchy

/-- Cauchy reference projections at every point of a larger domain give
a continuous extension of a continuous compact-dual-valued map from a
dense domain. No analytic extension assertion is an input here.
Source: Bourbaki, General Topology, ch. II, §3; Mathlib
`continuousOn_extendFrom`, applied to the original flag topology. -/
theorem boundary_flag_extension_of_projection_cauchy
    (w : ℤ) (Q : LinearMap.BilinForm ℚ H) (ranks : ℤ → ℕ)
    {X : Type*} [TopologicalSpace X] {I S : Set X}
    (hd : S ⊆ closure I) (Φ : X → d1b_Flag H) (hcont : ContinuousOn Φ I)
    (hΦ : Set.MapsTo Φ I (d1b_CompactDual w Q ranks))
    (hc : ∀ x ∈ S, ∀ p : ℤ, Cauchy (Filter.map
      (fun y ↦ d1b_proj (Φ y p)) (𝓝[I] x))) :
    ∃ Ψ : X → d1b_Flag H, ContinuousOn Ψ S ∧ Set.EqOn Ψ Φ I := by
  letI : T2Space (d1b_Flag H) := boundary_flag_t2Space
  letI : RegularSpace (d1b_Flag H) :=
    (Topology.IsInducing.induced (d1b_flagEmbedding H)).regularSpace
  have hlim : ∀ x ∈ S, ∃ G, Tendsto Φ (𝓝[I] x) (𝓝 G) := by
    intro x hx
    letI : (𝓝[I] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd hx)
    have hmem : ∀ᶠ y in 𝓝[I] x, Φ y ∈ d1b_CompactDual w Q ranks := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hΦ hy
    obtain ⟨G, _, hG⟩ := boundary_flag_limit_of_projection_cauchy w Q ranks
      (𝓝[I] x) Φ hmem (hc x hx)
    exact ⟨G, hG⟩
  refine ⟨extendFrom I Φ, continuousOn_extendFrom hd hlim, ?_⟩
  exact extendFrom_extends hcont

#print axioms boundary_flag_extension_of_projection_cauchy
end HodgeLean.Foundations.Program
