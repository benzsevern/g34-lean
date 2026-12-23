module

public import HodgeLean.Foundations.Program.G34Native.SingularCurveFactor
public import HodgeLean.Foundations.Program.UniversalFamilyCoverDefs
public import HodgeLean.Foundations.Library.Topology.ProperLocalProducts

@[expose] public section

/-! # Topological and analytic families of finite sphere covers -/
noncomputable section
open Filter Set Topology
open CategoryTheory HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Library.Hurwitz
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A locally trivial family with its literal sphere and deck maps.
Source: Harris--Mumford, On the Kodaira dimension of the moduli space of curves,
Invent. Math. 67 (1982), Section 4; Hatcher, Algebraic Topology, Section 1.3. -/
structure TopologicalCoverFamily {B G : Type} [TopologicalSpace B] [Group G]
    {r : ℕ} (cover : B → GaloisCurveCover G r) where
  Total : Type
  [topology : TopologicalSpace Total]
  [hausdorff : T2Space Total]
  projection : Total → B
  continuous_projection : Continuous projection
  fibre : ∀ b, (cover b).C ≃ₜ {x // projection x = b}
  local_product : ∀ b : B, ∃ (U : Set B)
    (e : OpenPartialHomeomorph Total (B × (cover b).C)),
    IsOpen U ∧ b ∈ U ∧ e.source = projection ⁻¹' U ∧
      e.target = U ×ˢ Set.univ ∧ ∀ x ∈ e.source, (e x).1 = projection x
  sphere : Total → OnePoint ℂ
  continuous_sphere : Continuous sphere
  sphere_fibre : ∀ b x, sphere (fibre b x).val = (cover b).map x
  deck : G → Total ≃ₜ Total
  deck_fibre : ∀ g b x, deck g (fibre b x).val = (fibre b (g • x)).val

attribute [instance] TopologicalCoverFamily.topology TopologicalCoverFamily.hausdorff

/-- Compact fibres and whole-neighbourhood products give proper projection.
Source: `Library.isProperMap_of_compact_local_products`. -/
theorem TopologicalCoverFamily.proper {B G : Type} [TopologicalSpace B] [Group G]
    {r : ℕ} {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) :
    IsProperMap T.projection := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨T.continuous_projection, ?_⟩
  intro F b hb
  obtain ⟨U, e, hU, hbU, hs, ht, hp⟩ := T.local_product b
  -- Apply the compact-fibre argument directly at this neighbourhood.
  have hsource : ∀ᶠ x in (F : Filter T.Total), x ∈ e.source := by
    filter_upwards [hb.eventually (hU.mem_nhds hbU)] with x hx
    rwa [hs]
  obtain ⟨v, _, hv⟩ := isCompact_univ.ultrafilter_le_nhds
    (Ultrafilter.map (fun x : T.Total ↦ (e x).2) F) (by simp)
  have hv' : Filter.Tendsto (fun x : T.Total ↦ (e x).2) (F : Filter T.Total) (nhds v) := hv
  have hfirst : Filter.Tendsto (fun x : T.Total ↦ (e x).1) (F : Filter T.Total) (nhds b) :=
    hb.congr' (hsource.mono fun x hx ↦ (hp x hx).symm)
  have he := hfirst.prodMk_nhds hv'
  have htarget : (b, v) ∈ e.target := by rw [ht]; exact ⟨hbU, Set.mem_univ _⟩
  have hinv := (e.continuousAt_symm htarget).tendsto.comp he
  refine ⟨e.symm (b, v), ?_, ?_⟩
  · exact (hp _ (e.map_target htarget)).symm.trans
      (congrArg Prod.fst (e.right_inv htarget))
  · have hid : Filter.Tendsto (id : T.Total → T.Total) (F : Filter T.Total)
        (nhds (e.symm (b, v))) :=
      hinv.congr' (hsource.mono fun x hx ↦ e.left_inv hx)
    simpa only [Filter.Tendsto, Filter.map_id] using hid

/-- An analytic atlas on the same topological family, with relative dimension one.
Source: Harris--Mumford, Section 4; Forster, Lectures on Riemann Surfaces, Sections 5, 8. -/
structure AnalyticCoverFamily {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)}
    {G : Type} [Group G] {r : ℕ} {cover : U → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) where
  [chart : ChartedSpace (Fin (n + 1) → ℂ) T.Total]
  [manifold : IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω T.Total]
  holomorphic : ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
    (fun x ↦ (T.projection x).val)
  submersion : ∀ x, Function.Surjective
    (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (fun x ↦ (T.projection x).val) x)
  fibre_holomorphic : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
    (fun x ↦ (T.fibre b x).val)
  sphere_holomorphic : ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, ℂ) ω T.sphere
  deck_holomorphic : ∀ g, ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ)
    𝓘(ℂ, Fin (n + 1) → ℂ) ω (T.deck g)

end HodgeLean.Foundations.Library.Hurwitz
