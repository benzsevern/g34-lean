module

public import HodgeLean.Foundations.Library.ChernWhitney.ZeroSection
public import HodgeLean.Foundations.Library.BundleResolution.ChernDefs
public import HodgeLean.Foundations.Library.BundleThom.RankFiniteCoverCoclassDetectionHelpers

@[expose] public section

/-! # Thom transport from geometric chart squares

The chart squares and their normal coordinate maps determine the supported
pullback. No characteristic-class equality is required as input.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular Bundle
open HodgeLean.Foundations.BundleThom HodgeLean.Foundations.BundleResolution
namespace HodgeLean.Foundations.Library.ChernWhitney

variable {B C : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
variable [TopologicalSpace C] [CompactSpace C] [T2Space C]
variable {k : ℕ} (E : I1ComplexBundle B k) (F : I1ComplexBundle C k)

/-- The selected Thom class has the defining normalization on each linear chart.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6, Thom class. -/
theorem bundleThom_chart
    (e : Trivialization (Fin k → ℂ) (TotalSpace.proj : TotalSpace (Fin k → ℂ) E.fibre → B))
    [he : e.IsLinear ℂ] :
    relativeCohomologyMap ℚ (2 * k) (i1_chartInclusion k E.fibre e)
      (i1_bundleThom k E.fibre) = i1_chartOrientation k E.fibre e :=
  Classical.choose_spec (i1_bundleThom_exists_unique k E.fibre).exists e he

/-- A map respecting complex normal coordinates on a finite chart cover preserves
Thom normalization. The hypotheses describe maps of pairs, rather than classes.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6, Thom naturality. -/
theorem bundleThom_pullback_of_chart_squares {ι : Type} (hk : 0 < k)
    (f : TopPair.ofSubset (X := i1_totalSpace k E.fibre) (i1_zeroSupport k E.fibre)ᶜ ⟶
      TopPair.ofSubset (X := i1_totalSpace k F.fibre) (i1_zeroSupport k F.fibre)ᶜ)
    (e : ι → Trivialization (Fin k → ℂ)
      (TotalSpace.proj : TotalSpace (Fin k → ℂ) E.fibre → B))
    (d : ι → Trivialization (Fin k → ℂ)
      (TotalSpace.proj : TotalSpace (Fin k → ℂ) F.fibre → C))
    [∀ i, (e i).IsLinear ℂ] [∀ i, (d i).IsLinear ℂ]
    (s : Finset ι) (hs : s.Nonempty)
    (hcover : ∀ z : TotalSpace (Fin k → ℂ) E.fibre, ∃ i ∈ s, z ∈ (e i).source)
    (a : ∀ i, i1_chartPair k E.fibre (e i) ⟶ i1_chartPair k F.fibre (d i))
    (hsquare : ∀ i ∈ s,
      i1_chartInclusion k E.fibre (e i) ≫ f = a i ≫ i1_chartInclusion k F.fibre (d i))
    (hnormal : ∀ i ∈ s,
      a i ≫ i1_chartNormal k F.fibre (d i) = i1_chartNormal k E.fibre (e i)) :
    relativeCohomologyMap ℚ (2 * k) f (i1_bundleThom k F.fibre) =
      i1_bundleThom k E.fibre := by
  apply i1_rankFiniteCoverCoclass_ext k hk E.fibre e s hs hcover
  intro i hi
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hsquare i hi,
    relativeCohomologyMap_comp, LinearMap.comp_apply, bundleThom_chart,
    bundleThom_chart]
  unfold i1_chartOrientation
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hnormal i hi]

end HodgeLean.Foundations.Library.ChernWhitney
