module

public import HodgeLean.Foundations.Library.ChernWhitney.PullbackCharts

@[expose] public section

/-! # Naturality of the selected Thom and Euler classes

These comparisons use the canonical pullback bundle and its actual zero section.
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
variable {k : ℕ} (F : I1ComplexBundle C k) (g : C(B, C))

/-- The canonical pullback of a positive-rank complex bundle preserves its
selected rational Thom class.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6, Thom naturality. -/
theorem bundleThom_pullback_of_pos (hk : 0 < k) :
    relativeCohomologyMap ℚ (2 * k) (pullbackPairMap F g) (i1_bundleThom k F.fibre) =
      i1_bundleThom k (pullbackBundle F g).fibre := by
  classical
  let E := pullbackBundle F g
  cases isEmpty_or_nonempty B with
  | inl hB =>
    letI := hB
    letI : IsEmpty (TotalSpace (Fin k → ℂ) E.fibre) := ⟨fun z => isEmptyElim z.proj⟩
    letI : IsEmpty (TopPair.ofSubset (X := i1_totalSpace k E.fibre)
        (i1_zeroSupport k E.fibre)ᶜ).fst := by
      change IsEmpty (TotalSpace (Fin k → ℂ) E.fibre)
      infer_instance
    letI := i1_relativeCohomology_subsingleton_of_isEmpty
      (TopPair.ofSubset (X := i1_totalSpace k E.fibre) (i1_zeroSupport k E.fibre)ᶜ) (2 * k)
    exact Subsingleton.elim _ _
  | inr hB =>
    letI := hB
    obtain ⟨s, hcover⟩ := i1_bundle_finite_chartSource_cover k E.fibre
    have hs : s.Nonempty := by
      obtain ⟨b, hb, _⟩ := hcover (zeroSection (Fin k → ℂ) E.fibre (Classical.arbitrary B))
      exact ⟨b, hb⟩
    let d := fun b : B => trivializationAt (Fin k → ℂ) F.fibre (g b)
    let e := fun b : B => (d b).pullback g
    apply bundleThom_pullback_of_chart_squares E F hk (pullbackPairMap F g)
      e d s hs hcover (fun b => pullbackChartMap F g (d b))
    · intro b _
      exact pullbackChartMap_square F g (d b)
    · intro b _
      exact pullbackChartMap_normal F g (d b)

/-- The rational Euler class of the actual pullback bundle is the pullback of
its rational Euler class.
Source: Milnor–Stasheff, Characteristic Classes, §9. -/
theorem bundleEuler_pullback_of_pos (hk : 0 < k) :
    i1_bundleEuler k (pullbackBundle F g).fibre =
      cohomologyMap ℚ (2 * k) (TopCat.ofHom g) (i1_bundleEuler k F.fibre) := by
  exact bundleEuler_of_supported_pullback k (pullbackBundle F g).fibre
    (pullbackPairMap F g) (TopCat.ofHom g) (TopCat.ofHom (i1_zeroSection k F.fibre))
    (i1_bundleThom k F.fibre) rfl (bundleThom_pullback_of_pos F g hk)

/-- Pullback preserves the selected rational Thom class in every rank.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6, Thom naturality. -/
theorem bundleThom_pullback :
    relativeCohomologyMap ℚ (2 * k) (pullbackPairMap F g) (i1_bundleThom k F.fibre) =
      i1_bundleThom k (pullbackBundle F g).fibre := by
  by_cases hk : k = 0
  · subst k
    apply i1_zeroRankClass_ext (pullbackBundle F g).fibre
    intro b
    let d := trivializationAt (Fin 0 → ℂ) F.fibre (g b)
    change relativeCohomologyMap ℚ 0
      (i1_chartInclusion 0 (pullbackBundle F g).fibre (d.pullback g))
        (relativeCohomologyMap ℚ 0 (pullbackPairMap F g) (i1_bundleThom 0 F.fibre)) =
      relativeCohomologyMap ℚ 0
        (i1_chartInclusion 0 (pullbackBundle F g).fibre (d.pullback g))
          (i1_bundleThom 0 (pullbackBundle F g).fibre)
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp,
      pullbackChartMap_square, relativeCohomologyMap_comp, LinearMap.comp_apply,
      bundleThom_chart F d, bundleThom_chart (pullbackBundle F g) (d.pullback g)]
    unfold i1_chartOrientation
    rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, pullbackChartMap_normal]
  · exact bundleThom_pullback_of_pos F g (Nat.pos_of_ne_zero hk)

/-- The rational Euler operation is natural under actual bundle pullbacks,
including rank zero.
Source: Milnor–Stasheff, Characteristic Classes, §9. -/
theorem bundleEuler_pullback :
    i1_bundleEuler k (pullbackBundle F g).fibre =
      cohomologyMap ℚ (2 * k) (TopCat.ofHom g) (i1_bundleEuler k F.fibre) := by
  exact bundleEuler_of_supported_pullback k (pullbackBundle F g).fibre
    (pullbackPairMap F g) (TopCat.ofHom g) (TopCat.ofHom (i1_zeroSection k F.fibre))
    (i1_bundleThom k F.fibre) rfl (bundleThom_pullback F g)

end HodgeLean.Foundations.Library.ChernWhitney
