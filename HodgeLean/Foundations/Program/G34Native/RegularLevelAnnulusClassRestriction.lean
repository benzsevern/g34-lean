module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusInteriorClass
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusCycle
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSeparation
public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCycleSupportMap

@[expose] public section

/-! # Point restrictions of the retained annular relative classes -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- At a level point in the actual annulus, its relative two-chain restricts
to the positive complex generator.
Source: Hatcher, Algebraic Topology, §3.3, local fundamental classes. -/
theorem regularLevel_annulus_class_at_member (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (x : T) (hx : x ∈ b3Unimod_L θ p₀ R.value)
    (hxi : x ∈ range (R.annulus hint i)) :
    let P := TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ
    relativeHomologyMap ℤ 2
      (supportInclusionPairMap (TopCat.of T) (Set.singleton_subset_iff.mpr hx))
      ((((relativeChainFunctor ℤ).obj P).sc 2).moduleCatHomologyClass
        (R.annulusRelativeCycle hint i)) = b6m_surfaceLocalClass ℤ x := by
  intro P
  obtain ⟨⟨n, z⟩, rfl⟩ := hxi
  have hn0 := (regularLevel_annulus_level_iff R hint i (n, z)).mp hx
  have hn : (n : ℝ) ∈ Ioo (-(R.radius / 4)) (R.radius / 4) := by
    rw [hn0]
    constructor <;> linarith [R.radius_pos]
  have hc := regularLevel_annulusSquare_point_cycle R hint i n hn z
  have hmap := relative_two_chain_class_support_map (b3Unimod_L θ p₀ R.value)
    {R.annulus hint i (n, z)} (Set.singleton_subset_iff.mpr hx)
    (singularSquareChain (R.annulusSquare hint i))
    (regularLevel_annulusSquare_relative_cycle R hint i) hc
  exact hmap.trans (regularLevel_annulusSquare_interior_class R hint i n hn z)

end HodgeLean.Foundations.Program.G34Native
