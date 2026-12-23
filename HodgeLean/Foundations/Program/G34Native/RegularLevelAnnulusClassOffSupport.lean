module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusCycle
public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCycleSupportMap

@[expose] public section

/-! # Annular class restrictions vanish off their actual images -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- An annulus contributes zero at any level point outside its actual image.
Source: Hatcher, Algebraic Topology, §§2.1, 3.3, support of relative classes. -/
theorem regularLevel_annulus_class_off_image
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (x : T) (hx : x ∈ b3Unimod_L θ p₀ R.value)
    (hxi : x ∉ range (R.annulus hint i)) :
    let P := TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ
    relativeHomologyMap ℤ 2
      (supportInclusionPairMap (TopCat.of T) (Set.singleton_subset_iff.mpr hx))
      ((((relativeChainFunctor ℤ).obj P).sc 2).moduleCatHomologyClass
        (R.annulusRelativeCycle hint i)) = 0 := by
  intro P
  let Q := pointComplementPair x
  have hz : ((relativeChainProjection ℤ Q).f 2).hom
      (singularSquareChain (R.annulusSquare hint i)) = 0 := by
    apply singularSquare_relative_projection_zero _ ({x}ᶜ : Set T)
    intro a he
    apply hxi
    exact ⟨(R.squareNormal a.1, ((a.2 : ℝ) : UnitAddCircle)), he⟩
  have hc : (((relativeChainFunctor ℤ).obj Q).sc 2).g.hom
      (((relativeChainProjection ℤ Q).f 2).hom
        (singularSquareChain (R.annulusSquare hint i))) = 0 := by
    rw [hz, map_zero]
  have hmap := relative_two_chain_class_support_map (b3Unimod_L θ p₀ R.value)
    {x} (Set.singleton_subset_iff.mpr hx)
    (singularSquareChain (R.annulusSquare hint i))
    (regularLevel_annulusSquare_relative_cycle R hint i) hc
  refine hmap.trans ?_
  have he : (⟨((relativeChainProjection ℤ Q).f 2).hom
      (singularSquareChain (R.annulusSquare hint i)), hc⟩ :
      LinearMap.ker (((relativeChainFunctor ℤ).obj Q).sc 2).g.hom) = 0 :=
    Subtype.ext hz
  rw [he, map_zero]

end HodgeLean.Foundations.Program.G34Native
