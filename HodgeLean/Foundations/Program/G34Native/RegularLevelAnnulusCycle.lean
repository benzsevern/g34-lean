module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSquare
public import HodgeLean.Foundations.Program.G34Native.SingularSquareRelativeCycle

@[expose] public section

/-! # Actual relative two-cycles of the retained annuli -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The boundary of an actual annular square vanishes in the complement-of-level
relative complex, with the two normal seams cancelling literally.
Source: Hatcher, Algebraic Topology, §2.1, relative fundamental chains. -/
theorem regularLevel_annulusSquare_relative_cycle (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) :
    let P := TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ
    (((relativeChainFunctor ℤ).obj P).sc 2).g.hom
      (((relativeChainProjection ℤ P).f 2).hom
        (singularSquareChain (R.annulusSquare hint i))) = 0 := by
  apply singularSquare_relative_cycle _ _ (regularLevel_annulusSquare_seam R hint i)
  · intro t
    change R.annulus hint i (R.squareNormal 1, _) ∉ _
    rw [regularLevel_annulus_level_iff]
    change -(R.radius / 4) + (R.radius / 2) * (1 : ℝ) ≠ 0
    linarith [R.radius_pos]
  · intro t
    change R.annulus hint i (R.squareNormal 0, _) ∉ _
    rw [regularLevel_annulus_level_iff]
    change -(R.radius / 4) + (R.radius / 2) * (0 : ℝ) ≠ 0
    linarith [R.radius_pos]

/-- The specified annulus contributes its two actual triangles to the relative
cycle group. -/
def RegularLevelComponents.annulusRelativeCycle (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) :
    LinearMap.ker (((relativeChainFunctor ℤ).obj
      (TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ)).sc 2).g.hom :=
  ⟨((relativeChainProjection ℤ
      (TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ)).f 2).hom
      (singularSquareChain (R.annulusSquare hint i)),
    regularLevel_annulusSquare_relative_cycle R hint i⟩

end HodgeLean.Foundations.Program.G34Native
