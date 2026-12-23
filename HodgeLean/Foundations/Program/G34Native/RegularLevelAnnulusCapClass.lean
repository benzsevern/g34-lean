module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusCapChain
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusCycle
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSlices
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cGeneration

@[expose] public section

/-! # Integral classes of the actual annular winding caps -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The relative cap of each actual two-triangle annular cycle is the negative
of its retained vertical loop class.
Source: Hatcher, Algebraic Topology, §3.3, the local cap formula. -/
theorem regularLevel_annulus_cap_class (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (ψ : RelativeCocycle ℤ
      (TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ) 1)
    (hψ : relativeCochainToAbsolute ℤ _ 1 ψ.1 =
      (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1)
    (i : Fin R.count) :
    relativeCapHomologyMap ℤ _ 1 1 ψ.1 ψ.2
      ((((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ)).sc 2).moduleCatHomologyClass (R.annulusRelativeCycle hint i)) =
      -b6m_loopClass T (R.loop i) := by
  let P := TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ
  let F := relativeCapShortComplexHom ℤ P 1 1 ψ.1 ψ.2
  let d := ShortComplex.moduleCatCycleMap F (R.annulusRelativeCycle hint i)
  have hd : d.1 = Simplicial.chainOfSimplex ℤ
      (b3Rest2_pathSimplex (singularSquareRightReverse (R.annulusSquare hint i))) := by
    change relativeCap ℤ P 1 1 ψ.1
      (((relativeChainProjection ℤ P).f 2).hom
        (singularSquareChain (R.annulusSquare hint i))) = _
    rw [relativeCap_projection_apply]
    change Simplicial.cap ℤ 1 1 (relativeCochainToAbsolute ℤ P 1 ψ.1) _ = _
    rw [hψ]
    exact regularLevel_annulusSquare_cap R hint i
  have hn := ShortComplex.moduleCatHomologyClass_naturality F
    (R.annulusRelativeCycle hint i)
  change relativeCapHomologyMap ℤ P 1 1 ψ.1 ψ.2 _ =
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass d at hn
  rw [hn]
  let x : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) := R.squareNormal 1
  let p := R.annulusCircle hint i x
  have he : singularSquareRightReverse (R.annulusSquare hint i) =
      b3Rest2_restr (simplexPath (loopSimplex p)) 1 0 := by
    ext t
    change R.annulus hint i (R.squareNormal 1, ((unitInterval.symm t : ℝ) : UnitAddCircle)) = _
    rw [spec_simplexPath_loopSimplex_aux]
    change R.annulus hint i (R.squareNormal 1,
        ((unitInterval.symm t : ℝ) : UnitAddCircle)) =
      R.annulus hint i (R.squareNormal 1,
        ((b3Rest2_affI 1 0 t : ℝ) : UnitAddCircle))
    have ht : unitInterval.symm t = b3Rest2_affI 1 0 t := by
      apply Subtype.ext
      simp [b3Rest2_affI, unitInterval.coe_symm_eq, sub_eq_add_neg]
    rw [ht]
  obtain ⟨j, hj, hjc⟩ := b6m_homology_chain_embedding T
  have hs := regularLevel_annulusCircle_class R hint i x
  rw [← hs]
  apply hj
  rw [map_neg, hjc, hjc, hd]
  change b6m_pathChain (singularSquareRightReverse (R.annulusSquare hint i)) =
    -b6m_chainQuotientMap _ (loopCycle ℤ p).1
  rw [he, b6m_pathChain_reverse]
  change -b6m_chainQuotientMap _ (Simplicial.chainOfSimplex ℤ
    (b3Rest2_pathSimplex (simplexPath (loopSimplex p)))) =
    -b6m_chainQuotientMap _ (Simplicial.chainOfSimplex ℤ (loopSimplex p))
  exact congrArg (fun σ ↦ -b6m_chainQuotientMap _ (Simplicial.chainOfSimplex ℤ σ))
    (b3Rest2_pathSimplex_simplexPath (loopSimplex p))

end HodgeLean.Foundations.Program.G34Native
