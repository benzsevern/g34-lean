module

public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveWindingSupport
public import HodgeLean.Foundations.Program.G34Native.RegularLevelLoops
public import HodgeLean.Foundations.Program.G34Native.SingularDualLocalNormalization
public import HodgeLean.Foundations.Program.G34Native.RegularLevelEmptyCap
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSeparation
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusValue
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusFlat
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusSlices
public import HodgeLean.Foundations.Program.G34Native.RegularLevelRelativeWinding
public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCapProjection
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusCapClass
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusLocalClass

@[expose] public section

/-! # The oriented cap class of an actual regular circle fibre -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Capping a pointwise normalized surface class with the winding cocycle
of its real primitive gives the negative sum of its retained vertical level
components. The sign uses their normalization `θ(Γ') = -i`.
Source: Hatcher, Algebraic Topology, §3.3, Theorem 3.30 and the local cap
calculation; Bott–Tu, Differential Forms in Algebraic Topology, §§5–6. -/
theorem regularLevel_winding_cap_aux
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (R : RegularLevelComponents θ p₀)
    (w : Homology ℤ (TopCat.of T) 2)
    (hw : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) :
    Simplicial.capHomologyMap ℤ 1 1
        (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1
        (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).2 w =
      -∑ i, b6m_loopClass T (R.loop i) := by
  classical
  by_cases hcount : R.count = 0
  · let κ := circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value
    have hk : κ = 0 := Subtype.ext (regularLevel_winding_zero_of_count_zero R hint hcount)
    change Simplicial.capCocycleHomologyLinear ℤ 1 1 κ w = _
    rw [hk, map_zero, LinearMap.zero_apply]
    haveI : IsEmpty (Fin R.count) := by rw [hcount]; infer_instance
    simp
  · let P := TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ
    obtain ⟨ψ, hψ⟩ := regularLevel_relative_winding_cocycle R hint
    have hψ' : relativeCochainToAbsolute ℤ P 1 ψ.1 =
        (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1 := hψ
    have he : relativeCapHomologyMap ℤ P 1 1 ψ.1 ψ.2
          ((relativeHomologyProjection ℤ P 2).hom w) =
        Simplicial.capHomologyMap ℤ 1 1
          (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1
          (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).2 w := by
      have hφ : Simplicial.coboundary ℤ 1 (relativeCochainToAbsolute ℤ P 1 ψ.1) = 0 := by
        rw [← relativeCochainToAbsolute_coboundary, ψ.2, map_zero]
      have hκ : (⟨relativeCochainToAbsolute ℤ P 1 ψ.1, hφ⟩ :
          Simplicial.Cocycle ℤ (TopCat.toSSet.obj (TopCat.of T)) 1) =
          circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value :=
        Subtype.ext hψ'
      have hp := LinearMap.congr_fun
        (singular_relative_cap_absolute_projection ℤ P 1 1 ψ.1 ψ.2) w
      change relativeCapHomologyMap ℤ P 1 1 ψ.1 ψ.2
          ((relativeHomologyProjection ℤ P 2).hom w) =
        Simplicial.capCocycleHomologyLinear ℤ 1 1
          ⟨relativeCochainToAbsolute ℤ P 1 ψ.1, hφ⟩ w at hp
      rw [hκ] at hp
      exact hp
    rw [← he]
    rw [regularLevel_annulus_relative_class R hint w hw, map_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact regularLevel_annulus_cap_class R hint ψ hψ i

end HodgeLean.Foundations.Program.G34Native
