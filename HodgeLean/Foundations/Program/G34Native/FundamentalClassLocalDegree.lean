module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cSurfaceFundamentalClass
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ComplexNeighborhoodOrientation
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

@[expose] public section

/-! # A fundamental class goes to a fundamental class when the local degree is `+1` at one point

Scope. Claimed: `homologyMap_fundamentalClass_of_localClass`: for a homeomorphism `E : C ≃ₜ D`
of compact connected Riemann surfaces and fundamental classes `wC`, `wD` (each characterized by
its local orientation classes), if the local homology map of `E` at one point `x` carries the
local class at `x` to the local class at `E x`, then the singular `H₂` map of `E` carries `wC` to
`wD`. The route: `wD` generates `H₂(D; ℤ)` (`b6m_absolute_topHomology_generated_by_point_generators`),
so `E_* wC = ε • wD` for some integer `ε`; naturality of the projection to local homology at `x`
and the generator property of the local class at `E x` force `ε = 1`. Not claimed: the local
equation for any particular homeomorphism. -/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- A homeomorphism of compact connected Riemann surfaces whose local homology map at one point
carries the local orientation class to the local orientation class carries a fundamental class to a
fundamental class. Source: Hatcher, Algebraic Topology (2002), §3.3 (Theorem 3.26, the fundamental
class restricts to the local orientation at every point; naturality of `H₂(M) → H₂(M, M - x)`),
citation not checked against the text; `b6m_absolute_topHomology_generated_by_point_generators`,
`b6m_surfaceLocalClass_smul_bijective`. -/
theorem homologyMap_fundamentalClass_of_localClass
    {C D : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [IsManifold 𝓘(ℂ, ℂ) 1 C]
    [TopologicalSpace D] [ChartedSpace ℂ D] [T2Space D] [CompactSpace D]
    [ConnectedSpace D] [IsManifold 𝓘(ℂ, ℂ) 1 D]
    (E : C ≃ₜ D)
    (wC : Homology ℤ (TopCat.of C) 2)
    (hwC : ∀ x : C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC =
      b6m_surfaceLocalClass ℤ x)
    (wD : Homology ℤ (TopCat.of D) 2)
    (hwD : ∀ y : D, (relativeHomologyProjection ℤ (pointComplementPair y) 2).hom wD =
      b6m_surfaceLocalClass ℤ y)
    (x : C)
    (hx : relativeHomologyMap ℤ 2
      (imagePointPairMap (TopCat.ofHom ⟨E, E.continuous⟩) E.injective x)
      (b6m_surfaceLocalClass ℤ x) = b6m_surfaceLocalClass ℤ (E x)) :
    homologyMap ℤ 2 (TopCat.ofHom ⟨E, E.continuous⟩) wC = wD := by
  let f : TopCat.of C ⟶ TopCat.of D := TopCat.ofHom ⟨E, E.continuous⟩
  let F := imagePointPairMap f E.injective x
  have hD := b6m_absolute_topHomology_generated_by_point_generators ℤ (E := ℂ)
      Complex.finrank_real_complex wD (fun y => by
        rw [hwD y]
        exact b6m_surfaceLocalClass_smul_bijective ℤ y)
  obtain ⟨ε, hε⟩ := hD.2 (homologyMap ℤ 2 f wC)
  beta_reduce at hε
  have hn : relativeHomologyMap ℤ 2 F
      ((relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC) =
      (relativeHomologyProjection ℤ (pointComplementPair (E x)) 2).hom
        (homologyMap ℤ 2 f wC) := by
    have h := congrArg (fun g ↦ HomologicalComplex.homologyMap g 2)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) F)
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
    exact ConcreteCategory.congr_hom h wC
  rw [hwC x, hx, ← hε] at hn
  have hs := (relativeHomologyProjection ℤ (pointComplementPair (E x)) 2).hom.map_smul ε wD
  rw [hwD (E x)] at hs
  have h1 : ε = 1 := by
    apply (b6m_surfaceLocalClass_smul_bijective ℤ (E x)).1
    beta_reduce
    exact (hn.trans hs).symm.trans
      ((int_smul_eq_zsmul (ModuleCat.isModule _) (1 : ℤ) _).trans (one_zsmul _)).symm
  rw [← hε, h1]
  exact (int_smul_eq_zsmul (ModuleCat.isModule _) (1 : ℤ) wD).trans (one_zsmul wD)

#print axioms homologyMap_fundamentalClass_of_localClass

end HodgeLean.Foundations.Program.G34Native
