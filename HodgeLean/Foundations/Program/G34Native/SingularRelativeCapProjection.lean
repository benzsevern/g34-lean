module

public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCocycleDescent

@[expose] public section

/-! # Absolute caps computed through supported relative cocycles -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- Capping with a relative cocycle after projecting the homology class agrees
with the absolute cap of its ambient pullback, in all degrees.
Source: Hatcher, Algebraic Topology, §3.3, the relative cap construction. -/
theorem singular_relative_cap_absolute_projection
    (R : Type) [CommRing R] (P : TopPair) (p q : ℕ)
    (ψ : RelativeCochain R P p) (hψ : relativeCoboundary R P p ψ = 0) :
    (relativeCapHomologyMap R P p q ψ hψ).comp
        (relativeHomologyProjection R P (p + q)).hom =
      Simplicial.capHomologyMap R p q (relativeCochainToAbsolute R P p ψ)
        (by rw [← relativeCochainToAbsolute_coboundary, hψ, map_zero]) := by
  let π := (HomologicalComplex.shortComplexFunctor (ModuleCat R) (.down ℕ) (p + q)).map
    (relativeChainProjection R P)
  have hφ : Simplicial.coboundary R p (relativeCochainToAbsolute R P p ψ) = 0 := by
    rw [← relativeCochainToAbsolute_coboundary, hψ, map_zero]
  have he : ShortComplex.homologyMap (π ≫ relativeCapShortComplexHom R P p q ψ hψ) =
      ShortComplex.homologyMap
        (Simplicial.capShortComplexHom R p q (relativeCochainToAbsolute R P p ψ) hφ) := by
    apply Simplicial.homologyMap_eq_of_τ₂_eq
    simp only [ShortComplex.comp_τ₂, relativeCapShortComplexHom_τ₂,
      Simplicial.capShortComplexHom_τ₂]
    change (relativeChainProjection R P).f (p + q) ≫ relativeCapHom R P p q ψ =
      ModuleCat.ofHom (relativeCapLift R P p q ψ)
    exact relativeChainProjection_relativeCapHom R P p q ψ
  rw [ShortComplex.homologyMap_comp] at he
  exact congrArg ModuleCat.Hom.hom he

end HodgeLean.Foundations.Program.G34Native
