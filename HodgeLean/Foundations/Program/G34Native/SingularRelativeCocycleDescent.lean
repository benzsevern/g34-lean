module

public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCochainDescent

@[expose] public section

/-! # Supported cocycles on the actual relative singular complex -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- A supported ambient cocycle descends to an actual relative cocycle with
exactly its original ambient cochain on pullback.
Source: Hatcher, Algebraic Topology, §3.1, relative singular cohomology. -/
theorem singular_relative_cocycle_of_vanishing
    (R : Type) [CommRing R] (P : TopPair) (n : ℕ)
    (φ : Simplicial.Cochain R (TopCat.toSSet.obj P.fst) n)
    (hφ : Simplicial.coboundary R n φ = 0)
    (hA : φ.comp (((chainPairFunctor R).obj P).hom.f n).hom = 0) :
    ∃ ψ : RelativeCocycle R P n, relativeCochainToAbsolute R P n ψ.1 = φ := by
  obtain ⟨ψ, hψ⟩ := singular_relative_cochain_of_vanishing R P n φ hA
  refine ⟨⟨ψ, ?_⟩, hψ⟩
  change relativeCoboundary R P n ψ = 0
  apply singular_relative_cochain_pullback_injective R P (n + 1)
  rw [relativeCochainToAbsolute_coboundary, hψ, hφ, map_zero]

end HodgeLean.Foundations.Program.G34Native
