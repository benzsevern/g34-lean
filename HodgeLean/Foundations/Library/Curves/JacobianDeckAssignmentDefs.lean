module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.JacobianDeck

/-! # Algebraic inverse deck assignment from period realization -/

@[expose] public section

noncomputable section
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations

/-- Choose the algebraization of the inverse deck period map on the projective
Jacobian, indexed by the original deck labels.
Source: `curveJacobian_algebraic_deck` via `g32x_exists_end_of_filtration`. -/
def curveJacobianAlgebraicDeck
    {G : Type} [Group G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x)) :
    G → AbelianEnd (curveJacobian C).X :=
  fun g => Classical.choose (curveJacobian_algebraic_deck C ha g)

example
    {G : Type} [Group G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x)) (g : G) :
    curveJacobianAlgebraicDeck C ha g =
      Classical.choose (curveJacobian_algebraic_deck C ha g) :=
  rfl

end HodgeLean.Foundations
