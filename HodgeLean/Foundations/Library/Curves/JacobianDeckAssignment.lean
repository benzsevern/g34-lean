module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignmentProofs

/-! As an implication from holomorphicity of the deck action, the selected algebraic
endomorphism acts on rational `H¹` by inverse deck precomposition. -/

@[expose] public section

noncomputable section
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations

/-- The chosen algebraic assignment acts by the existing inverse deck
representation on rational H¹.
Source: `curveJacobian_algebraic_deck` and `Classical.choose_spec`. -/
theorem curveJacobian_algebraicDeck_pullback
    {G : Type} [Group G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x)) :
    ∀ g : G, homPullback (curveJacobianAlgebraicDeck C ha g).hom 1 =
      curveJacobianRepresentation C ha g :=
  curveJacobian_algebraicDeck_pullback_aux C ha

example
    {G : Type} [Group G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x)) :
    ∀ g : G, homPullback (curveJacobianAlgebraicDeck C ha g).hom 1 =
      curveJacobianRepresentation C ha g :=
  curveJacobian_algebraicDeck_pullback C ha

#print axioms curveJacobian_algebraicDeck_pullback

end HodgeLean.Foundations
