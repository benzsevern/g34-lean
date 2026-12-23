module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.JacobianDeckAssignmentDefs

/-! # Proof target for the algebraic deck assignment -/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace HodgeLean.Foundations

theorem curveJacobian_algebraicDeck_pullback_aux
    {G : Type} [Group G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x)) :
    ∀ g : G, homPullback (curveJacobianAlgebraicDeck C ha g).hom 1 =
      curveJacobianRepresentation C ha g := by
  intro g
  exact Classical.choose_spec (curveJacobian_algebraic_deck C ha g)

/-- The prescribed inverse deck action on rational H¹ determines the chosen algebraic
endomorphism uniquely.
Source: `curveJacobian_algebraicDeck_pullback_aux` and `spec_abelianEndAction_injective`. -/
theorem curveJacobian_algebraicDeck_existsUnique
    {G : Type} [Group G]
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [MulAction G C]
    (ha : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C => g • x)) (g : G) :
    ∃! f : AbelianEnd (curveJacobian C).X,
      homPullback f.hom 1 = curveJacobianRepresentation C ha g := by
  letI : IsCommMonObj (curveJacobian C).X := (curveJacobian C).commutative
  letI : IsIntegral (curveJacobian C).X.left := (curveJacobian C).integral
  letI : Smooth (curveJacobian C).X.hom := (curveJacobian C).smooth
  letI : IsProjective (curveJacobian C).X.hom := (curveJacobian C).projective
  have hdeck := curveJacobian_algebraicDeck_pullback_aux C ha g
  refine ⟨curveJacobianAlgebraicDeck C ha g, hdeck, ?_⟩
  intro f hf
  exact spec_abelianEndAction_injective (curveJacobian C).X (hf.trans hdeck.symm)

#print axioms curveJacobian_algebraicDeck_pullback_aux
#print axioms curveJacobian_algebraicDeck_existsUnique

end HodgeLean.Foundations
