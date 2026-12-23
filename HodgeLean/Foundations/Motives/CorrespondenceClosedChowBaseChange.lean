module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatPrincipal
public import HodgeLean.Foundations.Motives.CorrespondenceClosedBaseChange

@[expose] public section

/-! # Closed-immersion base change on the total Chow quotient
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The literal flat/push square commutes on the total quotient when the proper map is a closed immersion.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem chow_closed_flat_base_change
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    [IsIntegral Y'.left] [Smooth Y'.hom] [IsProjective Y'.hom]
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsClosedImmersion f.left] [Flat g.left]
    (hsq : IsPullback g' f' f g) (a : a3i_ChowTotal X.left) :
    flat Y' Y g (push X Y f a) = push X' Y' f' (flat X' X g' a) := by
  have hs : IsPullback g'.left f'.left f.left g.left := hsq.map (Over.forget (Spec ↧ℂ))
  haveI : IsClosedImmersion f'.left := MorphismProperty.of_isPullback hs
    (inferInstance : IsClosedImmersion f.left)
  change flat Y' Y g (cycleQuotient Y.left (a1p_pushforward f.left a.out)) =
    push X' Y' f' (cycleQuotient X'.left (ccm3_flatPullback g'.left a.out))
  rw [flat_cycleQuotient, push_cycleQuotient]
  exact congrArg (cycleQuotient Y'.left)
    (closed_flat_base_change_cycles f' g' g f hs.flip a.out)

end HodgeLean.Foundations.Motives
