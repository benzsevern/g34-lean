module

public import HodgeLean.Foundations.Motives.CorrespondenceRealizePushIso
public import HodgeLean.Foundations.Motives.CorrespondenceGysinIso

@[expose] public section

/-! # Proper realization for every algebraic isomorphism
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained proper realization equation holds in every codimension for
an algebraic isomorphism.
Source: Fulton, Intersection Theory, §§1.4 and 19.1. -/
theorem proper_realize_iso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] (nX nY p q : ℕ)
    (hX : TopologicalSpace.dim X.left = nX) (hY : TopologicalSpace.dim Y.left = nY)
    (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    realize Y q (push X Y f a) =
      gysin f nX nY p q hq hd (realize X p a) := by
  letI : IsIso f.left := by
    change IsIso ((Over.forget (Spec ↧ℂ)).map f)
    infer_instance
  have hdim : TopologicalSpace.dim X.left = TopologicalSpace.dim Y.left := by
    unfold TopologicalSpace.dim
    rw [IsHomeomorph.topologicalKrullDim_eq f.left f.left.homeomorph.isHomeomorph]
  have hn : nX = nY := hX.symm.trans (hdim.trans hY)
  clear hY
  subst nY
  have hpq : p = q := by omega
  subst q
  rw [realize_push_iso f p a ha]
  exact (gysin_iso_eq_inverse_pullback f nX p hX (hdim.symm.trans hX) hp
    (realize X p a)).symm

#print axioms proper_realize_iso
end HodgeLean.Foundations.Motives
