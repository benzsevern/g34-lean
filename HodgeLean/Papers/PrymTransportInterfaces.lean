module

public import HodgeLean.Papers.PrymTransportProofsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section


/-! # G32 isogeny transport, first stage

This specification records one direction: a `K`-linear polarized isogeny between polarized
Weil-type sixfolds carries algebraicity of Weil classes from the target to the source.  It
isolates scheme-smooth pullback, preservation of the algebraic cycle-class span, and the
one-way Weil-plane comparison.  Cup-product naturality is already available and is not
restated.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Papers

/-- Weil algebraicity pulls back along a `K`-linear polarized isogeny.  The non-formal content is
that the exterior power of the `K`-linear map on `H¹` carries the Weil plane of the target onto
the Weil plane of the source; algebraic classes then pull back by
`g32tr_isogeny_pullback_span`.
Source: G32 v0.16, Lemma 2.2 (pullback direction); Fulton, *Intersection Theory*, Ch. 1 and 8. -/
theorem g32tr_weilAlg_pullback (P Q : g32t_Sixfold)
    (hP : g32t_PolarizedWeil P) (hQ : g32t_PolarizedWeil Q)
    (h : g32t_KIsog P Q) (hAlg : g32t_WeilAlg Q) : g32t_WeilAlg P :=
  g32tr_weilAlg_pullback_aux P Q hP hQ h hAlg

end HodgeLean.Papers
