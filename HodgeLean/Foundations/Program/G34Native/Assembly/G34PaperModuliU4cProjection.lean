module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cProjectionProofs

/-! # Holomorphic projections in the U4c-2 markings
-/

@[expose] public section

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cProjection

/-- The fixed G34 Hodge planes have local holomorphic projections.
Source: G34 v1.5 §2.1 (checked against source), and `weil_period_frame_holomorphicOn`. -/
theorem fixedHodgePlane_hasLocalProjections :
    fixedHodgePlane_hasLocalProjections_target :=
  fixedHodgePlane_hasLocalProjections_aux

/-- The planes of the relative fibre have holomorphic projections in the given transport.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
and §1(b), Thm. 1.27(i) (checked against source). -/
theorem relativeHodgePlane_hasLocalProjections :
    relativeHodgePlane_hasLocalProjections_target :=
  relativeHodgePlane_hasLocalProjections_aux

#print axioms fixedHodgePlane_hasLocalProjections
#print axioms relativeHodgePlane_hasLocalProjections

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cProjection
