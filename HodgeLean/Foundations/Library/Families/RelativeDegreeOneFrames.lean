module

public import HodgeLean.Foundations.Library.Families.RelativeDegreeOneFramesDefs
import HodgeLean.Foundations.Library.Families.RelativeDegreeOneFramesProofs

/-! # Holomorphic variation of degree-one planes
The implication starts with a relative abelian scheme, a holomorphic pullback and a product
trivialization. It gives local frames of the degree-one plane in the supplied Betti marking.
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.Families.RelativeDegreeOneFrames

/-- The transported degree-one plane has local holomorphic frames in the given marking.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source). -/
theorem relTorus_degreeOne_hasLocalFrames : relTorus_degreeOne_hasLocalFrames_target :=
  relTorus_degreeOne_hasLocalFrames_aux

#print axioms relTorus_degreeOne_hasLocalFrames

end HodgeLean.Foundations.Library.Families.RelativeDegreeOneFrames
