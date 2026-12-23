module

public import HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodVariationProofs

/-! # Holomorphic periods for the relative degree-one plane
The implication uses a holomorphic pullback of a relative abelian scheme and a product
homeomorphism of its complex points. The conclusion concerns scalar periods of a local basis
of invariant one-forms in that product marking.
-/

@[expose] public section

open Manifold
open scoped ContDiff

namespace HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates

/-- Local holomorphic period coordinates in the supplied product marking.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source). -/
theorem relTorus_degreeOne_hasLocalPeriodCoordinates :
    relTorus_degreeOne_hasLocalPeriodCoordinates_target :=
  relTorus_degreeOne_hasLocalPeriodCoordinates_aux

example : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun _ : ℂ ↦ (1 : ℂ)) Set.univ := by
  exact contMDiffOn_const

#print axioms relTorus_degreeOne_hasLocalPeriodCoordinates

end HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates
