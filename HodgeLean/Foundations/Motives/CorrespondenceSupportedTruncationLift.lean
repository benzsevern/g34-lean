module

public import HodgeConjecture.Mathlib.Algebra.Homology.StupidTruncation

@[expose] public section

/-! # Actual maps from strictly supported complexes into stupid truncations
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A map from a strictly supported complex factors through the actual stupid truncation. -/
def supportedStupidTruncLift {D I J : Type*} [Category* D]
    [HasZeroMorphisms D] [HasZeroObject D] {c : ComplexShape I} {c' : ComplexShape J}
    (K L : HomologicalComplex D c') (e : c.Embedding c')
    [e.IsTruncGE] [K.IsStrictlySupported e] (f : K ⟶ L) : K ⟶ L.stupidTrunc e :=
  (asIso (HomologicalComplex.stupidTruncInclusion K e)).inv ≫
    HomologicalComplex.stupidTruncMap f e

end HodgeLean.Foundations.Motives
