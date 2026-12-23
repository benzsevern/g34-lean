module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingSheaf

/-! Canonical algebraic matching frames directly on the slice site. -/
@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Read a matching coordinate on any open contained in its chart.
Source: Stacks Project, Tag 00AK, gluing of sheaves; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def algebraicMatchingFrameOverOpen {Y : Scheme} (c : Cocycle Y) (i : c.I)
    (U : Y.Opens) (hU : U ≤ c.opens i) :
    (Matching.sheaf c).over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U) := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · exact (Matching.coordinateEquiv (c := c) i (V.unop.hom.le.trans hU)).toModuleIso
  · intro V W f
    ext s
    exact Matching.coordinate_restrict i (V.unop.hom.le.trans hU)
      (W.unop.hom.le.trans hU) f.unop.left.le s

/-- The actual slice-site frame reading one coordinate of an arbitrary algebraic matching line.
Source: Stacks Project, Tag 00AK, gluing of sheaves; Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def algebraicMatchingFrameOver {Y : Scheme} (c : Cocycle Y) (i : c.I) :
    (Matching.sheaf c).over (c.opens i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (c.opens i)) :=
  algebraicMatchingFrameOverOpen c i (c.opens i) le_rfl

#print axioms algebraicMatchingFrameOverOpen
#print axioms algebraicMatchingFrameOver
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
