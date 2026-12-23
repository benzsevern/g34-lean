module

public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Adapters.DegreeOneLatticeLoops

/-! # Period transport for a normalized relative torus product -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Topology.RationalSheafComparison (sheafPullback)

namespace HodgeLean.Foundations.Library.Families.RelativeTorusNormalizedProductProofs

/-- A continuous map carrying one lattice loop to another preserves its period under pullback.
Source: `cupComparison_sheafPullback` and `loopPeriod_comp`. -/
theorem period_eq_of_comp_latticeLoop
    {X Z : Over (Spec ↧ℂ)} [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [GrpObj Z] [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : C(ComplexPoint X, ComplexPoint Z)) (x : HQ Z 1)
    (w : abelianPeriodLattice X) (v : abelianPeriodLattice Z)
    (h : f.comp (abelianLatticeLoop X w) = abelianLatticeLoop Z v) :
    abelianPeriod X (sheafPullback (TopCat.ofHom f) 1 x) w = abelianPeriod Z x v := by
  let g : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Z) := TopCat.ofHom f
  let p := abelianLatticeLoop X w
  let c := cupComparison Z 1 x
  change loopPeriod p (cupComparison X 1 (sheafPullback g 1 x)) =
    loopPeriod (abelianLatticeLoop Z v) c
  have he := HodgeLean.Foundations.CupProductOfNatural.sheafPullbackLinear_apply
    (X := Z) (Y := X) g 1 x
  have hc := HodgeLean.Foundations.CupProductOfNatural.cupComparison_sheafPullback
    (X := Z) X g 1 x
  calc
    _ = loopPeriod p (cupComparison X 1
          (HodgeLean.Foundations.CupProductOfNatural.sheafPullbackLinear (X := Z) (Y := X) g 1 x)) :=
      congrArg (fun y ↦ loopPeriod p (cupComparison X 1 y)) he.symm
    _ = loopPeriod p (AlgebraicTopology.Singular.cohomologyMap ℚ 1 g c) :=
      congrArg (fun y ↦ loopPeriod p y) hc
    _ = loopPeriod (f.comp p) c := (loopPeriod_comp f p c).symm
    _ = _ := congrArg (fun r ↦ loopPeriod r c) h

#print axioms period_eq_of_comp_latticeLoop

end HodgeLean.Foundations.Library.Families.RelativeTorusNormalizedProductProofs
