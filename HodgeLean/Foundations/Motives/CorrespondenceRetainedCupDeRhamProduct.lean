module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularDeRhamCupComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse

@[expose] public section

/-! # Actual retained rational cup compatibility with holomorphic multiplication
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual retained rational cup maps to the filtered holomorphic hypercohomology product. -/
theorem retainedCup_deRham_product (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n m : ℕ) (a : HQ X n) (b : HQ X m) :
    fieldToDeRhamCohomology ℚ X (n + m) ((cupProductOf X).cup rfl a b) =
    holomorphicHypercohomologyProduct X n m
      (fieldToDeRhamCohomology ℚ X n a) (fieldToDeRhamCohomology ℚ X m b) := by
  let Y := TopCat.of (ComplexPoint X)
  let v := cupComparison X n a
  let w := cupComparison X m b
  have hc : HodgeLean.Foundations.singularToFieldCohomology ℚ X (n + m)
      (HodgeLean.Foundations.Singular.cup Y rfl v w) = (cupProductOf X).cup rfl a b :=
    (congrArg (HodgeLean.Foundations.singularToFieldCohomology ℚ X (n + m))
      (cupComparison_cup X rfl a b)).symm.trans
        (singularToFieldCohomology_cupComparison X (n + m) ((cupProductOf X).cup rfl a b))
  have ha := congrArg (fieldToDeRhamCohomology ℚ X n)
    (singularToFieldCohomology_cupComparison X n a)
  have hb := congrArg (fieldToDeRhamCohomology ℚ X m)
    (singularToFieldCohomology_cupComparison X m b)
  exact (congrArg (fieldToDeRhamCohomology ℚ X (n + m)) hc).symm.trans
    ((singularToField_deRham_cup X n m v w).trans
      (congrArg₂ (fun x y => holomorphicHypercohomologyProduct X n m x y) ha hb))

end HodgeLean.Foundations.Motives
