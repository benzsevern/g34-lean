module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Image
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5SmoothDensity

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.AnalyticDivisorAlgebraic24

theorem a3b5_imageCycle_support_eq_range {X Y : Over (Spec ↧ℂ)}
    (i : X ⟶ Y) [IsClosedImmersion i.left] [IsNoetherian Y.left] :
    a3b4_cycleSupport Y.hom (a3b3_imageCycle i.left inferInstance) = Set.range (Point.map i) := by
  rw [ComplexPoint.range_map_of_closedImmersion i]
  ext a
  exact a3b4b_imageCycle_support_of_isClosedImmersion i.left inferInstance a.underlying

theorem a3b5_imageCycle_dense_open {X Y : Over (Spec ↧ℂ)}
    (i : X ⟶ Y) [IsClosedImmersion i.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [LocallyOfFiniteType X.hom] (U : X.left.Opens) [Nonempty U] :
    a3b4_cycleSupport Y.hom (a3b3_imageCycle i.left inferInstance) ⊆
      closure (Point.map i '' (Point.overOpen U : Set (ComplexPoint X))) := by
  rw [a3b5_imageCycle_support_eq_range]
  exact (Point.continuous_map i).range_subset_closure_image_dense (gaga24_dense_overOpen X U)

#print axioms a3b5_imageCycle_dense_open
#print axioms a3b5_imageCycle_support_eq_range
end HodgeLean.Adapters
