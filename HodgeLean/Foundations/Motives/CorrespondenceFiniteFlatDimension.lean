module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteRank
public import HodgeLean.Foundations.Motives.CorrespondenceDimensions

@[expose] public section

/-! # Actual dimensions under finite flat maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual finite flat map between smooth integral complex projective
schemes preserves their complex dimension.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20; Fulton, §1.7. -/
theorem finite_flat_dimension_eq
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] [Flat f.left] : dim X.left = dim Y.left := by
  have hgen : f.left (genericPoint X.left) = genericPoint Y.left := by
    have h := flat_image_mem_genericPoints f.left (genericPoint X.left)
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  have h := IntersectionProductScaf_finite_height f.left (genericPoint X.left)
  rw [hgen] at h
  have hx := height_add_coheight_eq_dimension X (genericPoint X.left)
  have hy := height_add_coheight_eq_dimension Y (genericPoint Y.left)
  rw [coheight_genericPoint, add_zero] at hx hy
  have he := hx.symm.trans (h.symm.trans hy)
  exact_mod_cast he

#print axioms finite_flat_dimension_eq
end HodgeLean.Foundations.Motives
