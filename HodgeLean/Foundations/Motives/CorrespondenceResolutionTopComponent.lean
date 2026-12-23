module

public import HodgeLean.Foundations.Motives.CorrespondenceTopCycles
public import HodgeLean.Foundations.Motives.CorrespondenceResolutionZeroCodimension

@[expose] public section

/-! # The literal reduced component at top codimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The reduced component of a point of top codimension has only one point. -/
theorem subsingleton_top_cycleComponent (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (z : X.left) (hz : Order.coheight z = n) :
    Subsingleton (cycleComponent X.left z) := by
  have hclosed := isClosed_of_top_coheight X n hX z hz
  have himage (y : cycleComponent X.left z) : cycleComponentι X.left z y = z := by
    have hy : cycleComponentι X.left z y ∈ closure ({z} : Set X.left) := by
      rw [← range_cycleComponentι]
      exact ⟨y, rfl⟩
    rw [hclosed.closure_eq] at hy
    exact hy
  refine ⟨fun a b => (cycleComponentι X.left z).isClosedEmbedding.injective ?_⟩
  exact (himage a).trans (himage b).symm

/-- The top-codimension component is smooth over the original complex base. -/
theorem smooth_top_cycleComponent (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (z : X.left) (hz : Order.coheight z = n) :
    Smooth (cycleComponentι X.left z ≫ X.hom) := by
  letI := subsingleton_top_cycleComponent X n hX z hz
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  obtain ⟨y, hy⟩ := (dense_cycleComponent_smoothLocus X z).nonempty
  apply top_unique
  intro a ha
  exact (Subsingleton.elim y a) ▸ hy

/-- The literal component of a point of top codimension has dimension zero. -/
theorem dim_top_cycleComponent (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) (z : X.left) (hz : Order.coheight z = n) :
    dim (cycleComponent X.left z) = 0 := by
  letI : SmoothOfRelativeDimension n X.hom := by
    rw [← hX]
    infer_instance
  have hh : Order.height z = 0 := by
    have h := SmoothOfRelativeDimension.height_le_sub_of_coheight_eq
      (f := X.hom) (d := n) z hz
    simpa only [tsub_self, le_zero_iff] using h
  rw [dim, topologicalKrullDim_cycleComponent, hh]
  rfl

#print axioms dim_top_cycleComponent
#print axioms smooth_top_cycleComponent
#print axioms subsingleton_top_cycleComponent
end HodgeLean.Foundations.Motives
