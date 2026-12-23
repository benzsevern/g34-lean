module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.RamifiedDefs
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalLocalOrientation

@[expose] public section

/-! # Preferred point normal charts with the original canonical orientation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Add the unique zero-dimensional tangential factor to the original preferred
algebraic chart, retaining its actual complex coordinates.
Source: `localChart`; Hatcher, Algebraic Topology, §3.3. -/
def preferredPointNormalChart (X : Over (Spec ↧ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] (x : ComplexPoint X) :
    OpenPartialHomeomorph (ComplexPoint X) ((Fin 0 → ℂ) × (Fin n → ℂ)) :=
  (localChart X n x).transHomeomorph (Homeomorph.uniqueProd (Fin 0 → ℂ) (Fin n → ℂ)).symm

/-- Removing the tangential factor recovers the original preferred chart
as an equality of actual partial homeomorphisms.
Source: `Homeomorph.uniqueProd`; `pointChart`. -/
theorem pointChart_preferredPointNormalChart (X : Over (Spec ↧ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] (x : ComplexPoint X) :
    pointChart (preferredPointNormalChart X n x) = localChart X n x := by
  apply OpenPartialHomeomorph.ext
  · intro y
    change (Homeomorph.uniqueProd (Fin 0 → ℂ) (Fin n → ℂ))
      ((Homeomorph.uniqueProd (Fin 0 → ℂ) (Fin n → ℂ)).symm (localChart X n x y)) = _
    exact Homeomorph.apply_symm_apply _ _
  · intro y
    change (localChart X n x).symm
      ((Homeomorph.uniqueProd (Fin 0 → ℂ) (Fin n → ℂ))
        ((Homeomorph.uniqueProd (Fin 0 → ℂ) (Fin n → ℂ)).symm y)) = _
    rw [Homeomorph.apply_symm_apply]
  · simp only [pointChart, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
      preferredPointNormalChart, OpenPartialHomeomorph.transHomeomorph_source]

#print axioms preferredPointNormalChart
#print axioms pointChart_preferredPointNormalChart
end HodgeLean.Foundations.Motives
