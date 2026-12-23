module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.RamifiedProofs

@[expose] public section

/-! # Actual isolated local degree without global finiteness
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular AlgebraicGeometry.SingularCycles HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual isolated local degree of a flat map is its point quotient
length; global finiteness is unnecessary for the local computation.
Source: Fulton, Intersection Theory, §1.7; Borel--Haefliger (1961), §2. -/
theorem flat_isolated_local_degree {X Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [Smooth X.hom] [Smooth Z.hom] [T1Space (ComplexPoint X)]
    (f : X ⟶ Z) [Flat f.left] (d : ℕ) (x : ComplexPoint X)
    (eX : OpenPartialHomeomorph (ComplexPoint X) ((Fin 0 → ℂ) × (Fin d → ℂ)))
    (eZ : OpenPartialHomeomorph (ComplexPoint Z) ((Fin 0 → ℂ) × (Fin d → ℂ)))
    (heX : a3b4_IsHolChart X.hom eX) (heZ : a3b4_IsHolChart Z.hom eZ)
    (hx : x ∈ (pointChart eX).source) (hz : Point.map f x ∈ (pointChart eZ).source)
    (U : Set (ComplexPoint X)) (hU : IsOpen U) (hxU : x ∈ U)
    (hisol : ∀ z ∈ U, Point.map f z = Point.map f x → z = x)
    (m : ℕ) (hm : pointFibreLength f.left x.underlying = m) :
    relativeHomologyMap ℚ (2 * d)
      (isolatedPairMap (TopCat.ofHom (Point.continuousMap f)) U x hisol)
      (neighborhoodOrientation d (pointChart eX) x hx U hU hxU) =
      (m : ℚ) • localClassOfChart d (pointChart eZ) (Point.map f x) hz := by
  obtain ⟨A, hA, hxA, g, η, hη, hxη, hη0, _, hvalues, hreg, hgen⟩ :=
    exists_centered_regular_parameter_chart Z d eZ heZ (Point.map f x) hz
  have hdegree := local_degree_from_regular_parameter_chart f d x eX η heX hx hη hxη hη0
    U hU hxU hisol A hA hxA g hvalues hreg hgen m hm
  rw [holomorphic_point_chart_orientation_independent Z d η eZ hη heZ
    (Point.map f x) hxη hz] at hdegree
  exact hdegree

end HodgeLean.Foundations.Motives
