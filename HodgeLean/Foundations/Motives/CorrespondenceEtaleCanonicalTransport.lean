module

public import HodgeLean.Foundations.Motives.CorrespondenceEtaleCanonicalContribution
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFibreCanonicalTransport

@[expose] public section

/-! # Canonical top-cycle transport under finite etale maps
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite etale pushforward scales the original trace-normalized top cycle
by the cardinality of the actual complex fibre.
Source: Hatcher, Algebraic Topology, Proposition 2.30 and Theorem 3.26;
Fulton, Intersection Theory, second edition, §§1.7, 19.1. -/
theorem canonicalTopCycle_pushforward_finite_etale
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [SmoothOfRelativeDimension n Y.hom]
    (hX : dim X.left = n) (hY : dim Y.left = n)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] (y : ComplexPoint Y) :
    homologyMap ℚ (2 * n) (TopCat.ofHom (Point.continuousMap f))
      (canonicalTopCycle X n hX) =
      (Nat.card ((Point.map f) ⁻¹' ({y} : Set (ComplexPoint Y))) : ℚ) •
        canonicalTopCycle Y n hY := by
  have hfinite :=
    (HodgeLean.Foundations.Program.s2e_c1_finite_etale_analytic_cover X Y f).2 y
  letI := hfinite.fintype
  rw [Nat.card_eq_fintype_card]
  apply canonicalTopCycle_pushforward_of_finite_fibre_units X Y n hX hY f y
  rintro ⟨x, hx⟩
  change Point.map f x = y at hx
  subst y
  exact finite_etale_canonical_local_contribution X Y n f x
    ((HodgeLean.Foundations.Program.s2e_c1_finite_etale_analytic_cover X Y f).2
      (Point.map f x))

#print axioms canonicalTopCycle_pushforward_finite_etale
end HodgeLean.Foundations.Motives
