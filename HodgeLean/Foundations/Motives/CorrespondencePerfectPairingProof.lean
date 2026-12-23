module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveCapBijective
public import HodgeLean.Foundations.Motives.CorrespondencePairingCapCriterion

@[expose] public section

/-! # Perfectness of the retained complementary cup-trace pairing
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual projective triangulation and singular cap duality make the retained
normalized cup-trace pairing perfect in all complementary even degrees.
Source: Hatcher, Algebraic Topology, Theorem 3.30 and §3.3. -/
theorem perfect_pairing_projective (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hd : p + q = n) :
    ∀ l : HQ X (2 * q) →ₗ[ℚ] ℚ, ∃! a : HQ X (2 * p),
      ∀ b : HQ X (2 * q), pairing X n p q hd a b = l b := by
  obtain ⟨w, hw, he⟩ := exists_pairing_cap_bijectivity_criterion X n p q hX hd
  apply he.mp
  have hh : 2 * p + 2 * q = 2 * n := by omega
  have transport_nonzero : ∀ (i j : ℕ) (h : i = j)
      (v : Homology ℚ (TopCat.of (ComplexPoint X)) i), v ≠ 0 →
      (eqToIso (congrArg (fun m => Homology ℚ (TopCat.of (ComplexPoint X)) m) h)).hom v ≠ 0 := by
    intro i j h v hv
    subst j
    exact hv
  let v : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * p + 2 * q) :=
    (eqToIso (congrArg (fun m => Homology ℚ (TopCat.of (ComplexPoint X)) m) hh.symm)).hom w
  have hv : v ≠ 0 := transport_nonzero _ _ hh.symm w hw
  have hcap := projective_singular_cap_bijective X n (2 * p) (2 * q) hX hh v hv
  change Function.Bijective
    ((((singularCohomologyCap ℚ (TopCat.of (ComplexPoint X)) (2 * p) (2 * q)).flip v).comp
      (cupComparison X (2 * p)).toLinearMap))
  exact hcap.comp (cupComparison X (2 * p)).bijective

#print axioms perfect_pairing_projective
end HodgeLean.Foundations.Motives
