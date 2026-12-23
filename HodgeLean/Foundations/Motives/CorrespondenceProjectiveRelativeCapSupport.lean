module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveCapSupport
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeSupportedRepresentative

@[expose] public section

/-! # Actual relative classes cap into projective subspace homology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Forgetting the support of an actual relative cohomology class and capping
has an actual homology lift to its closed projective analytic support.
Source: Hatcher, Algebraic Topology, §§2.1, 3.1 and 3.3. -/
theorem closedImmersion_relative_cap_support
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    {Z : Over (Spec ↧ℂ)} (s : Z ⟶ X) [IsClosedImmersion s.left]
    (p r : ℕ) (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map s))ᶜ) p)
    (w : Homology ℚ (TopCat.of (ComplexPoint X)) (p + r)) :
    ∃ y : Homology ℚ (TopCat.of (ComplexPoint Z)) r,
      homologyMap ℚ r (TopCat.ofHom (Point.continuousMap s)) y =
        singularCohomologyCap ℚ (TopCat.of (ComplexPoint X)) p r
          (relativeCohomologyToAbsolute ℚ
            (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
              (Set.range (Point.map s))ᶜ) p β) w := by
  obtain ⟨φ, hφ, he⟩ := relative_class_supported_representative _ p β
  obtain ⟨y, hy⟩ := closedImmersion_cap_support X s p r φ hφ w
  refine ⟨y, hy.trans ?_⟩
  exact (congrArg (fun L => L w) (singularCohomologyCap_on_class
    (TopCat.of (ComplexPoint X)) p r φ)).symm.trans
      (congrArg (fun a => singularCohomologyCap ℚ (TopCat.of (ComplexPoint X)) p r a w) he)

#print axioms closedImmersion_relative_cap_support
end HodgeLean.Foundations.Motives
