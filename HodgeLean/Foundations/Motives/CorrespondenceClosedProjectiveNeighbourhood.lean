module

public import HodgeLean.Foundations.Motives.CorrespondenceClosedProjectivePair
public import HodgeLean.Foundations.Motives.CorrespondenceBooleanPairNeighbourhood

@[expose] public section

/-! # Actual deformation neighbourhoods of projective subspaces
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- A closed projective analytic subspace has an open deformation neighbourhood
in its actual ambient complex-point space.
Source: Rourke and Sanderson (1972), Chapter 3; Coste (2002), Theorem 4.4. -/
theorem closedImmersion_neighbourhood_deformation
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    {A : Over (Spec ↧ℂ)} (s : A ⟶ X) [IsClosedImmersion s.left] :
    let Q := TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map s))
    ∃ (U : TopCat.{0}) (j : Q.snd ⟶ U) (k : U ⟶ Q.fst),
      j ≫ k = Q.map ∧ IsOpenEmbedding k ∧
      ∃ q : U ⟶ Q.snd, j ≫ q = 𝟙 Q.snd ∧
        ∃ H : TopCat.Homotopy (𝟙 U) (q ≫ j),
          ∀ (t : unitInterval) (a : Q.snd), H (t, j a) = j a := by
  obtain ⟨N, f, b, h, hmark⟩ := closedImmersion_boolean_pair X s
  exact boolean_pair_neighbourhood_deformation (TopCat.of (ComplexPoint X))
    (Set.range (Point.map s)) (ComplexPoint.isClosed_range_map_of_closedImmersion s)
    f b h hmark

#print axioms closedImmersion_neighbourhood_deformation
end HodgeLean.Foundations.Motives
