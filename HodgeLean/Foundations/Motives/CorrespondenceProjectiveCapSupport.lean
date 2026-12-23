module

public import HodgeLean.Foundations.Motives.CorrespondenceClosedProjectiveNeighbourhood
public import HodgeLean.Foundations.Motives.CorrespondenceDeformationCapSupport

@[expose] public section

/-! # Cap support on actual projective analytic subspaces
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open AlgebraicTopology.Singular AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A cocycle supported on a closed projective analytic subspace caps every
ambient homology class into the image of that actual analytic subspace.
Source: Hatcher, Algebraic Topology, §§2.1 and 3.3; Coste (2002), Theorem 4.4. -/
theorem closedImmersion_cap_support
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom]
    {Z : Over (Spec ↧ℂ)} (s : Z ⟶ X) [IsClosedImmersion s.left]
    (p r : ℕ) (φ : Cocycle ℚ (TopCat.toSSet.obj (TopCat.of (ComplexPoint X))) p)
    (hφ : cochainMap ℚ (TopCat.toSSet.map
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map s))ᶜ).map)
        p φ.1 = 0)
    (w : Homology ℚ (TopCat.of (ComplexPoint X)) (p + r)) :
    ∃ y : Homology ℚ (TopCat.of (ComplexPoint Z)) r,
      homologyMap ℚ r (TopCat.ofHom (Point.continuousMap s)) y =
        capHomologyMap ℚ p r φ.1 φ.2 w := by
  obtain ⟨U, j, k, hfactor, hk, q, hq, H, hfix⟩ :=
    closedImmersion_neighbourhood_deformation X s
  obtain ⟨y, hy⟩ := deformation_cap_support (TopCat.of (ComplexPoint X))
    (Set.range (Point.map s)) (ComplexPoint.isClosed_range_map_of_closedImmersion s)
    U j k q hfactor hk H p r φ hφ w
  let e := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion s).isEmbedding.toHomeomorph
  let t : (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
      (Set.range (Point.map s))).snd ⟶ TopCat.of (ComplexPoint Z) :=
    TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  refine ⟨homologyMap ℚ r t y, ?_⟩
  have ht : t ≫ TopCat.ofHom (Point.continuousMap s) =
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map s))).map := by
    ext x : 1
    exact congrArg Subtype.val (e.apply_symm_apply x)
  rw [← LinearMap.comp_apply, ← homologyMap_comp, ht]
  exact hy

#print axioms closedImmersion_cap_support
end HodgeLean.Foundations.Motives
