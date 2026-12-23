module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportDetection

@[expose] public section

/-! # Vanishing of actual relative maps away from their support
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- If the entire ambient source maps into the specified relative subspace,
the actual induced relative homology map vanishes.
Source: Hatcher, Algebraic Topology, §2.1, functoriality of relative homology. -/
theorem relativeHomologyMap_zero_of_range_subset {P : TopPair.{0}}
    {Y : TopCat.{0}} (B : Set Y) (F : P ⟶ TopPair.ofSubset (X := Y) B)
    (hF : ∀ x : P.fst, F.hom.right x ∈ B) (n : ℕ) :
    relativeHomologyMap ℚ n F = 0 := by
  let Q := TopPair.ofSubset (X := P.fst) (Set.univ : Set P.fst)
  let a : P ⟶ Q := TopPair.ofHom (𝟙 P.fst)
    (TopCat.ofHom ⟨fun x => ⟨P.map x, Set.mem_univ _⟩,
      P.map.hom.continuous.subtype_mk _⟩) rfl
  let b : Q ⟶ TopPair.ofSubset (X := Y) B := TopPair.ofHom F.hom.right
    (TopCat.ofHom ⟨fun x => ⟨F.hom.right x.val, hF x.val⟩,
      (F.hom.right.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl
  have hab : a ≫ b = F := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext x
      apply Subtype.ext
      exact (ConcreteCategory.congr_hom F.hom.w x).symm
    · rfl
  have hz : Subsingleton (RelativeHomology ℚ Q n) := by
    have he := ModuleCat.subsingleton_of_isZero (C_relativeHomology_compl_empty_isZero P.fst n)
    simpa only [Set.compl_empty] using he
  rw [← hab, relativeHomologyMap_comp]
  ext c
  change relativeHomologyMap ℚ n b (relativeHomologyMap ℚ n a c) = 0
  rw [@Subsingleton.elim _ hz (relativeHomologyMap ℚ n a c) 0, map_zero]

#print axioms relativeHomologyMap_zero_of_range_subset
end HodgeLean.Foundations.Motives
