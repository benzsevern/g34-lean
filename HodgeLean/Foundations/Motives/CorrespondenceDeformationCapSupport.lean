module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCapLift
public import HodgeLean.Foundations.Motives.CorrespondenceDeformationHomologyLift

@[expose] public section

/-! # Actual cap support on a deformation retract
-/
noncomputable section
open CategoryTheory Topology AlgebraicTopology.Singular AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Capping with a cocycle zero off a subspace lands in its actual homology
image whenever that subspace has an open deformation neighbourhood.
Source: Hatcher, Algebraic Topology, §§2.1 and 3.3, cap support and homotopy invariance. -/
theorem deformation_cap_support (X : TopCat.{0}) (A : Set X) (hA : IsClosed A)
    (U : TopCat.{0}) (j : (TopPair.ofSubset (X := X) A).snd ⟶ U)
    (k : U ⟶ X) (q : U ⟶ (TopPair.ofSubset (X := X) A).snd)
    (hfactor : j ≫ k = (TopPair.ofSubset (X := X) A).map)
    (hk : IsOpenEmbedding k) (H : TopCat.Homotopy (𝟙 U) (q ≫ j))
    (p r : ℕ) (φ : Cocycle ℚ (TopCat.toSSet.obj X) p)
    (hφ : cochainMap ℚ (TopCat.toSSet.map
      (TopPair.ofSubset (X := X) Aᶜ).map) p φ.1 = 0)
    (w : Homology ℚ X (p + r)) :
    ∃ y : Homology ℚ (TopPair.ofSubset (X := X) A).snd r,
      homologyMap ℚ r (TopPair.ofSubset (X := X) A).map y =
        capHomologyMap ℚ p r φ.1 φ.2 w := by
  let V : Set X := Set.range k
  have hV : IsOpen V := hk.isOpen_range
  have hAV : A ⊆ V := by
    intro x hx
    refine ⟨j ⟨x, hx⟩, ?_⟩
    exact ConcreteCategory.congr_hom hfactor ⟨x, hx⟩
  have hcover : Aᶜ ∪ V = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hx : x ∈ A
    · exact Or.inr (hAV hx)
    · exact Or.inl hx
  obtain ⟨v, hv⟩ := supported_cap_homology_lift X Aᶜ V hA.isOpen_compl hV hcover p r φ hφ w
  let e : U ≃ₜ V := hk.isEmbedding.toHomeomorph
  let t : (TopPair.ofSubset (X := X) V).snd ⟶ U := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  have ht : t ≫ k = (TopPair.ofSubset (X := X) V).map := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hv' : homologyMap ℚ r k (homologyMap ℚ r t v) =
      capHomologyMap ℚ p r φ.1 φ.2 w := by
    rw [← LinearMap.comp_apply, ← homologyMap_comp, ht]
    exact hv
  exact deformation_homology_lift (TopPair.ofSubset (X := X) A) U j k q
    hfactor H r _ _ hv'

#print axioms deformation_cap_support
end HodgeLean.Foundations.Motives
