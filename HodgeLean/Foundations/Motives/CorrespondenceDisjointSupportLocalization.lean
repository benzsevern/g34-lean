module

public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.QuotientDuality.LocalCompactDetection

@[expose] public section

/-! # Actual relative homology over disjoint closed supports
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Localization over disjoint closed supports identifies the actual relative
homology group with the product of the two original relative groups.
Source: Hatcher, Algebraic Topology, §2.2, relative Mayer--Vietoris. -/
theorem disjoint_support_localization_bijective (X : TopCat.{0})
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ) :
    Function.Bijective (fun c : RelativeHomology ℚ
      (TopPair.ofSubset (X := X) (A ∪ B)ᶜ) n =>
      (relativeHomologyMap ℚ n (supportInclusionPairMap X Set.subset_union_left) c,
       relativeHomologyMap ℚ n (supportInclusionPairMap X Set.subset_union_right) c)) := by
  have he : A ∩ B = ∅ := Set.disjoint_iff_inter_eq_empty.mp hAB
  have hz (i : ℕ) : Subsingleton
      (RelativeHomology ℚ (TopPair.ofSubset (X := X) (A ∩ B)ᶜ) i) := by
    rw [he]
    exact ModuleCat.subsingleton_of_isZero (C_relativeHomology_compl_empty_isZero X i)
  constructor
  · intro c d hcd
    have ha := congrArg Prod.fst hcd
    have hb := congrArg Prod.snd hcd
    dsimp only at ha hb
    apply sub_eq_zero.mp
    apply j5c_relativeMayerVietoris_injective_aux hA hB n (hz (n + 1)) (c - d)
    · rw [map_sub, ha, sub_self]
    · rw [map_sub, hb, sub_self]
  · rintro ⟨a, b⟩
    obtain ⟨c, hcA, hcB⟩ := j5c_relativeMayerVietoris_glue_aux hA hB n a b
      (@Subsingleton.elim _ (hz n) _ _)
    exact ⟨c, Prod.ext hcA hcB⟩

#print axioms disjoint_support_localization_bijective
end HodgeLean.Foundations.Motives
