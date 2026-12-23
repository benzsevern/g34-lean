module

public import HodgeLean.Foundations.Motives.CorrespondenceIsolatedSupportContribution
public import Other.AlgebraicTopology.LocalHomology.PairExcision

@[expose] public section

/-! # Open excision and actual finite-support contributions
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Include a neighbourhood meeting the specified support only at its marked point.
Source: Hatcher, Algebraic Topology, §2.2, excision and local degree. -/
def isolatedSupportNeighbourhoodPairMap (X : TopCat.{0}) [T1Space X]
    (A U : Set X) (x : A) (hiso : ∀ u ∈ U, u ∈ A → u = x.val) :
    neighborhoodPointComplementPair U x.val ⟶ TopPair.ofSubset (X := X) Aᶜ :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun u => ⟨u.val.val, fun hu => u.property (hiso u.val.val u.val.property hu)⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) rfl

/-- The actual neighbourhood inclusion followed by point restriction is the
original point-excision inclusion.
Source: Hatcher, Algebraic Topology, §2.2, excision. -/
theorem isolatedSupportNeighbourhood_point_map (X : TopCat.{0}) [T1Space X]
    (A U : Set X) (x : A) (hiso : ∀ u ∈ U, u ∈ A → u = x.val) :
    isolatedSupportNeighbourhoodPairMap X A U x hiso ≫
      supportInclusionPairMap X (Set.singleton_subset_iff.mpr x.property) =
        neighborhoodPointComplementPairMap U x.val := rfl


/-- Inverse open excision supplies exactly the original contribution of one
point to a finite-support relative class.
Source: Hatcher, Algebraic Topology, §2.2, excision and relative Mayer--Vietoris. -/
theorem isolated_neighbourhood_excision_contribution (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hA : A.Finite) (U : Set X) (x : A)
    (hiso : ∀ u ∈ U, u ∈ A → u = x.val) (hU : IsOpen U) (hxU : x.val ∈ U)
    (n : ℕ) (α : RelativeHomology ℚ (pointComplementPair x.val) n) :
    relativeHomologyMap ℚ n (isolatedSupportNeighbourhoodPairMap X A U x hiso)
      ((neighborhoodPointComplementRelativeHomologyIso U x.val hU hxU n).inv α) =
        finiteSupportContribution X A hA n x α := by
  let N := isolatedSupportNeighbourhoodPairMap X A U x hiso
  let E := neighborhoodPointComplementRelativeHomologyIso U x.val hU hxU n
  have h := isolated_support_map_eq_contribution X A hA x N
    (fun u hu => hiso u.val u.property hu) n (E.inv α)
  have he : relativeHomologyMap ℚ n
      (N ≫ supportInclusionPairMap X (Set.singleton_subset_iff.mpr x.property))
        (E.inv α) = α := by
    rw [isolatedSupportNeighbourhood_point_map]
    change E.hom (E.inv α) = α
    exact ConcreteCategory.congr_hom E.inv_hom_id α
  exact h.trans (congrArg (finiteSupportContribution X A hA n x) he)

#print axioms isolatedSupportNeighbourhoodPairMap
#print axioms isolatedSupportNeighbourhood_point_map
#print axioms isolated_neighbourhood_excision_contribution
end HodgeLean.Foundations.Motives
