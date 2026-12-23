module

public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleNeighborhoodFundamental
public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleProjectedPointValues

@[expose] public section

/-! # Original point values of the actual excised relative ambient class -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.QuotientDuality

set_option quotPrecheck false in
local notation "properCycle_neighborhood_relative_fundamental"
    X:arg S:arg U:arg hS:arg hU:arg hSU:arg n:arg c:arg =>
  (_root_.HodgeLean.Foundations.QuotientDuality.properCycle_neighborhood_relative_fundamental
    X S U hS hU hSU n c : RelativeHomology ℚ (neighborhoodSupportComplementPair U S) n)

set_option quotPrecheck false in
local notation "supportInclusionPairMap" "(" "TopCat.of" U:arg ")"
    "(" "Set.singleton_subset_iff.mpr" hu:arg ")" =>
  AlgebraicTopology.Singular.supportInclusionPairMap (TopCat.of U)
    ((Set.singleton_subset_iff (s := Subtype.val ⁻¹' _)).mpr hu)

set_option maxHeartbeats 400000 in
/-- Restriction of the actual excised relative ambient class to a support point and its original ambient point map
retains the specified original local orientation. Source: properCycle_neighborhood_relative_fundamental_pushforward;
properCycle_support_projection_point_value. -/
lemma properCycle_neighborhood_fundamental_point_value
    (X : TopCat.{0}) (S U : Set X) (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (n : ℕ) (c : Homology ℚ X n) (u : U) (hu : u.val ∈ S) :
    relativeHomologyMap ℚ n
      (imagePointPairMap (TopPair.ofSubset (X := X) U).map Subtype.val_injective u)
      (relativeHomologyMap ℚ n
        (supportInclusionPairMap (TopCat.of U) (Set.singleton_subset_iff.mpr hu))
        (properCycle_neighborhood_relative_fundamental X S U hS hU hSU n c)) =
      localOrientation X n c u.val := by
  let f := b6m_subspacePairMap X U Sᶜ
  let i := (TopPair.ofSubset (X := X) U).map
  have hsub : ({u} : Set U) ⊆ {w : U | w.val ∈ S} := _root_.Set.singleton_subset_iff.mpr hu
  have hs : AlgebraicTopology.Singular.supportInclusionPairMap (_root_.TopCat.of U) hsub ≫
      imagePointPairMap i Subtype.val_injective u =
      f ≫ AlgebraicTopology.Singular.supportInclusionPairMap X
        (_root_.Set.singleton_subset_iff.mpr hu) := by
    ext z : 2 <;> rfl
  have hh := congrArg (fun g => relativeHomologyMap ℚ n g
    (properCycle_neighborhood_relative_fundamental X S U hS hU hSU n c)) hs
  simp only [relativeHomologyMap_comp, LinearMap.comp_apply] at hh
  dsimp only [f] at hh
  exact hh.trans ((congrArg
    (relativeHomologyMap ℚ n (AlgebraicTopology.Singular.supportInclusionPairMap X
      (_root_.Set.singleton_subset_iff.mpr hu)))
    (properCycle_neighborhood_relative_fundamental_pushforward X S U hS hU hSU n c)).trans
      (properCycle_support_projection_point_value X S n c u.val hu))

end HodgeLean.Foundations.QuotientDuality
