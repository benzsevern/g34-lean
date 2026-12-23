module

public import HodgeLean.Foundations.Motives.CorrespondenceDisjointSupportLocalization

@[expose] public section

/-! # Point detection on actual finite relative supports
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual relative homology class on a finite support is detected by its
restrictions at the individual support points, in every degree.
Source: Hatcher, Algebraic Topology, §2.2, relative Mayer--Vietoris. -/
theorem finite_support_detected_by_points (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hfinite : A.Finite) (n : ℕ)
    (c : RelativeHomology ℚ (TopPair.ofSubset (X := X) Aᶜ) n)
    (hc : ∀ x (hx : x ∈ A), relativeHomologyMap ℚ n
      (supportInclusionPairMap X (Set.singleton_subset_iff.mpr hx)) c = 0) : c = 0 := by
  classical
  induction A, hfinite using Set.Finite.induction_on with
  | empty =>
    exact @Subsingleton.elim _
      (ModuleCat.subsingleton_of_isZero (C_relativeHomology_compl_empty_isZero X n)) c 0
  | @insert x A hx hA ih =>
    let b := relativeHomologyMap ℚ n
      (supportInclusionPairMap X (Set.subset_insert x A)) c
    have hb : b = 0 := by
      apply ih b
      intro y hy
      rw [relativeHomologyMap_supportInclusion_trans]
      exact hc y (Set.mem_insert_of_mem x hy)
    have ha := hc x (Set.mem_insert x A)
    have he := (disjoint_support_localization_bijective X {x} A
      isClosed_singleton hA.isClosed (Set.disjoint_singleton_left.mpr hx) n).injective
    apply he
    change (_, b) = (_, _)
    apply Prod.ext
    · dsimp only
      rw [map_zero]
      exact ha
    · dsimp only
      rw [map_zero]
      exact hb

#print axioms finite_support_detected_by_points
end HodgeLean.Foundations.Motives
