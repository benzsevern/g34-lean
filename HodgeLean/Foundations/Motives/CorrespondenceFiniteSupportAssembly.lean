module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportDetection

@[expose] public section

/-! # Assembly of actual relative classes on finite supports
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Arbitrary actual point-local classes assemble into a relative homology
class on a finite support.
Source: Hatcher, Algebraic Topology, §2.2, relative Mayer--Vietoris. -/
theorem finite_support_local_classes_exist (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hfinite : A.Finite) (n : ℕ)
    (v : ∀ x : X, RelativeHomology ℚ (TopPair.ofSubset (X := X) ({x} : Set X)ᶜ) n) :
    ∃ c : RelativeHomology ℚ (TopPair.ofSubset (X := X) Aᶜ) n,
      ∀ x (hx : x ∈ A), relativeHomologyMap ℚ n
        (supportInclusionPairMap X (Set.singleton_subset_iff.mpr hx)) c = v x := by
  classical
  induction A, hfinite using Set.Finite.induction_on with
  | empty => exact ⟨0, fun x hx => False.elim hx⟩
  | @insert x A hx hA ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := (disjoint_support_localization_bijective X {x} A
      isClosed_singleton hA.isClosed (Set.disjoint_singleton_left.mpr hx) n).surjective (v x, b)
    have hcA := congrArg Prod.fst hc
    have hcB := congrArg Prod.snd hc
    dsimp only at hcA hcB
    refine ⟨c, ?_⟩
    intro y hy
    rcases hy with h | hy
    · subst y
      exact hcA
    · rw [← relativeHomologyMap_supportInclusion_trans
        (Set.singleton_subset_iff.mpr hy) (Set.subset_insert x A)]
      exact (congrArg (relativeHomologyMap ℚ n
        (supportInclusionPairMap X (Set.singleton_subset_iff.mpr hy))) hcB).trans (hb y hy)

#print axioms finite_support_local_classes_exist
end HodgeLean.Foundations.Motives
