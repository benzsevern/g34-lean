module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportContributions
public import HodgeLean.Foundations.Motives.CorrespondenceFibreLocalizationMap

@[expose] public section

/-! # Actual pushforward as a sum over a finite fibre
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs Classical
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Localization of an actual pushed homology class is the sum of the actual
point-local contributions over its finite fibre.
Source: Hatcher, Algebraic Topology, §2.2, Proposition 2.30. -/
theorem finite_fibre_pushforward_local_sum {X Y : TopCat.{0}} [T1Space X]
    (f : X ⟶ Y) (y : Y) [Fintype (f ⁻¹' ({y} : Set Y))]
    (n : ℕ) (c : Homology ℚ X n) :
    localOrientation Y n (homologyMap ℚ n f c) y =
      ∑ x : f ⁻¹' ({y} : Set Y),
        relativeHomologyMap ℚ n (fibreComplementPairMap f y)
          (finiteSupportContribution X (f ⁻¹' ({y} : Set Y)) (Set.toFinite _) n x
            (localOrientation X n c x.val)) := by
  let A : Set X := f ⁻¹' ({y} : Set Y)
  let a : RelativeHomology ℚ (TopPair.ofSubset (X := X) Aᶜ) n :=
    (relativeHomologyProjection ℚ (TopPair.ofSubset (X := X) Aᶜ) n).hom c
  let F := relativeHomologyMap ℚ n (fibreComplementPairMap f y)
  have he (x : A) : finiteSupportLocalization X A n a x = localOrientation X n c x.val := by
    have h := relativeHomologyProjection_map n
      (supportInclusionPairMap X (Set.singleton_subset_iff.mpr x.property)) c
    change finiteSupportLocalization X A n a x =
      localOrientation X n (homologyMap ℚ n (𝟙 X) c) x.val at h
    rw [homologyMap_id] at h
    exact h
  calc
    localOrientation Y n (homologyMap ℚ n f c) y = F a :=
      (fibre_localization_pushforward f y n c).symm
    _ = F (∑ x : A, finiteSupportContribution X A (Set.toFinite _) n x
        (finiteSupportLocalization X A n a x)) :=
      congrArg F (finite_support_sum_contributions X A (Set.toFinite _) n a).symm
    _ = ∑ x : A, F (finiteSupportContribution X A (Set.toFinite _) n x
        (finiteSupportLocalization X A n a x)) := map_sum F _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [he]


/-- The actual relative pushforward over a finite fibre is the sum of its
point-local contributions, for arbitrary relative input classes.
Source: Hatcher, Algebraic Topology, §2.2, Proposition 2.30. -/
theorem finite_fibre_relative_pushforward_sum {X Y : TopCat.{0}} [T1Space X]
    (f : X ⟶ Y) (y : Y) [Fintype (f ⁻¹' ({y} : Set Y))]
    (n : ℕ) (c : RelativeHomology ℚ
      (TopPair.ofSubset (X := X) (f ⁻¹' ({y} : Set Y))ᶜ) n) :
    relativeHomologyMap ℚ n (fibreComplementPairMap f y) c =
      ∑ x : f ⁻¹' ({y} : Set Y),
        relativeHomologyMap ℚ n (fibreComplementPairMap f y)
          (finiteSupportContribution X (f ⁻¹' ({y} : Set Y)) (Set.toFinite _) n x
            (finiteSupportLocalization X (f ⁻¹' ({y} : Set Y)) n c x)) := by
  rw [← map_sum]
  exact congrArg (relativeHomologyMap ℚ n (fibreComplementPairMap f y))
    (finite_support_sum_contributions X (f ⁻¹' ({y} : Set Y)) (Set.toFinite _) n c).symm

#print axioms finite_fibre_pushforward_local_sum
#print axioms finite_fibre_relative_pushforward_sum
end HodgeLean.Foundations.Motives
