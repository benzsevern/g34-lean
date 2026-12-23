module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportContributions
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeMapOffSupport

@[expose] public section

/-! # Actual local contributions from isolated support neighbourhoods
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A relative map whose ambient image meets a finite support in only one
specified point gives precisely that point's actual contribution.
Source: Hatcher, Algebraic Topology, §2.2, excision and local degree. -/
theorem isolated_support_map_eq_contribution {P : TopPair.{0}}
    (X : TopCat.{0}) [T1Space X] (A : Set X) (hA : A.Finite) (x : A)
    (F : P ⟶ TopPair.ofSubset (X := X) Aᶜ)
    (hF : ∀ u : P.fst, F.hom.right u ∈ A → F.hom.right u = x.val)
    (n : ℕ) (z : RelativeHomology ℚ P n) :
    relativeHomologyMap ℚ n F z = finiteSupportContribution X A hA n x
      (relativeHomologyMap ℚ n
        (F ≫ supportInclusionPairMap X (Set.singleton_subset_iff.mpr x.property)) z) := by
  let E := finiteSupportLocalizationEquiv X A hA n
  apply E.injective
  change finiteSupportLocalization X A n (relativeHomologyMap ℚ n F z) =
    E (E.symm (Pi.single x (relativeHomologyMap ℚ n
      (F ≫ supportInclusionPairMap X (Set.singleton_subset_iff.mpr x.property)) z)))
  rw [LinearEquiv.apply_symm_apply]
  funext y
  by_cases hy : y = x
  · subst y
    rw [Pi.single_eq_same, relativeHomologyMap_comp]
    rfl
  · rw [Pi.single_eq_of_ne hy]
    let S := supportInclusionPairMap X (Set.singleton_subset_iff.mpr y.property)
    have hz : relativeHomologyMap ℚ n (F ≫ S) = 0 := by
      apply relativeHomologyMap_zero_of_range_subset ({y.val} : Set X)ᶜ (F ≫ S)
      intro u hu
      have ha : F.hom.right u ∈ A := hu ▸ y.property
      exact hy (Subtype.ext (hu.symm.trans (hF u ha)))
    change relativeHomologyMap ℚ n S (relativeHomologyMap ℚ n F z) = 0
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hz, LinearMap.zero_apply]

#print axioms isolated_support_map_eq_contribution
end HodgeLean.Foundations.Motives
