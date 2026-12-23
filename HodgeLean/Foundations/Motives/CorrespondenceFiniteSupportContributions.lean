module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportCoordinates
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! # Individual point contributions to actual finite-support classes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original point-localization isomorphism for a finite support.
Source: Hatcher, Algebraic Topology, §2.2, relative Mayer--Vietoris. -/
def finiteSupportLocalizationEquiv (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hA : A.Finite) (n : ℕ) :=
  LinearEquiv.ofBijective (finiteSupportLocalization X A n)
    (finiteSupportLocalization_bijective X A hA n)

/-- Include one point-local class into the original relative group along a
finite support, assigning zero to all other point coordinates.
Source: Hatcher, Algebraic Topology, §2.2, excision and relative Mayer--Vietoris. -/
def finiteSupportContribution (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hA : A.Finite) (n : ℕ) (x : A) :
    RelativeHomology ℚ (TopPair.ofSubset (X := X) ({x.val} : Set X)ᶜ) n →ₗ[ℚ]
      RelativeHomology ℚ (TopPair.ofSubset (X := X) Aᶜ) n :=
  (finiteSupportLocalizationEquiv X A hA n).symm.toLinearMap.comp
    (LinearMap.single ℚ (fun y : A =>
      RelativeHomology ℚ (TopPair.ofSubset (X := X) ({y.val} : Set X)ᶜ) n) x)

/-- Every actual finite-support relative homology class is the sum of its
individual point contributions.
Source: Hatcher, Algebraic Topology, §2.2, excision and relative Mayer--Vietoris. -/
theorem finite_support_sum_contributions (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hA : A.Finite) [Fintype A] (n : ℕ)
    (c : RelativeHomology ℚ (TopPair.ofSubset (X := X) Aᶜ) n) :
    (∑ x : A, finiteSupportContribution X A hA n x (finiteSupportLocalization X A n c x)) = c := by
  let E := finiteSupportLocalizationEquiv X A hA n
  apply E.injective
  change E (∑ x : A, E.symm (Pi.single x (E c x))) = E c
  rw [map_sum]
  simp only [LinearEquiv.apply_symm_apply]
  exact LinearMap.sum_single_apply (fun x : A =>
    RelativeHomology ℚ (TopPair.ofSubset (X := X) ({x.val} : Set X)ᶜ) n) (E c)

#print axioms finiteSupportLocalizationEquiv
#print axioms finiteSupportContribution
#print axioms finite_support_sum_contributions
end HodgeLean.Foundations.Motives
