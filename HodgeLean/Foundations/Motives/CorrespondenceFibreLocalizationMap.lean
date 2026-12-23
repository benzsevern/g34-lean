module

public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.QuotientDuality.LocalOrientationNaturality

@[expose] public section

/-! # Actual localization of pushforward at a whole fibre
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The original map of pairs from the complement of a whole fibre to a
point complement in the target.
Source: Hatcher, Algebraic Topology, §2.2, local degree. -/
def fibreComplementPairMap {X Y : TopCat.{0}} (f : X ⟶ Y) (y : Y) :
    TopPair.ofSubset (X := X) (f ⁻¹' ({y} : Set Y))ᶜ ⟶ pointComplementPair y :=
  TopPair.ofHom f
    (TopCat.ofHom ⟨fun z => ⟨f z.val, z.property⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

/-- Pushforward localized at a target point is the actual relative map on its
whole source fibre, with the original ambient homology class retained.
Source: Hatcher, Algebraic Topology, §2.2, Proposition 2.30. -/
theorem fibre_localization_pushforward {X Y : TopCat.{0}} (f : X ⟶ Y) (y : Y)
    (n : ℕ) (c : Homology ℚ X n) :
    relativeHomologyMap ℚ n (fibreComplementPairMap f y)
      ((relativeHomologyProjection ℚ
        (TopPair.ofSubset (X := X) (f ⁻¹' ({y} : Set Y))ᶜ) n).hom c) =
      localOrientation Y n (homologyMap ℚ n f c) y :=
  relativeHomologyProjection_map n (fibreComplementPairMap f y) c

#print axioms fibreComplementPairMap
#print axioms fibre_localization_pushforward
end HodgeLean.Foundations.Motives
