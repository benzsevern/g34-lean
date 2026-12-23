module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeProductChains
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

@[expose] public section

/-! # Actual relative product pairs under original maps of pairs
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual product map on the original ambient and subspace factors.
Source: Hatcher, Algebraic Topology, §§2.1 and 3.2, maps of pairs. -/
def rightProductPairMap (X : TopCat.{0}) {P Q : TopPair.{0}} (f : P ⟶ Q) :
    rightProductPair X P ⟶ rightProductPair X Q :=
  TopPair.ofHom
    (HodgeLean.Foundations.Singular.topologicalProductMap (𝟙 X) (TopPair.Hom.fst f))
    (HodgeLean.Foundations.Singular.topologicalProductMap (𝟙 X) (TopPair.Hom.snd f)) (by
      ext a : 1
      apply Prod.ext
      · rfl
      · exact ConcreteCategory.congr_hom (TopPair.Hom.w f) a.2)

end HodgeLean.Foundations.Motives
