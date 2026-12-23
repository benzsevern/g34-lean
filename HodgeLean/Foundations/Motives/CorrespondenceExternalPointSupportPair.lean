module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeExternalCup
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClass

@[expose] public section

/-! # Literal point-complement comparisons for external point supports -/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The identity ambient map compares the product point complement with the
complement of the intersection of the two original point supports. -/
def externalPointSupportPair (X Y : TopCat.{0}) [T1Space X] [T1Space Y] (x : X) (y : Y) :
    pointComplementPair (x, y) ⟶
    TopPair.ofSubset (X := TopCat.of (X × Y))
      (((⟨{x}, isClosed_singleton⟩ : Closeds X).preimage
          (continuous_fst : Continuous (Prod.fst : X × Y → X)) ⊓
        (⟨{y}, isClosed_singleton⟩ : Closeds Y).preimage
          (continuous_snd : Continuous (Prod.snd : X × Y → Y)) : Closeds (X × Y)) : Set (X × Y))ᶜ :=
  TopPair.ofSubsetHom (𝟙 _) (by
    intro z hz h
    exact hz (Prod.ext h.1 h.2))

end HodgeLean.Foundations.Motives
