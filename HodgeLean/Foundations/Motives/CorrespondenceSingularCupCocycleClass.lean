module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupCocycle

@[expose] public section

/-! # Evaluation of the retained singular cup on cocycle classes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The retained singular cup sends classes of cocycles to the class of their actual cochain cup. -/
theorem singularCupCocycle_class (R : Type) [CommRing R] (Y : TopCat.{0}) (p q : ℕ)
    (a : Cocycle R (TopCat.toSSet.obj Y) p) (b : Cocycle R (TopCat.toSSet.obj Y) q) :
    HodgeLean.Foundations.Singular.cup Y rfl
      (HodgeLean.Foundations.Singular.cohomologyClass Y p a)
      (HodgeLean.Foundations.Singular.cohomologyClass Y q b) =
    HodgeLean.Foundations.Singular.cohomologyClass Y (p + q) (singularCupCocycle R Y p q a b) := by
  unfold HodgeLean.Foundations.Singular.cup HodgeLean.Foundations.Singular.cohomologyClass
  dsimp only [LinearMap.comp, LinearEquiv.toLinearMap, DFunLike.coe,
    LinearMap.instFunLike]
  simp only [LinearMap.toFun_eq_coe]
  erw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  erw [EquivLike.coe_apply, LinearEquiv.symm_apply_apply]
  rfl

end HodgeLean.Foundations.Motives
