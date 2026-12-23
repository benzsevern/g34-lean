module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCochainExt
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain

@[expose] public section

/-! # The actual singular zero augmentation is the existing cup unit cochain
-/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The zero-chain augmentation used by the actual sheaf model is the original Alexander--Whitney unit. -/
theorem singularOpenZeroAugmentation_eq_unit (R : Type) [CommRing R] (Y : TopCat.{0})
    (U : (Opens Y)ᵒᵖ) :
    (AlgebraicTopology.Singular.openZeroAugmentation R Y U).hom =
      HodgeLean.Foundations.Singular.unitCochain (R := R) ((Opens.toTopCat Y).obj U.unop) := by
  apply singularCochain_ext_simplex R ((Opens.toTopCat Y).obj U.unop) 0
  intro σ
  rw [HodgeLean.Foundations.Singular.unitCochain_apply_simplex]
  have h := congrArg (fun f => f.hom 1)
    (AlgebraicTopology.Singular.ιChainComplex_comp_simplicialZeroAugmentation R
      (TopCat.toSSet.obj ((Opens.toTopCat Y).obj U.unop)) σ)
  exact h

end HodgeLean.Foundations.Motives
