module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCupEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCochainProductDifferential
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

/-! # The signed differential of actual singular presheaf multiplication
-/
noncomputable section
open CategoryTheory TopologicalSpace AlgebraicTopology.Simplicial
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual Alexander--Whitney presheaf multiplication satisfies the total-complex Leibniz identity. -/
theorem singularCochainPresheafProductOf_differential (R : Type) [CommRing R] (Y : TopCat.{0})
    (p q : ℕ) :
    singularCochainPresheafProductOf R Y (rfl : p + q = p + q) ≫
        AlgebraicTopology.Singular.singularCochainCoboundary R Y (p + q) =
      ((-1 : ℤˣ) ^ p) •
        (additiveTensorPresheafMap (𝟙 (AlgebraicTopology.Singular.singularCochainPresheaf R Y p))
          (AlgebraicTopology.Singular.singularCochainCoboundary R Y q) ≫
          singularCochainPresheafProductOf R Y (by omega : p + (q + 1) = p + q + 1)) +
      (additiveTensorPresheafMap (AlgebraicTopology.Singular.singularCochainCoboundary R Y p)
          (𝟙 (AlgebraicTopology.Singular.singularCochainPresheaf R Y q)) ≫
          singularCochainPresheafProductOf R Y (by omega : (p + 1) + q = p + q + 1)) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change coboundary R (p + q) (singularCochainProductOf R ((Opens.toTopCat Y).obj U.unop) rfl a b) =
    ((-1 : ℤˣ) ^ p) • singularCochainProductOf R ((Opens.toTopCat Y).obj U.unop)
      (by omega : p + (q + 1) = p + q + 1) a (coboundary R q b) +
    singularCochainProductOf R ((Opens.toTopCat Y).obj U.unop)
      (by omega : (p + 1) + q = p + q + 1) (coboundary R p a) b
  exact singularCochainProductOf_differential R ((Opens.toTopCat Y).obj U.unop) p q a b

end HodgeLean.Foundations.Motives
