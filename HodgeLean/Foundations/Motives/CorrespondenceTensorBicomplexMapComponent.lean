module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafBicomplexMap

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor bicomplex map is the sectionwise tensor map in every bidegree. -/
theorem additiveTensorPresheafBicomplexMap_f_f (Y : TopCat.{0})
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') (i j : ℕ) :
    ((additiveTensorPresheafBicomplexMap Y f g).f i).f j =
      additiveTensorPresheafMap (f.f i) (g.f j) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  rfl

end HodgeLean.Foundations.Motives
