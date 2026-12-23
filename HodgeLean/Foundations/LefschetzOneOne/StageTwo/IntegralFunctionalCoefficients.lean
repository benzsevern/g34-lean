module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralFunctionalCochains

@[expose] public section

/-! Literal changes of coefficients on integral functional cochains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- A coefficient homomorphism acts by postcomposition on integral functional cochains.
Source: Hatcher, Algebraic Topology, §3.1. -/
def functionalCoefficientMap (C : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    {A B : ModuleCat.{0} ℤ} (f : A ⟶ B) :
    functionalCochains C A ⟶ functionalCochains C B where
  f n := ModuleCat.ofHom
    { toFun := fun φ => f.hom.comp φ
      map_add' := by intros; ext; simp
      map_smul' := by
        intro m φ
        apply LinearMap.ext
        intro x
        change f.hom (m • φ x) = m • f.hom (φ x)
        exact map_zsmul f.hom.toAddMonoidHom m (φ x) }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    rfl

#print axioms functionalCoefficientMap
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
