module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralFunctionalCoefficients

@[expose] public section

/-! Precomposition of integral functional cochains with chain maps. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Precomposition retains the actual integral chain map in every degree. -/
def functionalPrecomp {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : K ⟶ L) (A : ModuleCat.{0} ℤ) :
    functionalCochains L A ⟶ functionalCochains K A where
  f n := ModuleCat.ofHom
    { toFun := fun φ => φ.comp (f.f n).hom
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change (L.X i →ₗ[ℤ] A) at φ
    apply LinearMap.ext
    intro x
    exact congrArg φ (ConcreteCategory.congr_hom (f.comm j i) x).symm

/-- Chain precomposition and literal coefficient postcomposition commute. -/
theorem functionalPrecomp_coefficients {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : K ⟶ L) {A B : ModuleCat.{0} ℤ} (g : A ⟶ B) :
    functionalCoefficientMap L g ≫ functionalPrecomp f B =
      functionalPrecomp f A ≫ functionalCoefficientMap K g := rfl

#print axioms functionalPrecomp_coefficients
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
