module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FunctionalOpenCoordinates
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularSimplexCoboundary

@[expose] public section

/-! Integral boundaries evaluated by coefficient-valued functionals. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
open scoped Simplicial
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- An integral functional evaluates the actual boundary by its alternating simplex values. -/
theorem functional_boundary_eval (R : Type) [CommRing R] (X : TopCat.{0})
    (U : (Opens X)ᵒᵖ) (n : ℕ) (φ : OpenChains ℤ X U n →ₗ[ℤ] R)
    (s : OpenSimplex X U (n + 1)) :
    φ (((openSingularChainComplexFunctor ℤ X).obj U.unop).d (n + 1) n
      (singularChainOfSimplex ℤ X U (n + 1) s)) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
        φ (singularChainOfSimplex ℤ X U n
          ((TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).δ j s)) := by
  let T := TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)
  have h := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_d T (ModuleCat.of ℤ ℤ) s) (1 : ℤ)
  change φ (((T.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n)
    ((T.ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom 1)) = _
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  change φ ((∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
    T.ιChainComplex (R := ModuleCat.of ℤ ℤ) (T.δ j s)).hom 1) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change φ (((-1 : ℤ) ^ j.val) •
    ((T.ιChainComplex (R := ModuleCat.of ℤ ℤ) (T.δ j s)).hom 1)) =
    ((-1 : ℤ) ^ j.val) • φ ((T.ιChainComplex (R := ModuleCat.of ℤ ℤ) (T.δ j s)).hom 1)
  exact map_zsmul φ ((-1 : ℤ) ^ j.val) _

#print axioms functional_boundary_eval
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
