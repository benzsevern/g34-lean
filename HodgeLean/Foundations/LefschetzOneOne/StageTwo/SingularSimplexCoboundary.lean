module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SingularPresheafCoefficients

@[expose] public section

/-! Coboundary evaluated on a basis simplex. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace Opposite
open scoped Simplicial
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The actual singular coboundary is the alternating sum of the simplex face values.
Source: Hatcher, Algebraic Topology, §3.1. -/
theorem simplexFunction_coboundary (R : Type) [CommRing R] (X : TopCat.{0})
    (U : (Opens X)ᵒᵖ) (n : ℕ) (φ : OpenCochains R X U n)
    (s : OpenSimplex X U (n + 1)) :
    singularCochainToSimplexFunction R X U (n + 1)
      ((singularCochainCoboundary R X n).app U φ) s =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
        singularCochainToSimplexFunction R X U n φ
          ((TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).δ j s) := by
  let T := TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)
  have h := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_d T (ModuleCat.of R R) s) (1 : R)
  change φ (((T.chainComplex (ModuleCat.of R R)).d (n + 1) n)
    ((T.ιChainComplex (R := ModuleCat.of R R) s).hom 1)) = _
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  change φ ((∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
    T.ιChainComplex (R := ModuleCat.of R R) (T.δ j s)).hom 1) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change φ (((-1 : ℤ) ^ j.val) •
    ((T.ιChainComplex (R := ModuleCat.of R R) (T.δ j s)).hom 1)) =
    ((-1 : ℤ) ^ j.val) • φ ((T.ιChainComplex (R := ModuleCat.of R R) (T.δ j s)).hom 1)
  exact map_zsmul φ ((-1 : ℤ) ^ j.val) _

#print axioms simplexFunction_coboundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
