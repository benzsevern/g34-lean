module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainDescent

@[expose] public section

/-! The actual first raw singular coboundary in literal simplex face order. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw zero-cochain coboundary evaluates on a one-simplex as face zero minus face one.
Source: Bredon, Sheaf Theory, III.1; Mathlib SSet.ιChainComplex_d. -/
theorem rawZeroCoboundary_faces (T : TopCat.{0}) (U : Opens T)
    (f : OpenCochains ℚ T (Opposite.op U) 0)
    (σ : OpenSimplex T (Opposite.op U) 1) :
    singularCochainToSimplexFunction ℚ T (Opposite.op U) 1
        ((singularCochainCoboundary ℚ T 0).app (Opposite.op U) f) σ =
      singularCochainToSimplexFunction ℚ T (Opposite.op U) 0 f
          ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 0 σ) -
        singularCochainToSimplexFunction ℚ T (Opposite.op U) 0 f
          ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 1 σ) := by
  let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj U)
  have h := SSet.ιChainComplex_d (X := S) (R := ModuleCat.of ℚ ℚ) σ
  change S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
      (S.chainComplex (ModuleCat.of ℚ ℚ)).d 1 0 =
    ∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ i σ) at h
  erw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_one_smul, ← sub_eq_add_neg] at h
  have he := congrArg
    (fun (k : ModuleCat.of ℚ ℚ ⟶ (S.chainComplex (ModuleCat.of ℚ ℚ)).X 0) =>
      f (k.hom (1 : ℚ))) h
  change _ = f ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 0 σ) -
    S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 1 σ)).hom 1) at he
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply] at he
  erw [f.map_sub] at he
  exact he

#print axioms rawZeroCoboundary_faces
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
