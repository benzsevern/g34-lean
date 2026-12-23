module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainDescent

@[expose] public section

/-! The actual first raw singular coboundary in literal simplex face order. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual raw one-cochain coboundary evaluates on a two-simplex as face zero minus face one plus face two.
Source: Bredon, Sheaf Theory, III.1; Mathlib SSet.ιChainComplex_d. -/
theorem rawOneCoboundary_faces (T : TopCat.{0}) (U : Opens T)
    (f : OpenCochains ℚ T (Opposite.op U) 1)
    (σ : OpenSimplex T (Opposite.op U) 2) :
    singularCochainToSimplexFunction ℚ T (Opposite.op U) 2
        ((singularCochainCoboundary ℚ T 1).app (Opposite.op U) f) σ =
      singularCochainToSimplexFunction ℚ T (Opposite.op U) 1 f
          ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 0 σ) -
        singularCochainToSimplexFunction ℚ T (Opposite.op U) 1 f
          ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 1 σ) +
        singularCochainToSimplexFunction ℚ T (Opposite.op U) 1 f
          ((TopCat.toSSet.obj ((Opens.toTopCat T).obj U)).δ 2 σ) := by
  let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj U)
  have h := SSet.ιChainComplex_d (X := S) (R := ModuleCat.of ℚ ℚ) σ
  change S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
      (S.chainComplex (ModuleCat.of ℚ ℚ)).d 2 1 =
    ∑ i : Fin 3, (-1 : ℤ) ^ i.val •
      S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ i σ) at h
  erw [Fin.sum_univ_three] at h
  change S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
      (S.chainComplex (ModuleCat.of ℚ ℚ)).d 2 1 =
    ((-1 : ℤ)^0 • S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 0 σ) +
      (-1 : ℤ)^1 • S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 1 σ)) +
      (-1 : ℤ)^2 • S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 2 σ) at h
  simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_one_smul,
    ← sub_eq_add_neg] at h
  have he := congrArg
    (fun (k : ModuleCat.of ℚ ℚ ⟶ (S.chainComplex (ModuleCat.of ℚ ℚ)).X 1) =>
      f (k.hom (1 : ℚ))) h
  change _ = f ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 0 σ) -
    S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 1 σ) +
      S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 2 σ)).hom 1) at he
  simp only [ModuleCat.hom_sub, ModuleCat.hom_add, LinearMap.sub_apply, LinearMap.add_apply] at he
  let a := (S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 0 σ)).hom (1 : ℚ)
  let b := (S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 1 σ)).hom (1 : ℚ)
  let c := (S.ιChainComplex (R := ModuleCat.of ℚ ℚ) (S.δ 2 σ)).hom (1 : ℚ)
  have hs : f (a - b + c) = f a - f b + f c :=
    (f.map_add (a - b) c).trans (congrArg (fun r => r + f c) (f.map_sub a b))
  exact he.trans hs

#print axioms rawOneCoboundary_faces
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
