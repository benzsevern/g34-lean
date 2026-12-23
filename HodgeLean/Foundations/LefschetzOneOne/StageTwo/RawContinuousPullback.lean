module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicRawOneClass

@[expose] public section

/-! Actual raw singular cochain pullback along continuous maps between analytic subspaces. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A continuous map between actual open subspaces induces the literal dual singular chain map on raw cochains.
Source: Bredon, Sheaf Theory, III.1; Mathlib singularChainComplexFunctor. -/
def rawContinuousPullback (S T : TopCat.{0}) (U : Opens S) (V : Opens T)
    (f : C(U, V)) : openRawSingularCochainComplex ℚ T V ⟶
      openRawSingularCochainComplex ℚ S U := by
  let F : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)
  let g := F.map (TopCat.ofHom f)
  refine CochainComplex.ofHom (fun n => AddCommGrpCat.ofHom
    ((g.f n).hom.dualMap.toAddMonoidHom)) ?_
  intro n
  have hS : (openRawSingularCochainComplex ℚ S U).d n (n + 1) =
      (singularCochainCoboundary ℚ S n).app (Opposite.op U) :=
    congrArg (fun m => m.app (Opposite.op U)) (singularCochainPresheafComplex_d ℚ S n)
  have hT : (openRawSingularCochainComplex ℚ T V).d n (n + 1) =
      (singularCochainCoboundary ℚ T n).app (Opposite.op V) :=
    congrArg (fun m => m.app (Opposite.op V)) (singularCochainPresheafComplex_d ℚ T n)
  rw [hS, hT]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro c
  change OpenCochains ℚ T (Opposite.op V) n at c
  apply LinearMap.ext
  intro v
  change c ((g.f n).hom (((F.obj (TopCat.of U)).d (n + 1) n).hom v)) =
    c (((F.obj (TopCat.of V)).d (n + 1) n).hom ((g.f (n + 1)).hom v))
  exact (congrArg (fun k => c (k.hom v)) (g.comm (n + 1) n)).symm

#print axioms rawContinuousPullback
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
