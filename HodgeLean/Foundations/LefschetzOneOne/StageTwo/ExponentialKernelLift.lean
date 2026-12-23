module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialKernelLocalIntegers
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegerInclusionFactorization
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ExponentialIntegerZero
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.Topology.Sheaves.LocallySurjective

@[expose] public section

/-! Actual local integer lifts into the kernel of the fixed normalized exponential. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The literal integral inclusion, factored through the actual exponential kernel.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorem 11.30. -/
def exponentialKernelLift (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of ℤ) ⟶
      Limits.kernel (exponential X) :=
  Limits.kernel.lift (exponential X) (integerInclusion X) (integerInclusion_exponential_zero X)

/-- Actual local integer representatives lift every section of the actual exponential kernel. -/
theorem exponentialKernelLift_locallySurjective (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    CategoryTheory.Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) (exponentialKernelLift X).hom := by
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let P := (Functor.const (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
  let K := Limits.kernel (exponential X)
  let ι := Limits.kernel.ι (exponential X)
  have : Mono ι := inferInstance
  have : Mono ι.hom := CategoryTheory.presheaf_mono_of_mono _ _ ι
  apply (TopCat.Presheaf.isLocallySurjective_iff (exponentialKernelLift X).hom).mpr
  intro U k x hx
  let f := ι.hom.app (Opposite.op U) k
  have hzero : (exponential X).hom.app (Opposite.op U) f = 0 := by
    have h := congrArg (fun g : K ⟶ unitSheaf (f4_analytification X).atlas.holSheafRing =>
      g.hom.app (Opposite.op U) k) (Limits.kernel.condition (exponential X))
    exact h
  obtain ⟨V, hVU, hxV, n, hf⟩ := exponentialKernel_local_integer X U f hzero ⟨x, hx⟩
  let c := (toSheafify J P).app (Opposite.op V) n
  refine ⟨V, hVU, ⟨c, ?_⟩, hxV⟩
  apply AddCommGrpCat.injective_of_mono (ι.hom.app (Opposite.op V))
  have hlift := congrArg (fun g => g.hom.app (Opposite.op V) c)
    (Limits.kernel.lift_ι (exponential X) (integerInclusion X) (integerInclusion_exponential_zero X))
  change ι.hom.app (Opposite.op V) ((exponentialKernelLift X).hom.app (Opposite.op V) c) =
    (integerInclusion X).hom.app (Opposite.op V) c at hlift
  have hconst := congrArg (fun g : P ⟶ (holomorphicSheaf X).obj => g.app (Opposite.op V) n)
    (integerInclusion_factorization X)
  change (integerInclusion X).hom.app (Opposite.op V) c =
    (integerConstantPresheafMap X).app (Opposite.op V) n at hconst
  calc
    _ = (integerInclusion X).hom.app (Opposite.op V) c := hlift
    _ = (integerConstantPresheafMap X).app (Opposite.op V) n := hconst
    _ = (holomorphicSheaf X).obj.map (homOfLE hVU).op f := hf.symm
    _ = _ := (NatTrans.naturality_apply ι.hom (homOfLE hVU).op k).symm

#print axioms exponentialKernelLift_locallySurjective
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
