module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionDualReplacement
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Simplicial

@[expose] public section

/-! # Barycentric dual chains of arbitrary singular two-chains -/

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T]

/-- Extend a prescribed value on each singular simplex linearly to chains. -/
def singularChainLift (n : ℕ) {M : Type} [AddCommGroup M] [Module ℤ M]
    (f : (TopCat.toSSet.obj (TopCat.of T)).obj
      (Opposite.op (SimplexCategory.mk n)) → M) :
    Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) n →ₗ[ℤ] M :=
  ((TopCat.toSSet.obj (TopCat.of T)).isColimitChainComplexXCofan
    (ModuleCat.of ℤ ℤ) n |>.desc
      (Cofan.mk (ModuleCat.of ℤ M) fun x ↦
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (f x)))).hom

@[simp]
theorem singularChainLift_simplex (n : ℕ) {M : Type} [AddCommGroup M] [Module ℤ M]
    (f : (TopCat.toSSet.obj (TopCat.of T)).obj
      (Opposite.op (SimplexCategory.mk n)) → M) (σ) :
    singularChainLift n f (Simplicial.chainOfSimplex ℤ σ) = f σ := by
  have hf : (TopCat.toSSet.obj (TopCat.of T)).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) σ ≫ ModuleCat.ofHom (singularChainLift n f) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (f σ)) :=
    (TopCat.toSSet.obj (TopCat.of T)).isColimitChainComplexXCofan
      (ModuleCat.of ℤ ℤ) n |>.fac
        (Cofan.mk (ModuleCat.of ℤ M) fun x ↦
          ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (f x))) (Discrete.mk σ)
  have h := ConcreteCategory.congr_hom hf (1 : ℤ)
  simpa only [Simplicial.chainOfSimplex, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    one_smul] using h

end HodgeLean.Foundations.Program.G34Native
