module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechTotalComparison
public import HodgeLean.Foundations.Library.BaseChange.OrderedCechRowTotal
public import HodgeLean.Foundations.Library.BaseChange.NativeCechHomology
public import HodgeLean.Foundations.Library.BaseChange.DoubleCechSwap
public import HodgeLean.Foundations.Library.BaseChange.ExtendBicomplexFlip
public import Mathlib.Algebra.Homology.TotalComplexSymmetry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K L : Y.OrderedAffineCover)

/-- Exchange the original intersection factors in the integer-degree bicomplex. -/
def doubleCechSwapIso :
    (doubleCechBicomplex g M K L).flip ≅ doubleCechBicomplex g M L K :=
  HodgeLean.Foundations.Library.BaseChange.extendNatBicomplexFlipIso _ ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor
      (CochainComplex (ModuleCat.{u} A) ℤ)).mapIso
      (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapHomologicalComplex
        (ComplexShape.up ℕ)).mapIso (doubleCechSwapNatIso g M K L))

/-- Total symmetry inserts the usual sign when the two Čech directions are exchanged.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
def doubleCechTotalSwapIso :
    (doubleCechBicomplex g M K L).total (ComplexShape.up ℤ) ≅
      (doubleCechBicomplex g M L K).total (ComplexShape.up ℤ) :=
  ((doubleCechBicomplex g M K L).totalFlipIso (ComplexShape.up ℤ)).symm ≪≫
    HomologicalComplex₂.total.mapIso (doubleCechSwapIso g M K L) (ComplexShape.up ℤ)

/-- The native positive cohomology maps to the actual augmented double Čech total.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
def orderedCechToDoubleTotalHomologyEquiv [IsSeparated g] [M.IsQuasicoherent] (q : ℕ) :
    (toOModulePresheaf g M).HSucc K q ≃ₗ[A]
      ((doubleCechBicomplex g M K L).total (ComplexShape.up ℤ)).homology ((q : ℤ) + 1) := by
  letI := doubleCechAugmentation_total_quasiIso g M K L
  exact (orderedCechComplexHSuccEquiv g M K q).trans
    (((HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ)
      ((q : ℤ) + 1)).mapIso (orderedCechRowTotalIso g M K).symm).toLinearEquiv.trans
        (isoOfQuasiIsoAt
          (HomologicalComplex₂.total.map (doubleCechAugmentation g M K L)
            (ComplexShape.up ℤ)) ((q : ℤ) + 1)).toLinearEquiv)

/-- Positive native Čech cohomology is independent of the ordered affine cover.
Source: Hartshorne, Algebraic Geometry, III.4.5. -/
theorem orderedAffineCover_positive_cohomology_equiv
    {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) [IsSeparated g]
    (M : Y.Modules) [M.IsQuasicoherent]
    (K L : Y.OrderedAffineCover) (q : ℕ) :
    Nonempty ((toOModulePresheaf g M).HSucc K q ≃ₗ[A]
      (toOModulePresheaf g M).HSucc L q) := by
  exact ⟨(orderedCechToDoubleTotalHomologyEquiv g M K L q).trans
    (((HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ)
      ((q : ℤ) + 1)).mapIso (doubleCechTotalSwapIso g M K L)).toLinearEquiv.trans
        (orderedCechToDoubleTotalHomologyEquiv g M L K q).symm)⟩

#print axioms doubleCechSwapIso
#print axioms doubleCechTotalSwapIso
#print axioms orderedCechToDoubleTotalHomologyEquiv
#print axioms orderedAffineCover_positive_cohomology_equiv
end AlgebraicGeometry.Scheme.Modules
