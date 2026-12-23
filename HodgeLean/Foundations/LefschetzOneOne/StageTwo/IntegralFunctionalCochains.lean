module

public import HodgeConjecture.Definitions.Algebra.Homology.LinearDual
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FiniteCocycleDenominators

@[expose] public section

/-! Functional cochains on actual integral chain complexes. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Integral-linear functionals with values in an integral module form a cochain complex.
Source: Hatcher, Algebraic Topology, §3.1. -/
def functionalCochains (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (A : ModuleCat.{0} ℤ) :
    CochainComplex (ModuleCat.{0} ℤ) ℕ where
  X n := ModuleCat.of ℤ (C.X n →ₗ[ℤ] A)
  d i j := ModuleCat.ofHom
    { toFun := fun φ => φ.comp (C.d j i).hom
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ (C.d j i x) = 0
    rw [C.shape j i (by simpa using hij)]
    exact map_zero φ
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ (C.d j i (C.d k j x)) = 0
    have h : C.d j i (C.d k j x) = 0 :=
      congrArg (fun f : C.X k ⟶ C.X i => f x) (C.d_comp_d k j i)
    rw [h, map_zero]

#print axioms functionalCochains
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
