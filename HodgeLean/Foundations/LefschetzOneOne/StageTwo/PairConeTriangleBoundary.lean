module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PairConeBoundaryCocycle

@[expose] public section

/-! The actual mapping-cone triangle in logarithmic boundary coordinates. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Composition with the actual mapping-cone triangle boundary is the specified negative cone-projection cocycle.
Source: Mathlib CochainComplex.mappingCone.triangle and HomComplex.Cocycle.equivHomShift. -/
theorem pairConeBoundaryCocycle_triangle
    {C : Type*} [Category* C] [Abelian C]
    {A B I : CochainComplex C ℤ} (φ : A ⟶ B) {n : ℤ} (z : Cocycle A I n) :
    Cocycle.equivHomShift
      ((mappingCone.triangle φ).mor₃ ≫
        (Cocycle.equivHomShift.symm z)⟦(1 : ℤ)⟧' ≫
        (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) n 1 (n + 1) rfl).inv.app I) =
      pairConeBoundaryCocycle φ z := by
  ext p q hpq
  subst q
  simp [Cocycle.equivHomShift_apply, Cocycle.equivHomShift_symm_apply,
    Cocycle.rightUnshift, Cocycle.rightShift, Cochain.rightUnshift,
    Cochain.rightShift, mappingCone.triangle, pairConeBoundaryCocycle,
    Cochain.comp, Cochain.ofHom, Cochain.ofHoms, Cocycle.homOf,
    HomologicalComplex.comp_f, shiftFunctor_map_f', shiftFunctorAdd'_inv_app_f', shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq, add_assoc]
  congr 1
  exact Cochain.v_comp_XIsoOfEq_hom z.1 (p + 1) (p + 1 + n) (p + (n + 1)) rfl (by omega)

#print axioms pairConeBoundaryCocycle_triangle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
