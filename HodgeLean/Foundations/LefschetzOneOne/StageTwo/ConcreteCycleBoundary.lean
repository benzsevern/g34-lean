module

public import Mathlib.Algebra.Homology.ConcreteCategory

@[expose] public section

/-! Literal boundary differences of cycles in complexes of abelian groups. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Two actual cycles whose difference is a literal differential have the same homology projection.
Source: Mathlib HomologicalComplex.toCycles_comp_homologyπ. -/
theorem homologyπ_eq_of_boundary (K : CochainComplex AddCommGrpCat ℤ) (n : ℤ)
    (x y : K.cycles n) (b : K.X (n - 1))
    (hb : K.iCycles n x - K.iCycles n y = K.d (n - 1) n b) :
    K.homologyπ n x = K.homologyπ n y := by
  have hxy : x - y = K.toCycles (n - 1) n b := by
    apply (AddCommGrpCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    rw [map_sub]
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
    exact hb
  apply sub_eq_zero.mp
  rw [← map_sub, hxy, ← ConcreteCategory.comp_apply,
    HomologicalComplex.toCycles_comp_homologyπ]
  rfl

#print axioms homologyπ_eq_of_boundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
