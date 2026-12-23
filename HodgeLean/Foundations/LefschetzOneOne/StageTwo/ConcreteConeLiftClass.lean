module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ConcreteCycleBoundary
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

@[expose] public section

/-! Literal cone classes of an ambient lift and its supported differential. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory CochainComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The positive punctured component and positive ambient differential determine the same actual cone homology class.
Source: Mathlib CochainComplex.mappingCone.inl_v_d; Bredon, Sheaf Theory, III.1. -/
theorem restrictionCone_cycle_lift_class
    {A B : CochainComplex AddCommGrpCat ℤ} (φ : A ⟶ B) (n : ℤ)
    (b : A.X n) (z : B.X n) (w : A.X (n + 1))
    (hb : φ.f n b = z) (hd : A.d n (n + 1) b = w)
    (x y : (mappingCone φ).cycles n)
    (hx : (mappingCone φ).iCycles n x = (mappingCone.inl φ).v (n + 1) n (by omega) w)
    (hy : (mappingCone φ).iCycles n y = (mappingCone.inr φ).f n z) :
    (mappingCone φ).homologyπ n x = (mappingCone φ).homologyπ n y := by
  apply homologyπ_eq_of_boundary (mappingCone φ) n x y
    (-((mappingCone.inl φ).v n (n - 1) (by omega) b))
  rw [hx, hy]
  have h := ConcreteCategory.congr_hom
    (mappingCone.inl_v_d φ n (n - 1) (n + 1) (by omega) (by omega)) b
  simp only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_sub,
    AddMonoidHom.sub_apply, hb, hd] at h
  change _ = (mappingCone φ).d (n - 1) n
    (-((mappingCone.inl φ).v n (n - 1) (by omega) b))
  rw [map_neg, h]
  abel

#print axioms restrictionCone_cycle_lift_class
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
