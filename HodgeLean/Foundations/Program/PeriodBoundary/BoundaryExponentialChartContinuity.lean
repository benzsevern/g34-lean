module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFlagActionContinuity

@[expose] public section

/-! # Joint continuity of exponential perturbations of nilpotent charts -/
noncomputable section
open Module Set Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

/-- A nilpotent exponential perturbation of a cell depends continuously on
both its matrix and the cell coordinate.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.14)--(8.16);
the finite exponential and continuity of invertible actions on flags. -/
theorem boundary_continuous_exp_cell {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {f : ℤ → ℕ} {C : d1b_Flag V} (hC : C ∈ d1b_CompactDual n Q f) (G₀ : d1b_Flag V) :
    Continuous (Y := d1b_Flag V) (fun t : {a : MatV // IsNilpotent ((d1b_endCoord V).symm a)} × d1b_nilCoord Q C ↦
      (fun p ↦ (d1b_cell G₀ (t.2 : _) p).map
        (e1_expNil ((d1b_endCoord V).symm t.1.val)) : d1b_Flag V)) := by
  have hX : Continuous fun t :
      {a : MatV // IsNilpotent ((d1b_endCoord V).symm a)} × d1b_nilCoord Q C ↦
      PeriodDomainGeometryGeo_theta V ((d1b_endCoord V).symm t.1.val) :=
    PeriodDomainGeometryGeo_continuous_theta_endCoord.comp
      (continuous_subtype_val.comp continuous_fst)
  have hXm : Continuous fun t :
      {a : MatV // IsNilpotent ((d1b_endCoord V).symm a)} × d1b_nilCoord Q C ↦
      PeriodDomainGeometryGeo_theta V (-((d1b_endCoord V).symm t.1.val)) := by
    simp only [map_neg]
    exact hX.neg
  exact boundary_continuous_flag_map
    (X := {a : MatV // IsNilpotent ((d1b_endCoord V).symm a)} × d1b_nilCoord Q C)
    (fun t ↦ e1_expNil ((d1b_endCoord V).symm t.1.val))
    (fun t ↦ e1_expNil (-((d1b_endCoord V).symm t.1.val)))
    (fun t ↦ d1b_cell G₀ (t.2 : _))
    (PeriodDomainGeometryGeo_continuous_theta_expNil hX)
    (PeriodDomainGeometryGeo_continuous_theta_expNil hXm)
    ((PeriodDomainGeometryGeo_continuous_cell hC G₀).comp continuous_snd)
    (fun t ↦ PeriodDomainGeometryGeo_expNil_neg_mul t.1.property)
    (fun t ↦ PeriodDomainGeometryGeo_expNil_mul_neg t.1.property)

#print axioms boundary_continuous_exp_cell
end HodgeLean.Foundations.Program
