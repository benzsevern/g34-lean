module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalDefs

@[expose] public section

/-! Final assembly statements with open auxiliary bodies. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

/-- Rank of the transported rational Weil subspace.
Source: van Geemen, LNM 1594, §4.2; cq8_weilClassOf_finrank. -/
theorem cqa_weilAt_finrank (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (hW : letI := (finiteBetti_abelian X).finite 1; W.IsWeilType)
    (n : ℕ) (hk : 2 * Module.finrank ℂ
      ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure X).H (1, 0)) = n)
    (hX : 0 < TopologicalSpace.dim X.left) :
    Module.finrank ℚ (cqa_weilAt X W hW n hk) = 2 := by
  unfold cqa_weilAt
  rw [LinearEquiv.finrank_map_eq]
  exact cq8_weilClassOf_finrank (finiteBetti_abelian X) (spec_bettiDeRhamIso_abelian X)
    (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)
    (by norm_num : (0 : ℚ) < 3) W hW hX

/-- A positive-dimensional factor has a nonzero rational Weil class in the specified degree.
Source: cq8_weilClassOf_finrank and Submodule.exists_mem_ne_zero_of_ne_bot. -/
theorem cqa_weilAt_exists_ne_zero (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (hW : letI := (finiteBetti_abelian X).finite 1; W.IsWeilType)
    (n : ℕ) (hk : 2 * Module.finrank ℂ
      ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure X).H (1, 0)) = n)
    (hX : 0 < TopologicalSpace.dim X.left) :
    ∃ v ∈ cqa_weilAt X W hW n hk, v ≠ 0 := by
  have hr := cqa_weilAt_finrank X W hW n hk hX
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro he
  rw [he, finrank_bot] at hr
  norm_num at hr

end HodgeLean.Foundations.Program
