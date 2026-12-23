module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalLinear

@[expose] public section

/-! Rational descent and degree transport for the Weil subspaces. -/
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

theorem cqa_cast_comp (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {i j k : ℕ} (hij : i = j) (hjk : j = k) :
    (HQ.castEquiv X hjk).toLinearMap ∘ₗ (HQ.castEquiv X hij).toLinearMap =
      (HQ.castEquiv X (hij.trans hjk)).toLinearMap := by
  subst j
  subst k
  rfl

theorem cqa_wedge_degree_transport (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S T : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (m n : ℕ) (h : m = n) :
    (Submodule.comap (HodgeBlocks.complexifyWedge m)
      ((LinearMap.range (exteriorPower.map m S.subtype) ⊔
        LinearMap.range (exteriorPower.map m T.subtype)).restrictScalars ℚ)).map
      ((HQ.castEquiv X h).toLinearMap ∘ₗ (cupProductOf X).cupWedgeMap m) =
    (Submodule.comap (HodgeBlocks.complexifyWedge n)
      ((LinearMap.range (exteriorPower.map n S.subtype) ⊔
        LinearMap.range (exteriorPower.map n T.subtype)).restrictScalars ℚ)).map
      ((cupProductOf X).cupWedgeMap n) := by
  subst n
  rfl

theorem cqa_weilAt_explicit (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (hW : letI := (finiteBetti_abelian X).finite 1; W.IsWeilType)
    (n : ℕ) (hk : 2 * Module.finrank ℂ
      ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure X).H (1, 0)) = n) :
    cqa_weilAt X W hW n hk =
    (Submodule.comap (HodgeBlocks.complexifyWedge n)
      ((LinearMap.range (exteriorPower.map n W.Vs.subtype) ⊔
        LinearMap.range (exteriorPower.map n W.Vsbar.subtype)).restrictScalars ℚ)).map
      ((cupProductOf X).cupWedgeMap n) := by
  letI := (finiteBetti_abelian X).finite 1
  let k := Module.finrank ℂ ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure X).H (1, 0))
  change (Submodule.map (HQ.castEquiv X hk).toLinearMap
    (Submodule.map ((HQ.castEquiv X (two_mul k).symm).toLinearMap ∘ₗ
      (cupProductOf X).cupWedgeMap (k + k))
      (Submodule.comap (HodgeBlocks.complexifyWedge (k + k))
        ((LinearMap.range (exteriorPower.map (k + k) W.Vs.subtype) ⊔
          LinearMap.range (exteriorPower.map (k + k) W.Vsbar.subtype)).restrictScalars ℚ)))) = _
  rw [← Submodule.map_comp, ← LinearMap.comp_assoc, cqa_cast_comp]
  exact cqa_wedge_degree_transport X W.Vs W.Vsbar (k + k) n ((two_mul k).symm.trans hk)

theorem cqa_weilAt_mem_iff (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (hW : letI := (finiteBetti_abelian X).finite 1; W.IsWeilType)
    (n : ℕ) (hk : 2 * Module.finrank ℂ
      ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure X).H (1, 0)) = n) (z : HQ X n) :
    z ∈ cqa_weilAt X W hW n hk ↔
      (1 : ℂ) ⊗ₜ[ℚ] z ∈ cqa_line X n W.Vs ⊔ cqa_line X n W.Vsbar := by
  letI := (finiteBetti_abelian X).finite 1
  rw [cqa_weilAt_explicit, ← cqa_cupEquivC_range, ← cqa_cupEquivC_range,
    ← Submodule.map_sup]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨HodgeBlocks.complexifyWedge n v, hv, cqa_cupEquivC_complexify X n v⟩
  · rintro ⟨v, hv, hvz⟩
    let q := (torusCohomology_cupProductOf X).cupWedgeEquiv n |>.symm z
    have hq : (cupProductOf X).cupWedgeMap n q = z :=
      ((torusCohomology_cupProductOf X).cupWedgeEquiv n).apply_symm_apply z
    refine ⟨q, ?_, hq⟩
    have heq : HodgeBlocks.complexifyWedge n q = v := by
      apply (cqa_cupEquivC X n).injective
      rw [cqa_cupEquivC_complexify, hq]
      exact hvz.symm
    have hmem : HodgeBlocks.complexifyWedge n q ∈
        LinearMap.range (exteriorPower.map n W.Vs.subtype) ⊔
          LinearMap.range (exteriorPower.map n W.Vsbar.subtype) := by
      rw [heq]
      exact hv
    exact hmem

end HodgeLean.Foundations.Program
