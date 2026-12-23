module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorScalarCochain
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopChainEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceTrace
public import HodgeLean.Foundations.Motives.CorrespondenceNormalClassCoordinate

@[expose] public section

/-! # Nonzero evaluation of the actual canonical relative cross

The scale mutation doubles the original relative cross class.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual canonical top-cycle cross the actual complex line orientation
has evaluation one under a constructed tensor coclass. Doubling the cross
changes that evaluation.
Source: Hatcher, Algebraic Topology, §§3.1--3.2; Griffiths--Harris, §0.4. -/
theorem canonical_top_cross_disk_local_orientation_aux_scale_mutation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (z : X.left) (hz : Order.coheight z = n) :
    let P := puncturedPair ℂ 1
    let C := rightRelativeCrossHomologyPositive (TopCat.of (ComplexPoint X)) P
      (2 * n) 1 ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
      (canonicalTopCycleChain_boundary X n hX) (standardComplexLocalClass ℚ 1)
    ∃ β : RelativeCohomology ℚ (rightProductPair (TopCat.of (ComplexPoint X)) P) (2 * n + 2),
      relativeCohomologyEquivDualHomology ℚ _ _ β C = 1 ∧
      relativeCohomologyEquivDualHomology ℚ _ _ β ((2 : ℚ) • C) ≠ 1 := by
  dsimp only
  let A := TopCat.of (ComplexPoint X)
  let P := puncturedPair ℂ 1
  let L := (relativeChainFunctor ℚ).obj P
  let K := rightRelativeTensorChains A P
  obtain ⟨φ, hφ⟩ := cohomologyClass_surjective (R := ℚ) A (2 * n)
    (cupComparison X (2 * n) (cycleComponentSheafClass X z hz))
  let φ' : Module.Dual ℚ ((rationalChains A).X (2 * n)) := φ.1
  have hφone : φ' (canonicalTopCycleChain X n hX) = 1 := by
    change φ.1 (canonicalTopCycleChain X n hX) = 1
    rw [canonicalTopCycleChain_cocycle_evaluation, hφ, LinearEquiv.symm_apply_apply]
    exact trace_point_normalization X n hX z hz
  let E := (ShortComplex.homologyMapIso
    (HomologicalComplex.linearDualCochainComplexScIso L 2)).toLinearEquiv
  obtain ⟨ψ, hψ⟩ := (L.sc 2).linearDual.moduleCatHomologyClass_surjective
    (E (normalizedPointCoclass 1))
  obtain ⟨v, hv⟩ := (L.sc 2).moduleCatHomologyClass_surjective
    (standardComplexLocalClass ℚ 1)
  let ψ' : RelativeCochain ℚ P 2 := ψ.1
  have hψone : ψ' v.1 = 1 := by
    have he := ShortComplex.linearDualHomologyEquiv_class_apply_class (L.sc 2) ψ v
    rw [hψ, hv] at he
    have hu : (L.sc 2).linearDualHomologyEquiv (E (normalizedPointCoclass 1))
        (standardComplexLocalClass ℚ 1) = 1 :=
      normalizedPointCoclass_standard_evaluation 1
    exact he.symm.trans hu
  let χ : LinearMap.ker (K.sc (2 * n + 2)).f.hom.dualMap :=
    ⟨rightRelativeTensorScalarCochain A P (2 * n) 2 φ' ψ', by
      change (rightRelativeTensorScalarCochain A P (2 * n) 2 φ' ψ').comp
        (K.d ((ComplexShape.down ℕ).prev (2 * n + 2)) (2 * n + 2)).hom = 0
      rw [ChainComplex.prev]
      apply rightRelativeTensorScalarCochain_cocycle
      · have h := (singularDualCycle A (2 * n) φ).2
        change φ'.comp ((rationalChains A).d
          ((ComplexShape.down ℕ).prev (2 * n)) (2 * n)).hom = 0 at h
        rw [ChainComplex.prev] at h
        exact h
      · have h := ψ.2
        change ψ'.comp (L.d ((ComplexShape.down ℕ).prev 2) 2).hom = 0 at h
        rw [ChainComplex.prev] at h
        exact h⟩
  let β := (rightRelativeProductTensorCohomologyEquiv A P (2 * n + 2)).symm
    ((K.sc (2 * n + 2)).linearDual.moduleCatHomologyClass χ)
  have heval : relativeCohomologyEquivDualHomology ℚ _ _ β
      (rightRelativeCrossHomologyPositive A P (2 * n) 1 ⟨n, by omega⟩ (by omega)
        (canonicalTopCycleChain X n hX) (canonicalTopCycleChain_boundary X n hX)
        (standardComplexLocalClass ℚ 1)) = 1 := by
    rw [← hv, rightRelativeCrossHomologyPositive_evaluation_tensor]
    rw [show rightRelativeProductTensorCohomologyEquiv A P (2 * n + 2) β =
      (K.sc (2 * n + 2)).linearDual.moduleCatHomologyClass χ from
        LinearEquiv.apply_symm_apply _ _]
    rw [ShortComplex.linearDualHomologyEquiv_class_apply_class]
    change rightRelativeTensorScalarCochain A P (2 * n) 2 φ' ψ'
      ((rightRelativeTensorFixedLeft A P (2 * n) 2
        (canonicalTopCycleChain X n hX)).hom v.1) = 1
    rw [rightRelativeTensorScalarCochain_fixedLeft, hφone, hψone, one_mul]
  refine ⟨β, heval, ?_⟩
  rw [map_smul, heval]
  norm_num

example := canonical_top_cross_disk_local_orientation_aux_scale_mutation

end HodgeLean.Foundations.Motives
