module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalRank
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalMembership
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalCoordinates
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalTensor

@[expose] public section

/-! Rank-two spanning and the surface endomorphism on transported Weil spaces. -/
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

theorem cqa_span_le_of_rank_two {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S T : Submodule ℚ V) (hS : Module.finrank ℚ S = 2)
    (v : Fin 2 → V) (hv : ∀ i, v i ∈ S) (ht : ∀ i, v i ∈ T)
    (hi : LinearIndependent ℚ v) : S ≤ T := by
  have hle : Submodule.span ℚ (Set.range v) ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
  letI : FiniteDimensional ℚ S := Module.finite_of_finrank_pos (by omega)
  have heq : Submodule.span ℚ (Set.range v) = S :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hi, hS]; simp)
  rw [← heq]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr ht)

theorem cqa_weilClassesAlgebraic_iff (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (hW : letI := (finiteBetti_abelian X).finite 1; W.IsWeilType)
    (q : ℕ) (hk : 2 * Module.finrank ℂ
      ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure X).H (1, 0)) = 2 * q) :
    WeilClassesAlgebraic (finiteBetti_abelian X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) W hW ↔
    cqa_weilAt X W hW (2 * q) hk ≤ algebraicCycleClassSpan X q := by
  letI := (finiteBetti_abelian X).finite 1
  have hq : q = Module.finrank ℂ ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure X).H (1, 0)) := by omega
  subst q
  unfold cqa_weilAt
  change _ ↔ (weilClassOf (finiteBetti_abelian X) (spec_bettiDeRhamIso_abelian X)
    (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) W hW).map
      LinearMap.id ≤ _
  rw [Submodule.map_id]
  rfl

theorem cqa_cast_invariant (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (f : X ⟶ X)
    {m n : ℕ} (h : m = n) (S : Submodule ℚ (HQ X m))
    (hi : S.map (homPullback f m) ≤ S) :
    (S.map (HQ.castEquiv X h).toLinearMap).map (homPullback f n) ≤
      S.map (HQ.castEquiv X h).toLinearMap := by
  rintro z ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  refine ⟨homPullback f m v, hi (Submodule.mem_map_of_mem hv), ?_⟩
  exact (cq8_homPullback_cast f h v).symm

theorem cqa_surfaceEnd2_weilAt (E : Over (Spec ↧ℂ))
    [GrpObj E] [IsCommMonObj E] [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom]
    (hE : TopologicalSpace.dim E.left = 1) (ρ : E ⟶ E) [IsMonHom ρ]
    (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1)
    (W : letI := (finiteBetti_abelian (E ⊗ E)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (E ⊗ E)) 3)
    (hJ : W.J = cp_weilOperator (E ⊗ E) (cp_conjAut E ρ))
    (hW : letI := (finiteBetti_abelian (E ⊗ E)).finite 1; W.IsWeilType)
    (hk : 2 * Module.finrank ℂ
      ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure (E ⊗ E)).H (1, 0)) = 2)
    (y : HQ (E ⊗ E) 2) (hy : y ∈ cqa_weilAt (E ⊗ E) W hW 2 hk) :
    homPullback (cq8_surfaceEnd2 E ρ) 2 y ∈ cqa_weilAt (E ⊗ E) W hW 2 hk := by
  letI := (finiteBetti_abelian (E ⊗ E)).finite 1
  have hm := (cqa_weilAt_mem_iff (E ⊗ E) W hW 2 hk y).mp hy
  obtain ⟨x, hx, z, hz, he⟩ := Submodule.mem_sup.mp hm
  have hxe : (homPullback (cq8_surfaceEnd2 E ρ) 2).baseChange ℂ x = (1 + cp_zeta) ^ 2 • x := by
    rw [← cqa_cupEquivC_range] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [LinearEquiv.coe_coe]
    rw [cqa_cupEquivC_natural_two, cq8_surfaceEnd2_Vs E hE ρ hρ W hJ q hq, map_smul]
  have hze : (homPullback (cq8_surfaceEnd2 E ρ) 2).baseChange ℂ z = conj ((1 + cp_zeta) ^ 2) • z := by
    rw [← cqa_cupEquivC_range] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    simp only [LinearEquiv.coe_coe]
    rw [cqa_cupEquivC_natural_two, cq8_surfaceEnd2_Vsbar E hE ρ hρ W hJ q hq, map_smul]
  apply (cqa_weilAt_mem_iff (E ⊗ E) W hW 2 hk _).mpr
  rw [← LinearMap.baseChange_tmul, ← he, map_add, hxe, hze]
  exact Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ _ hx,
    _, Submodule.smul_mem _ _ hz, rfl⟩

end HodgeLean.Foundations.Program
