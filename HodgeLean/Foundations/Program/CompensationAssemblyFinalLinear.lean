module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalDefs

@[expose] public section

/-! Final assembly statements with open auxiliary bodies. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

/-- The cup equivalence after extension of scalars.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, Lemma 1.3.1. -/
def cqa_cupEquivC (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    (⋀[ℂ]^n (ℂ ⊗[ℚ] HQ X 1)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ X n) :=
  let hT := torusCohomology_cupProductOf X
  letI := hT.finite
  letI := (finiteBetti_abelian X).finite n
  (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.trans
    (HodgeBlocks.QHodgeStructure.complexificationCongr (⋀[ℚ]^n (HQ X 1)) (hT.cupWedgeEquiv n))

theorem cqa_cupEquivC_multi (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ)
    (v : Fin n → ℂ ⊗[ℚ] HQ X 1) :
    cqa_cupEquivC X n (exteriorPower.ιMulti ℂ n v) =
      (cupProductOf X).cupMultiC n v :=
  (torusCohomology_cupProductOf X).complexificationCongr_symm_ιMulti n v

theorem cqa_cupEquivC_range (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ)
    (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) :
    (LinearMap.range (exteriorPower.map n S.subtype)).map
      (cqa_cupEquivC X n).toLinearMap = cqa_line X n S := by
  rw [LinearMap.range_eq_map, ← exteriorPower.ιMulti_span ℂ n S,
    Submodule.map_span, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    rw [exteriorPower.map_apply_ιMulti, LinearEquiv.coe_coe, cqa_cupEquivC_multi]
    exact ⟨fun i => (v i : ℂ ⊗[ℚ] HQ X 1), fun i => (v i).property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨exteriorPower.map n S.subtype (exteriorPower.ιMulti ℂ n
      (fun i => (⟨v i, hv i⟩ : S))), ?_, ?_⟩
    · exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rw [LinearEquiv.coe_coe, exteriorPower.map_apply_ιMulti, cqa_cupEquivC_multi]
      rfl

theorem cqa_line_two (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) : cqa_line X 2 S = cq9_line X S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨v, hv, rfl⟩
    rw [cq9_multi_two]
    exact Submodule.subset_span ⟨v 0, hv 0, v 1, hv 1, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    refine Submodule.subset_span ⟨![x, y], ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · rw [cq9_multi_two]; rfl

theorem cqa_cupEquivC_complexify (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ)
    (v : ⋀[ℚ]^n (HQ X 1)) :
    cqa_cupEquivC X n (HodgeBlocks.complexifyWedge n v) =
      1 ⊗ₜ[ℚ] (cupProductOf X).cupWedgeMap n v := by
  letI := (finiteBetti_abelian X).finite 1
  letI := (finiteBetti_abelian X).finite n
  rw [← HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv_tmul]
  simp only [cqa_cupEquivC, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    HodgeBlocks.QHodgeStructure.complexificationCongr_tmul,
    TorusCohomology.cupWedgeEquiv_apply]

theorem cqa_pull_cupC {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : Z ⟶ X) (p q : ℕ) (u : ℂ ⊗[ℚ] HQ X p) (v : ℂ ⊗[ℚ] HQ X q) :
    (homPullback f (p + q)).baseChange ℂ ((cupProductOf X).cupC rfl u v) =
      (cupProductOf Z).cupC rfl ((homPullback f p).baseChange ℂ u)
        ((homPullback f q).baseChange ℂ v) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul c u =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul d v =>
      simp only [CupProduct.cupC_tmul, LinearMap.baseChange_tmul, spec_homPullback_cup]

theorem cqa_cupEquivC_natural_two (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (f : X ⟶ X)
    (v : ⋀[ℂ]^2 (ℂ ⊗[ℚ] HQ X 1)) :
    (homPullback f 2).baseChange ℂ (cqa_cupEquivC X 2 v) =
      cqa_cupEquivC X 2 (exteriorPower.map 2 ((homPullback f 1).baseChange ℂ) v) := by
  have he : ((homPullback f 2).baseChange ℂ).comp (cqa_cupEquivC X 2).toLinearMap =
      (cqa_cupEquivC X 2).toLinearMap.comp
        (exteriorPower.map 2 ((homPullback f 1).baseChange ℂ)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, exteriorPower.map_apply_ιMulti, cqa_cupEquivC_multi,
      cq9_multi_two, Function.comp_apply]
    exact cqa_pull_cupC f 1 1 (w 0) (w 1)
  exact LinearMap.congr_fun he v

theorem cqa_conjugate_eigenparts {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : Module.End ℚ V) (b : ℂ) (hb : b ≠ conj b) (v : V)
    (x z : ℂ ⊗[ℚ] V) (hx : T.baseChange ℂ x = b • x)
    (hz : T.baseChange ℂ z = conj b • z) (hv : (1 : ℂ) ⊗ₜ[ℚ] v = x + z) :
    HodgeBlocks.sigmaQ V x = z := by
  let σ := HodgeBlocks.sigmaQ V
  have hfix : σ ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] v := by
    change HodgeBlocks.sigmaQR V _ = _
    rw [HodgeBlocks.sigmaQ_tmul, map_one]
  have hs : σ x + σ z = x + z := by
    rw [← map_add, ← hv, hfix]
  have hsx : T.baseChange ℂ (σ x) = conj b • σ x := by
    rw [← HodgeBlocks.sigmaQ_baseChange, hx, map_smulₛₗ]
  have hsz : T.baseChange ℂ (σ z) = b • σ z := by
    rw [← HodgeBlocks.sigmaQ_baseChange, hz, map_smulₛₗ, Complex.conj_conj]
  have hd : σ x - z = x - σ z := sub_eq_sub_iff_add_eq_add.mpr hs
  have hneg : σ x - z ∈ Module.End.genEigenspace (T.baseChange ℂ) (conj b) 1 := by
    rw [Module.End.mem_genEigenspace_one, map_sub, hsx, hz, smul_sub]
  have hpos : σ x - z ∈ Module.End.genEigenspace (T.baseChange ℂ) b 1 := by
    rw [hd, Module.End.mem_genEigenspace_one, map_sub, hx, hsz, smul_sub]
  have hzero : σ x - z = 0 :=
    (Module.End.disjoint_genEigenspace (T.baseChange ℂ) hb 1 1).le_bot ⟨hpos, hneg⟩
  exact sub_eq_zero.mp hzero

end HodgeLean.Foundations.Program
