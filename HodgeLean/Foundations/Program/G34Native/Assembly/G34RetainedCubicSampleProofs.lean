module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleToolsProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleDetectionProofs
import HodgeLean.Foundations.Program.VariationHodgePeriod
import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Proofs for the retained cubic degree samples. -/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicSampleProofs

local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "center(" b ")" =>
  Subtype.mk b (GraphCubeFrameData.center_mem (graphCubeFrameAt b))

private theorem exists_coordinateSamples {E : Type} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] {Z : Type} (A : E →ₗ[ℂ] (Z → ℂ)) {k : ℕ}
    (hrank : Module.finrank ℂ A.range = k) :
    ∃ sample : Fin k → Z, Function.Surjective (fun f : E ↦ fun i ↦ A f (sample i)) := by
  classical
  let ev (z : Z) : Module.Dual ℂ A.range := (LinearMap.proj z).comp A.range.subtype
  let U := Submodule.span ℂ (Set.range ev)
  have hz : U.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact funext (fun z ↦ (Submodule.mem_dualCoannihilator v).mp hv _ (Submodule.subset_span ⟨z, rfl⟩))
  have hU : U = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U), hz,
      Submodule.dualAnnihilator_bot]
  obtain ⟨ι, a, _, hspan, hli⟩ := exists_linearIndependent' ℂ ev
  have hvspan : Submodule.span ℂ (Set.range (ev ∘ a)) = ⊤ := hspan.trans hU
  let basis := Module.Basis.mk hli hvspan.ge
  let : Finite ι := Module.Finite.finite_basis basis
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = k :=
    (Module.finrank_eq_card_basis basis).symm.trans (Subspace.dual_finrank_eq.trans hrank)
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let sample := a ∘ e
  let S : A.range →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi (ev ∘ sample)
  have hs : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv0 (i : ι) : ev (a i) v = 0 := by
      have he := congrFun (LinearMap.mem_ker.mp hv) (e.symm i)
      change ev (a (e (e.symm i))) v = 0 at he
      rwa [Equiv.apply_symm_apply] at he
    have hzero : ∀ g : Module.Dual ℂ A.range, g v = 0 := by
      intro g
      have hvb (i : ι) : basis i v = 0 :=
        (congrArg (fun f : Module.Dual ℂ A.range ↦ f v)
          (Module.Basis.mk_apply hli hvspan.ge i)).trans (hv0 i)
      rw [← basis.sum_repr g]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hvb, smul_zero, Finset.sum_const_zero]
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact funext fun z ↦ hzero (ev z)
  have hS : Function.Surjective S :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hrank.trans (Module.finrank_fin_fun ℂ).symm)).mp hs
  exact ⟨sample, hS.comp (A.surjective_rangeRestrict)⟩

private theorem exists_monomialPivot {n d k : ℕ}
    (L : homogeneousSubmodule (Fin (n + 1)) ℂ d →ₗ[ℂ] (Fin k → ℂ))
    (hL : Function.Surjective L) :
    ∃ (s : ℕ) (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial n d),
      (Matrix.of fun a l ↦ L (retainedCubicMonomialForm (order (Sum.inl l))) a).det ≠ 0 := by
  classical
  let : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin (n + 1)) ℂ d)
  let basis := G34RetainedCubicSampleTools.monomialBasis n d
  let : Finite (RetainedCubicMonomial n d) := Module.Finite.finite_basis basis
  let : Fintype (RetainedCubicMonomial n d) := Fintype.ofFinite _
  have hspan : Submodule.span ℂ (Set.range (L ∘ basis)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, basis.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact hL
  obtain ⟨ι, a, ha, hb, hli⟩ := exists_linearIndependent' ℂ (L ∘ basis)
  let : Finite ι := Finite.of_injective a ha
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = k :=
    (Module.finrank_eq_card_basis (Module.Basis.mk hli (hb.trans hspan).ge)).symm.trans
      (Module.finrank_fin_fun ℂ)
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let T := Set.range a
  let order := (Equiv.sumCongr (e.trans (Equiv.ofInjective a ha))
    (Fintype.equivFin (Tᶜ : Set (RetainedCubicMonomial n d))).symm).trans (Equiv.sumCompl (· ∈ T))
  refine ⟨_, order, IsUnit.ne_zero ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  change LinearIndependent ℂ (fun l : Fin k ↦ L (retainedCubicMonomialForm (order (Sum.inl l))))
  have hpivot : (fun l : Fin k ↦ L (retainedCubicMonomialForm (order (Sum.inl l)))) =
      ((L ∘ basis) ∘ a) ∘ e := by
    funext l
    change L (retainedCubicMonomialForm (a (e l))) = L (basis (a (e l)))
    exact congrArg L (G34RetainedCubicSampleTools.monomialBasis_apply (a (e l))).symm
  rw [hpivot]
  exact hli.comp e e.injective

private theorem sectionRank {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) (d : ℕ)
    (h : Function.Surjective (retainedCubicRestriction w d)) :
    Module.finrank ℂ (LinearMap.range (retainedCubicRestriction w d)) =
      complexProjQuotientRank (retainedCubicImmersion w).ker d := by
  let J := (retainedCubicImmersion w).ker
  let p := (degreeProjectiveSpace (graphCubeFrameAt b).n).hom
  let F := (Scheme.Modules.pullback J.subschemeι).obj
    (projectiveDegreeTwist (graphCubeFrameAt b).n d)
  let e := (pushforwardSectionsEquiv J.subschemeι p F ⊤).trans
    ((toOModulePresheaf (J.subschemeι ≫ p) F).resEq (Scheme.Hom.preimage_top J.subschemeι))
  obtain ⟨hCech⟩ := QuotientTwistComparison.globalSections (ι := J.subschemeι) d
  rw [LinearMap.range_eq_top.mpr h, finrank_top]
  exact e.finrank_eq.trans (hCech.symm.finrank_eq.trans (QuotientTwistComparison.finrank_pushforward J d))

private theorem sample_surjective_of_minor {b : wtr_Domain 4} {d k : ℕ}
    (w : (graphCubeFrameAt b).domain) (sample : Fin k → Cover)
    (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (hdet : (retainedCubicSampleMinor sample pivot w).det ≠ 0) :
    Function.Surjective (retainedCubicSampleEval (d := d) sample w) := by
  let M := retainedCubicSampleMinor sample pivot w
  let L := retainedCubicSampleEval (d := d) sample w
  intro y
  let x := (M⁻¹).mulVec y
  refine ⟨∑ l, x l • retainedCubicMonomialForm (pivot l), ?_⟩
  have hY : M.mulVec x = y := by
    change M.mulVec ((M⁻¹).mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  change L _ = y
  rw [← hY]
  funext a
  change L (∑ l, x l • retainedCubicMonomialForm (pivot l)) a = ∑ l, M a l * x l
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  change L (x l • retainedCubicMonomialForm (pivot l)) a =
    L (retainedCubicMonomialForm (pivot l)) a * x l
  rw [L.map_smul]
  exact mul_comm _ _

set_option maxHeartbeats 400000 in
theorem retainedCubic_exists_fixedSamples_aux
    {b : wtr_Domain 4} {d k : ℕ} (V : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (hcenter : center(b) ∈ V)
    (hdegree : ∀ w : V, Function.Surjective (retainedCubicRestriction w.val d) ∧
      complexProjQuotientRank (retainedCubicImmersion w.val).ker d = k) :
    ∃ (s : ℕ) (sample : Fin k → Cover)
      (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
      (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain),
      center(b) ∈ W ∧ W ≤ V ∧
      (∀ w : W, (retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val).det ≠ 0) ∧
      (∀ w : W, (retainedCubicSampleEval sample w.val).ker =
        (retainedCubicRestriction w.val d).ker) := by
  classical
  let : Module.Finite ℂ (homogeneousSubmodule (Fin ((graphCubeFrameAt b).n + 1)) ℂ d) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin ((graphCubeFrameAt b).n + 1)) ℂ d)
  let A := retainedCubicSampleEval (d := d) (id : Cover → Cover) center(b)
  have hA : A.ker = (retainedCubicRestriction center(b) d).ker :=
    G34RetainedCubicSampleDetection.allCover_kernel center(b) d
  have hcenterRank :=
    (sectionRank center(b) d (hdegree ⟨center(b), hcenter⟩).1).trans
      (hdegree ⟨center(b), hcenter⟩).2
  have hrank : Module.finrank ℂ A.range = k := by
    rw [← A.quotKerEquivRange.finrank_eq, hA,
      (retainedCubicRestriction center(b) d).quotKerEquivRange.finrank_eq]
    exact hcenterRank
  obtain ⟨sample, hsample⟩ := exists_coordinateSamples A hrank
  obtain ⟨s, order, hdet⟩ := exists_monomialPivot (retainedCubicSampleEval sample center(b)) hsample
  let M := retainedCubicSampleMinor sample (order ∘ Sum.inl)
  have hM (a l : Fin k) : ContMDiffOn 𝓘(ℂ, Fin (4 ^ 2) → ℂ) 𝓘(ℂ, ℂ) ω (fun w ↦ M w a l) V :=
    (G34RetainedCubicSampleTools.sampleMonomial_contMDiff sample a (order (Sum.inl l))).contMDiffOn
  have hhol := HodgeLean.Foundations.Program.d1per_contMDiffOn_det hM
  let W : TopologicalSpace.Opens (graphCubeFrameAt b).domain :=
    ⟨{w ∈ (V : Set (graphCubeFrameAt b).domain) | (M w).det ≠ 0},
      hhol.continuousOn.isOpen_inter_preimage V.isOpen isOpen_compl_singleton⟩
  refine ⟨s, sample, order, W, ⟨hcenter, hdet⟩, fun w hw ↦ hw.1, fun w ↦ w.property.2, ?_⟩
  intro w
  let L := retainedCubicSampleEval (d := d) sample w.val
  let T := retainedCubicRestriction w.val d
  have hle : T.ker ≤ L.ker := by
    intro f hf
    have hall := G34RetainedCubicSampleDetection.allCover_kernel w.val d
    have hz := LinearMap.mem_ker.mp (hall.symm ▸ hf)
    exact LinearMap.mem_ker.mpr (funext fun a ↦ congrFun hz (sample a))
  have hs := sample_surjective_of_minor w.val sample (order ∘ Sum.inl) w.property.2
  have hLrank : Module.finrank ℂ L.range = k :=
    by rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fin_fun]
  have hwV := hdegree ⟨w.val, w.property.1⟩
  have hTrank : Module.finrank ℂ T.range = k :=
    (sectionRank w.val d hwV.1).trans hwV.2
  have hL := L.finrank_range_add_finrank_ker
  have hT := T.finrank_range_add_finrank_ker
  rw [hLrank] at hL
  rw [hTrank] at hT
  exact (Submodule.eq_of_le_of_finrank_eq hle (Nat.add_left_cancel (hT.trans hL.symm))).symm

#print axioms retainedCubic_exists_fixedSamples_aux

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicSampleProofs
