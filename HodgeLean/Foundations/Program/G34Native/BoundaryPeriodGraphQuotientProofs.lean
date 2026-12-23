module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodGraphQuotientDefs

import HodgeLean.Foundations.Program.RelativeTorusAlg
import HodgeLean.Foundations.Program.WeilPeriod.WeilChartEigen

public section

noncomputable section

open HodgeLean.Papers
open scoped BigOperators ContDiff Manifold TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Index" => Fin 4 ⊕ Fin 4
local notation "Cover" => Index → ℂ
local notation "Ambient" => ℂ ⊗[ℤ] weil_period_Lattice Index

local notation "r₀" => weil_period_normalization 3 1

private theorem normalizedSpectral_eigen (s t : ℂ) (i j : Index) :
    (2 * (r₀ i : ℂ))⁻¹ * weil_period_spectral s i (weil_period_eigen r₀ t j) =
      if j = i then (1 + s * t) / 2 else 0 := by
  rw [weil_period_spectral_eigen]
  split_ifs with h
  · subst j
    have hr : (r₀ i : ℂ) ≠ 0 := by
      exact_mod_cast weil_period_normalization_ne 3 1 (by norm_num) i
    field_simp [hr] <;> ring
  · exact mul_zero _

private theorem lift_apply (z : Cover) :
    graphQuotientLift z =
      (∑ i : Fin 4, z (Sum.inl i) • weil_period_eigen r₀ 1 (Sum.inl i)) +
      ∑ i : Fin 4, z (Sum.inr i) • weil_period_eigen r₀ (-1) (Sum.inr i) := by
  rw [graphQuotientLift, LinearMap.sum_apply, Fintype.sum_sum_type] <;> rfl

private def eigenGraphCoordinates (τ : PeriodBase) (a : Fin 2) (i : Index) : Cover :=
  Sum.elim
    (fun j ↦ if a = 0 then 0 else
      Sum.elim (fun k ↦ if k = j then 1 else 0) (fun k ↦ -wtr_toMat 4 τ k j) i)
    (fun j ↦ if a = 0 then
      Sum.elim (fun k ↦ -wtr_toMat 4 τ j k) (fun k ↦ if k = j then 1 else 0) i
      else 0)

private theorem graphCoordinates_eigen (τ : PeriodBase) (a : Fin 2) (i : Index) :
    graphQuotientCoordinates τ (weil_period_eigen r₀ (if a = 0 then -1 else 1) i) =
      eigenGraphCoordinates τ a i := by
  funext j
  fin_cases a <;> cases i <;> cases j <;>
    simp only [eigenGraphCoordinates, graphQuotientCoordinates, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, normalizedSpectral_eigen,
      Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, ite_false]
  all_goals
    norm_num [mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]

private theorem graphEigenRemainder_mem_aux (τ : PeriodBase) (a : Fin 2) (i : Index) :
    weil_period_eigen r₀ (if a = 0 then -1 else 1) i -
      ((∑ j : Fin 4, eigenGraphCoordinates τ a i (Sum.inl j) •
        weil_period_eigen r₀ 1 (Sum.inl j)) +
        ∑ j : Fin 4, eigenGraphCoordinates τ a i (Sum.inr j) •
          weil_period_eigen r₀ (-1) (Sum.inr j)) ∈ filtration τ := by
  have hframe (j : Index) :
      weil_period_frame r₀ (wtr_toMat 4 τ) j ∈ filtration τ := by
    change weil_period_frame r₀ (wtr_toMat 4 τ) j ∈
      Submodule.span ℂ (Set.range (weil_period_frame r₀ (wtr_toMat 4 τ)))
    exact Submodule.subset_span ⟨j, rfl⟩
  let L (j : Fin 4) : Ambient := weil_period_eigen r₀ 1 (Sum.inl j)
  let R (j : Fin 4) : Ambient := weil_period_eigen r₀ (-1) (Sum.inr j)
  have hsingle (f : Fin 4 → Ambient) (i : Fin 4) :
      (∑ j : Fin 4, (if i = j then (1 : ℂ) else 0) • f j) = f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  change weil_period_eigen r₀ (if a = 0 then -1 else 1) i -
    ((∑ j : Fin 4, eigenGraphCoordinates τ a i (Sum.inl j) • L j) +
      ∑ j : Fin 4, eigenGraphCoordinates τ a i (Sum.inr j) • R j) ∈ filtration τ
  by_cases ha : a = 0
  · cases i with
    | inl i =>
      simp only [eigenGraphCoordinates, Sum.elim_inl, Sum.elim_inr, if_pos ha,
        zero_smul, Finset.sum_const_zero, zero_add, neg_smul, Finset.sum_neg_distrib,
        sub_neg_eq_add]
      exact hframe (Sum.inl i)
    | inr i =>
      simp only [eigenGraphCoordinates, Sum.elim_inl, Sum.elim_inr, if_pos ha,
        zero_smul, Finset.sum_const_zero, zero_add, hsingle]
      change R i - R i ∈ filtration τ
      rw [sub_self]
      exact (filtration τ).zero_mem
  · cases i with
    | inl i =>
      simp only [eigenGraphCoordinates, Sum.elim_inl, Sum.elim_inr, if_neg ha,
        zero_smul, Finset.sum_const_zero, add_zero, hsingle]
      change L i - L i ∈ filtration τ
      rw [sub_self]
      exact (filtration τ).zero_mem
    | inr i =>
      simp only [eigenGraphCoordinates, Sum.elim_inl, Sum.elim_inr, if_neg ha,
        zero_smul, Finset.sum_const_zero, add_zero, neg_smul, Finset.sum_neg_distrib,
        sub_neg_eq_add]
      exact hframe (Sum.inr i)

private theorem graphFlatTriv_apply_aux (U : TopologicalSpace.Opens PeriodBase)
    (hU : IsSimplyConnected (U : Set PeriodBase)) (b b₀ : U) (z : Cover) :
    b2_flatTriv latticeSystem filtration U hU b₀ (b, graphQuotientLift z) =
      graphTorusCover ((b : PeriodBase), z) := by
  have h := b2a_const_flatTransport (weil_period_Lattice Index)
    (U : Set PeriodBase) hU b b₀ (graphQuotientLift z)
  have hs : (latticeSystem.flatTransport (U : Set PeriodBase) hU b b₀).symm
      (graphQuotientLift z) = graphQuotientLift z :=
    (LinearEquiv.symm_apply_eq _).mpr h.symm
  unfold b2_flatTriv graphTorusCover
  exact congrArg (fun v : Ambient ↦
    b2_fiberIncl latticeSystem filtration b (QuotientAddGroup.mk ((filtration b).mkQ v))) hs

theorem graphQuotientCoordinates_remainder_mem_aux (τ : PeriodBase) (v : Ambient) :
    v - graphQuotientLift (graphQuotientCoordinates τ v) ∈ filtration τ := by
  let B := weil_chart_eigenBasis r₀ (weil_period_normalization_ne 3 1 (by norm_num))
  let Q := (filtration τ).mkQ
  let R : Ambient →ₗ[ℂ] Ambient :=
    LinearMap.id - graphQuotientLift.comp (graphQuotientCoordinates τ)
  have hR : Q.comp R = 0 := by
    apply B.ext
    rintro ⟨a, i⟩
    change Q (B (a, i) - graphQuotientLift (graphQuotientCoordinates τ (B (a, i)))) = 0
    apply (Submodule.Quotient.mk_eq_zero (filtration τ)).mpr
    change B (a, i) - graphQuotientLift (graphQuotientCoordinates τ (B (a, i))) ∈ filtration τ
    have hb : B (a, i) = weil_period_eigen r₀ (if a = 0 then -1 else 1) i :=
      weil_chart_eigenBasis_apply r₀ (weil_period_normalization_ne 3 1 (by norm_num)) (a, i)
    have hc := (congrArg (graphQuotientCoordinates τ) hb).trans (graphCoordinates_eigen τ a i)
    have hl := (congrArg graphQuotientLift hc).trans (lift_apply (eigenGraphCoordinates τ a i))
    exact Eq.mpr (congrArg (fun x : Ambient ↦ x ∈ filtration τ)
      (congrArg₂ (· - ·) hb hl)) (graphEigenRemainder_mem_aux τ a i)
  exact (Submodule.Quotient.mk_eq_zero (filtration τ)).mp
    (DFunLike.congr_fun hR v)

theorem graphTorusCover_contMDiff_aux : letI := atlas
    ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
      𝓘(ℂ, PeriodModel × (Fin 8 → ℂ)) ω graphTorusCover := by
  letI := atlas
  have hconv : Convex ℝ (wtr_Domain 4 : Set PeriodModel) := by
    rw [wtr_domain_coe]
    exact wtr_periodSet_convex 4
  letI : ContractibleSpace PeriodBase := hconv.contractibleSpace ⟨0, wtr_zero_mem 4⟩
  let U : TopologicalSpace.Opens PeriodBase := ⊤
  have hU : IsSimplyConnected (U : Set PeriodBase) := by
    change SimplyConnectedSpace (Set.univ : Set PeriodBase)
    letI : ContractibleSpace (Set.univ : Set PeriodBase) :=
      (Homeomorph.Set.univ PeriodBase).contractibleSpace
    infer_instance
  let b₀ : U := ⟨⟨0, wtr_zero_mem 4⟩, Set.mem_univ _⟩
  let c := b2_coord (latticeSystem.cFiber (b₀ : PeriodBase))
  let L : Cover →L[ℂ] (Fin (Module.finrank ℂ (latticeSystem.cFiber (b₀ : PeriodBase))) → ℂ) :=
    (c.toLinearMap.comp graphQuotientLift).toContinuousLinearMap
  let e : PeriodBase → U := fun τ ↦ ⟨τ, Set.mem_univ _⟩
  have he : ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, PeriodModel) ω e := by
    intro τ
    unfold ContMDiffAt ContMDiffWithinAt
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff e Set.univ τ).mp contMDiffAt_id
  have hL : ContMDiff 𝓘(ℂ, Cover)
      𝓘(ℂ, Fin (Module.finrank ℂ (latticeSystem.cFiber (b₀ : PeriodBase))) → ℂ) ω L :=
    L.contDiff.contMDiff
  have hcomp := (atlas_flatTriv U hU b₀).comp
    ((he.comp contMDiff_fst).prodMk (hL.comp contMDiff_snd))
  refine hcomp.congr ?_
  rintro ⟨τ, z⟩
  symm
  change b2_flatTriv latticeSystem filtration U hU b₀
    (e τ, c.symm (c (graphQuotientLift z))) = graphTorusCover (τ, z)
  exact (congrArg (fun v ↦ b2_flatTriv latticeSystem filtration U hU b₀ (e τ, v))
    (c.symm_apply_apply (graphQuotientLift z))).trans (graphFlatTriv_apply_aux U hU (e τ) b₀ z)

theorem graphTorusCover_fibrePoint_aux (τ : PeriodBase) (v : Ambient) :
    graphTorusCover (τ, graphQuotientCoordinates τ v) =
      (fibrePoint τ (theta τ (QuotientAddGroup.mk ((filtration τ).mkQ v)))).val := by
  have h := (Submodule.Quotient.mk_eq_zero (filtration τ)).mpr
    (graphQuotientCoordinates_remainder_mem_aux τ v)
  change (filtration τ).mkQ (v - graphQuotientLift (graphQuotientCoordinates τ v)) = 0 at h
  let Q := (filtration τ).mkQ
  let w := graphQuotientLift (graphQuotientCoordinates τ v)
  have hq : Q v = Q w := sub_eq_zero.mp ((map_sub Q v w).symm.trans h)
  let t : b2_fiberTorus latticeSystem filtration τ := QuotientAddGroup.mk (Q v)
  have ht : (QuotientAddGroup.mk (Q w) : b2_fiberTorus latticeSystem filtration τ) = t :=
    congrArg QuotientAddGroup.mk hq.symm
  change b2_fiberIncl latticeSystem filtration τ (QuotientAddGroup.mk (Q w)) =
    b2_fiberIncl latticeSystem filtration τ ((theta τ).symm (theta τ t))
  exact congrArg (b2_fiberIncl latticeSystem filtration τ)
    (ht.trans ((theta τ).symm_apply_apply t).symm)

#print axioms graphQuotientCoordinates_remainder_mem_aux
#print axioms graphTorusCover_contMDiff_aux
#print axioms graphTorusCover_fibrePoint_aux

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
