module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part08

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

section RiemannRochAnaMeromorphicDifferential
set_option backward.isDefEq.respectTransparency false
attribute [local instance] b3Forms_isManifold_real

/-- RiemannRochAna: the transposed principal residue kernel consists exactly
of holomorphic forms whose permitted jets vanish at every support point. -/
theorem RiemannRochAna_mem_holPrincipalResidueKernel_iff_jets
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (θ : b3_HolForm E C) :
    θ ∈ LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) ↔
      ∀ (i : D.support) (n : Fin (Int.toNat (D i.1))),
        iteratedDeriv (n : ℕ) (HurwitzPrymRR_loc (Y := C) hE θ i.1) 0 = 0 := by
  rw [RiemannRochAna_mem_holPrincipalResidueKernel_iff]
  constructor
  · intro h i n
    have hs := h (Pi.single i (Pi.single n 1))
    rw [RiemannRochAna_principalResiduePairing_single] at hs
    exact (div_eq_zero_iff.mp hs).resolve_right
      (by exact_mod_cast (n : ℕ).factorial_ne_zero)
  · intro h c
    rw [RiemannRochAna_principalResiduePairing_eq_jets]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro n hn
    rw [h i n, zero_div, mul_zero]

/-- RiemannRochAna: the residue-kernel condition is the corresponding lower
bound on the analytic order of every centered holomorphic coefficient. -/
theorem RiemannRochAna_mem_holPrincipalResidueKernel_iff_analyticOrder
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (θ : b3_HolForm E C) :
    θ ∈ LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) ↔
      ∀ i : D.support, Int.toNat (D i.1) ≤
        analyticOrderAt (HurwitzPrymRR_loc (Y := C) hE θ i.1) 0 := by
  rw [RiemannRochAna_mem_holPrincipalResidueKernel_iff_jets]
  constructor
  · intro h i
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (RiemannRochAna_hol_loc_analytic hE θ i.1)).mpr
    intro n hn
    exact h i ⟨n, hn⟩
  · intro h i n
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (RiemannRochAna_hol_loc_analytic hE θ i.1)).mp (h i) n n.isLt

/-- RiemannRochAna: for an analytic germ, a natural lower bound on analytic
order is the same lower bound on its meromorphic order. -/
theorem RiemannRochAna_nat_le_analyticOrder_iff_le_meromorphicOrder
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    m ≤ analyticOrderAt f 0 ↔
      ((m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f 0 := by
  rw [hf.meromorphicOrderAt_eq]
  cases h : analyticOrderAt f 0 <;> simp [h]

/-- RiemannRochAna: for an effective divisor, the residue kernel imposes
the divisor multiplicity as a meromorphic-order lower bound. -/
theorem RiemannRochAna_mem_holPrincipalResidueKernel_iff_meromorphicOrder
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (θ : b3_HolForm E C) :
    θ ∈ LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) ↔
      ∀ i : D.support, ((D i.1 : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (HurwitzPrymRR_loc (Y := C) hE θ i.1) 0 := by
  rw [RiemannRochAna_mem_holPrincipalResidueKernel_iff_analyticOrder]
  apply forall_congr'
  intro i
  rw [RiemannRochAna_nat_le_analyticOrder_iff_le_meromorphicOrder _
    (RiemannRochAna_hol_loc_analytic hE θ i.1)]
  have hi : (Int.toNat (D i.1) : ℤ) = D i.1 := by
    exact Int.toNat_of_nonneg (hD i.1)
  rw [hi]

theorem b4c_meroFun_orderSupport_finite_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (f : b4c_MeroFun E C) :
    (Function.support (b4c_ord E f)).Finite := by
  by_cases hnc : ∃ x x', f x ≠ f x'
  · have hzero := b4_fiber_finite_aux hE (by simp) f f.property.1 hnc
      ((0 : ℂ) : OnePoint ℂ)
    have hinfty := b4_fiber_finite_aux hE (by simp) f f.property.1 hnc OnePoint.infty
    exact (hzero.union hinfty).subset (by
      intro x hx
      simp only [Function.mem_support] at hx
      simp only [mem_union, mem_preimage, mem_singleton_iff]
      by_cases h0 : f x = (0 : ℂ)
      · exact Or.inl h0
      · right
        simp only [b4c_ord, h0, if_false] at hx
        by_contra hi
        simp [hi] at hx)
  · push_neg at hnc
    obtain ⟨x₀, hx₀⟩ := f.property.2
    have hf : ∀ x, f x = f x₀ := fun x ↦ hnc x x₀
    have hne0 : f x₀ ≠ OnePoint.infty := hx₀
    have hord : ∀ x, b4c_ord E f x = 0 := by
      intro x
      rw [b4c_ord]
      split_ifs with h0 hi
      · rw [b4_ramIndex]
        have hw : writtenInExtChartAt (modelWithCornersSelf ℂ E)
            (modelWithCornersSelf ℂ ℂ) x
            (f : C → OnePoint ℂ) =
            fun _ ↦ extChartAt (modelWithCornersSelf ℂ ℂ) (f x) (f x₀) := by
          funext z
          simp only [writtenInExtChartAt, Function.comp_apply]
          congr 1
          exact hf _
        rw [hw]
        have hs : {n : ℕ | 1 ≤ n ∧ iteratedFDeriv ℂ n
            (fun _ : E ↦ extChartAt (modelWithCornersSelf ℂ ℂ) (f x) (f x₀))
              (extChartAt (modelWithCornersSelf ℂ E) x x) ≠ 0} = ∅ := by
          ext n
          constructor
          · rintro ⟨hn, hder⟩
            exact hder (congrFun (iteratedFDeriv_const_of_ne (n := n)
              (by omega : n ≠ 0) (extChartAt (modelWithCornersSelf ℂ ℂ) (f x) (f x₀))) _)
          · simp
        rw [hs, Nat.sInf_empty]
        simp
      · exact False.elim (hne0 ((hf x).symm.trans hi))
      · rfl
    simp [Function.support, hord]
theorem b4c_meroForm_orderSupport_finite_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) :
    (Function.support (b4c_ordForm (hE := hE) w)).Finite := by
  let S := Function.support (b4c_ordForm (hE := hE) w)
  have hcod : Sᶜ ∈ Filter.codiscrete C :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun x ↦ by
      let F := HurwitzPrymRR_loc hE w x
      have hmer : MeromorphicAt F 0 := w.property.2 x
      have horder : ∀ᶠ z in nhdsWithin 0 (({(0 : ℂ)} : Set ℂ)ᶜ),
          meromorphicOrderAt F z = 0 ∨ meromorphicOrderAt F z = ⊤ := by
        rcases hmer.eventually_eq_zero_or_eventually_ne_zero with hz | hz
        · filter_upwards [eventually_eventually_nhdsWithin.2 hz,
            self_mem_nhdsWithin] with z hFz hz0
          right
          rw [meromorphicOrderAt_eq_top_iff]
          rw [nhdsWithin_eq_nhds.2
            (isOpen_compl_singleton.mem_nhds hz0)] at hFz
          exact Filter.Eventually.filter_mono inf_le_left hFz
        · filter_upwards [hmer.eventually_analyticAt, hz] with z haz hnz
          left
          rw [haz.meromorphicOrderAt_eq, haz.analyticOrderAt_eq_zero.2 hnz]
          rfl
      let q : C → ℂ := fun y ↦ (b4cov_lineEquiv hE).symm
        (extChartAt (modelWithCornersSelf ℂ E) x y -
          extChartAt (modelWithCornersSelf ℂ E) x x)
      have hqx : q x = 0 := by simp [q]
      have hqcont : ContinuousAt q x := by
        exact (b4cov_lineEquiv hE).symm.continuous.continuousAt.comp
          ((continuousAt_extChartAt x).sub continuousAt_const)
      have hqne : ∀ᶠ y in nhdsWithin x (({x} : Set C)ᶜ), q y ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono inf_le_left
            ((isOpen_extChartAt_source (I := modelWithCornersSelf ℂ E) x).mem_nhds
              (mem_extChartAt_source x))] with y hyx hys hyq
        have heq : extChartAt (modelWithCornersSelf ℂ E) x y =
            extChartAt (modelWithCornersSelf ℂ E) x x := by
          apply sub_eq_zero.mp
          apply (b4cov_lineEquiv hE).symm.injective
          simpa [map_sub, q] using hyq
        exact hyx ((extChartAt (modelWithCornersSelf ℂ E) x).injOn hys
          (mem_extChartAt_source x) heq)
      have hqt : Filter.Tendsto q (nhdsWithin x (({x} : Set C)ᶜ))
          (nhdsWithin 0 (({(0 : ℂ)} : Set ℂ)ᶜ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          rw [← hqx]
          exact hqcont.tendsto.mono_left inf_le_left,
          by simpa using hqne⟩
      filter_upwards [hqt.eventually horder,
        Filter.Eventually.filter_mono inf_le_left
          ((isOpen_extChartAt_source (I := modelWithCornersSelf ℂ E) x).mem_nhds
            (mem_extChartAt_source x))] with y hy hys
      simp only [mem_compl_iff, Function.mem_support, not_not, S]
      rw [b4c_ordForm, WithTop.untop₀_eq_zero]
      rw [HurwitzPrymRR_ord_chart hE w w.property.1 x y hys]
      exact hy
  rw [codiscrete_eq_cofinite] at hcod
  simpa [S] using hcod
theorem b4c_formRatio_spec_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w₁ w₂ : b4c_MeroForm E C hE)
    (hw₁ : (w₁ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hw₂ : (w₂ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hg₁ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 ≠ ⊤)
    (hg₂ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 ≠ ⊤) :
    (Function.support (b4c_ord E (b4c_formRatio (hE := hE) w₁ w₂))).Finite := by
  have hfin₁ := b4c_meroForm_orderSupport_finite_aux hE w₁
  have hfin₂ := b4c_meroForm_orderSupport_finite_aux hE w₂
  have htop₁ := b4c_meroForm_order_ne_top hE w₁ hg₁
  have htop₂ := b4c_meroForm_order_ne_top hE w₂ hg₂
  refine (hfin₁.union hfin₂).subset ?_
  intro x hx
  by_contra hmem
  simp only [mem_union, Function.mem_support, not_or, not_not] at hmem
  rcases hmem with ⟨hord₁, hord₂⟩
  have ho₁ : meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 = 0 := by
    have hn := htop₁ x
    lift meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 to ℤ using hn with n hn'
    unfold b4c_ordForm at hord₁
    rw [← hn'] at hord₁
    simp only [WithTop.untop₀_coe] at hord₁
    exact congrArg ((↑) : ℤ → WithTop ℤ) hord₁
  have ho₂ : meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 = 0 := by
    have hn := htop₂ x
    lift meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 to ℤ using hn with n hn'
    unfold b4c_ordForm at hord₂
    rw [← hn'] at hord₂
    simp only [WithTop.untop₀_coe] at hord₂
    exact congrArg ((↑) : ℤ → WithTop ℤ) hord₂
  let q := fun z ↦ HurwitzPrymRR_loc hE w₁ x z / HurwitzPrymRR_loc hE w₂ x z
  have hq : MeromorphicAt q 0 := (w₁.2.2 x).div (w₂.2.2 x)
  have hqo : meromorphicOrderAt q 0 = 0 := by
    simpa only [q, b4c_formRatio_germ_order hE w₁ w₂ x, ho₁, ho₂, sub_zero]
  have hqc : meromorphicTrailingCoeffAt q 0 ≠ 0 :=
    hq.meromorphicTrailingCoeffAt_ne_zero (by rw [hqo]; exact WithTop.coe_ne_top)
  apply hx
  have hval : b4c_formRatio (hE := hE) w₁ w₂ x =
      ((meromorphicTrailingCoeffAt q 0 : ℂ) : OnePoint ℂ) := by
    unfold b4c_formRatio
    change (if meromorphicOrderAt q 0 < 0 then OnePoint.infty
      else if meromorphicOrderAt q 0 = 0 then
        ((meromorphicTrailingCoeffAt q 0 : ℂ) : OnePoint ℂ) else (0 : ℂ)) = _
    rw [hqo]
    simp
  unfold b4c_ord
  rw [hval]
  simp [hqc]
theorem b4c_pullback_mem_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y]
    (hE' : Module.finrank ℂ E' = 1) (f : C → Y)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) (hnc : ∃ x x', f x ≠ f x')
    (w : b4c_MeroForm E' Y hE') :
    (Function.support (b4c_ordForm (hE := hE)
      (b4c_pullback (hE := hE) (hE' := hE') f w))).Finite := by
  exact b4c_meroForm_orderSupport_finite_aux hE
    ⟨b4c_pullback (hE := hE) (hE' := hE') f w,
      b4c_pullback_isMeroForm_aux hE hE' f hf hnc w⟩

theorem b4c_deg_div_meroFun_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (f : b4c_MeroFun E C)
    (hf : ∃ x, f x ≠ (0 : ℂ)) : b4c_deg (b4c_div E f) = 0 := by
  have hfin := b4c_meroFun_orderSupport_finite_aux hE f
  simp only [b4c_div, dif_pos hfin, b4c_deg, Finsupp.sum_onFinset]
  rw [show (Finsupp.onFinset hfin.toFinset (b4c_ord E f)
      (fun x hx ↦ hfin.mem_toFinset.mpr hx)).sum (fun _ n ↦ n) =
      ∑ x ∈ hfin.toFinset, b4c_ord E f x by simp]
  rw [← finsum_eq_finsetSum_of_support_subset (b4c_ord E f) (by
    intro x hx
    exact hfin.mem_toFinset.mpr hx)]
  by_cases hnc : ∃ x x', f x ≠ f x'
  · let A : C → ℤ := fun x ↦ if f x = ((0 : ℂ) : OnePoint ℂ) then b4_ramIndex E ℂ f x else 0
    let B : C → ℤ := fun x ↦ if f x = OnePoint.infty then b4_ramIndex E ℂ f x else 0
    have hAf : (Function.support A).Finite :=
      (b4_fiber_finite_aux hE (by simp) f f.property.1 hnc ((0 : ℂ) : OnePoint ℂ)).subset (by
        intro x hx
        simp only [Function.mem_support, A] at hx
        simp only [mem_preimage, mem_singleton_iff]
        by_contra h
        simp [h] at hx)
    have hBf : (Function.support B).Finite :=
      (b4_fiber_finite_aux hE (by simp) f f.property.1 hnc OnePoint.infty).subset (by
        intro x hx
        simp only [Function.mem_support, B] at hx
        simp only [mem_preimage, mem_singleton_iff]
        by_contra h
        simp [h] at hx)
    rw [show b4c_ord E f = fun x ↦ A x - B x by
      funext x
      simp only [b4c_ord, A, B]
      split_ifs <;> simp_all]
    rw [finsum_sub_distrib hAf hBf]
    have hA : ∑ᶠ x, A x = (b4_fiberDegree E ℂ f ((0 : ℂ) : OnePoint ℂ) : ℤ) := by
      rw [b4_fiberDegree, Nat.cast_finsum_mem
        (b4_fiber_finite_aux hE (by simp) f f.property.1 hnc ((0 : ℂ) : OnePoint ℂ))]
      rw [finsum_mem_def]
      apply finsum_congr
      intro x
      by_cases hx : f x = ((0 : ℂ) : OnePoint ℂ) <;> simp [A, Set.indicator, hx]
    have hB : ∑ᶠ x, B x = (b4_fiberDegree E ℂ f OnePoint.infty : ℤ) := by
      rw [b4_fiberDegree, Nat.cast_finsum_mem
        (b4_fiber_finite_aux hE (by simp) f f.property.1 hnc OnePoint.infty)]
      rw [finsum_mem_def]
      apply finsum_congr
      intro x
      by_cases hx : f x = OnePoint.infty <;> simp [B, Set.indicator, hx]
    rw [hA, hB, b4_fiberDegree_eq_aux hE (by simp) f f.property.1 hnc
      ((0 : ℂ) : OnePoint ℂ) OnePoint.infty]
    simp
  · push_neg at hnc
    obtain ⟨x₀, hx₀⟩ := f.property.2
    have hconst : ∀ x, f x = f x₀ := fun x ↦ hnc x x₀
    have hne0 : f x₀ ≠ OnePoint.infty := hx₀
    have hord : ∀ x, b4c_ord E f x = 0 := by
      intro x
      rw [b4c_ord]
      split_ifs with h0 hi
      · rw [b4_ramIndex]
        have hw : writtenInExtChartAt (modelWithCornersSelf ℂ E)
            (modelWithCornersSelf ℂ ℂ) x (f : C → OnePoint ℂ) =
            fun _ ↦ extChartAt (modelWithCornersSelf ℂ ℂ) (f x) (f x₀) := by
          funext z
          simp only [writtenInExtChartAt, Function.comp_apply]
          congr 1
          exact hconst _
        rw [hw]
        have hs : {n : ℕ | 1 ≤ n ∧ iteratedFDeriv ℂ n
            (fun _ : E ↦ extChartAt (modelWithCornersSelf ℂ ℂ) (f x) (f x₀))
              (extChartAt (modelWithCornersSelf ℂ E) x x) ≠ 0} = ∅ := by
          ext n
          constructor
          · rintro ⟨hn, hder⟩
            exact hder (congrFun (iteratedFDeriv_const_of_ne (n := n)
              (by omega : n ≠ 0) (extChartAt (modelWithCornersSelf ℂ ℂ) (f x) (f x₀))) _)
          · simp
        rw [hs, Nat.sInf_empty]
        simp
      · exact False.elim (hne0 ((hconst x).symm.trans hi))
      · rfl
    simp [hord]
theorem b4c_targetLocal_zero (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) :
    b4c_targetLocal hE F x 0 = (F x).elim 0 id := by
  simp only [b4c_targetLocal, b4cov_expr, Function.comp_apply,
    map_zero, add_zero, extChartAt_to_inv]
  generalize F x = p
  induction p using OnePoint.rec with
  | infty =>
    change b4cov_chartInf OnePoint.infty = 0
    rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
  | coe a => exact b4cov_chart0_coe a

theorem b4c_targetLocal_formRatio_zero_germ (hE : Module.finrank ℂ E = 1)
    (w₁ w₂ : b4c_MeroForm E C hE)
    (htop₁ : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 ≠ ⊤)
    (htop₂ : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 ≠ ⊤)
    (x : C) (hx : b4c_formRatio (hE := hE) w₁ w₂ x = (0 : ℂ)) :
    b4c_targetLocal hE (b4c_formRatio (hE := hE) w₁ w₂) x =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun t ↦ HurwitzPrymRR_loc hE w₁ x t / HurwitzPrymRR_loc hE w₂ x t) := by
  have hp := b4c_inverse_centeredCoordinate_punctured hE x
    (b4c_formRatio_punctured_chart hE w₁ w₂ htop₁ htop₂ x)
  have hc : (fun t : ℂ ↦ b4c_centeredCoordinate hE x
      ((extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) =ᶠ[nhdsWithin 0 {0}ᶜ]
      id := (b4c_centeredCoordinate_inverse_eventuallyEq hE x).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [hp, hc] with t ht hc
  simp only [b4c_targetLocal, b4cov_expr, Function.comp_apply]
  rw [ht, hc]
  simp only [hx, extChartAt_coe,
    b4cov_chartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq,
    b4cov_chart0_coe]

theorem b4c_targetLocal_formRatio_infty_germ (hE : Module.finrank ℂ E = 1)
    (w₁ w₂ : b4c_MeroForm E C hE)
    (htop₁ : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 ≠ ⊤)
    (htop₂ : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 ≠ ⊤)
    (x : C) (hx : b4c_formRatio (hE := hE) w₁ w₂ x = OnePoint.infty) :
    b4c_targetLocal hE (b4c_formRatio (hE := hE) w₁ w₂) x =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun t ↦ (HurwitzPrymRR_loc hE w₁ x t /
        HurwitzPrymRR_loc hE w₂ x t)⁻¹) := by
  let q := fun t ↦ HurwitzPrymRR_loc hE w₁ x t / HurwitzPrymRR_loc hE w₂ x t
  have hq : MeromorphicAt q 0 := (w₁.2.2 x).div (w₂.2.2 x)
  have hqo : meromorphicOrderAt q 0 ≠ ⊤ := by
    rw [b4c_formRatio_germ_order hE w₁ w₂ x]
    lift meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 to ℤ using htop₁ x with a ha
    lift meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 to ℤ using htop₂ x with b hb
    simp
  have hn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hq).mp hqo
  have hp := b4c_inverse_centeredCoordinate_punctured hE x
    (b4c_formRatio_punctured_chart hE w₁ w₂ htop₁ htop₂ x)
  have hc : (fun t : ℂ ↦ b4c_centeredCoordinate hE x
      ((extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) =ᶠ[nhdsWithin 0 {0}ᶜ]
      id := (b4c_centeredCoordinate_inverse_eventuallyEq hE x).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [hp, hc, hn] with t ht hc hn
  simp only [b4c_targetLocal, b4cov_expr, Function.comp_apply]
  rw [ht, hc]
  simp only [hx, extChartAt_coe, b4cov_chartAt_infty,
    modelWithCornersSelf_coe, Function.comp_apply, id_eq]
  change b4cov_chartInf ((q t : ℂ) : OnePoint ℂ) = (q t)⁻¹
  rw [b4cov_chartInf_apply, b4cov_sphInv_coe hn, b4cov_chart0_coe]

theorem b4c_formRatio_order_aux [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w₁ w₂ : b4c_MeroForm E C hE)
    (hw₁ : (w₁ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hw₂ : (w₂ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hg₁ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 ≠ ⊤)
    (hg₂ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 ≠ ⊤)
    (x : C) :
    b4c_ord E (b4c_formRatio (hE := hE) w₁ w₂) x =
      b4c_ordForm (hE := hE) w₁ x - b4c_ordForm (hE := hE) w₂ x := by
  let F := b4c_formRatio (hE := hE) w₁ w₂
  let q := fun t ↦ HurwitzPrymRR_loc hE w₁ x t / HurwitzPrymRR_loc hE w₂ x t
  have htop₁ := b4c_meroForm_order_ne_top hE w₁ hg₁
  have htop₂ := b4c_meroForm_order_ne_top hE w₂ hg₂
  have hF := (b4c_formRatio_isMeroFun_aux hE w₁ w₂ hw₁ hw₂ hg₁ hg₂).1
  have hq : MeromorphicAt q 0 := (w₁.2.2 x).div (w₂.2.2 x)
  lift meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 to ℤ using htop₁ x with a ha
  lift meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 to ℤ using htop₂ x with b hb
  have hqo : meromorphicOrderAt q 0 = ((a - b : ℤ) : WithTop ℤ) := by
    rw [b4c_formRatio_germ_order hE w₁ w₂ x, ← ha, ← hb]
    norm_cast
  have hordform : b4c_ordForm (hE := hE) w₁ x - b4c_ordForm (hE := hE) w₂ x =
      a - b := by
    simp [b4c_ordForm, ← ha, ← hb]
  rw [hordform]
  have hreg := b4c_formRatio_punctured_chart hE w₁ w₂ htop₁ htop₂ x
  letI : (nhdsWithin x {x}ᶜ).NeBot := b4c_punctured_nhds_neBot hE x
  have hz : Tendsto (b4c_centeredCoordinate hE x) (nhdsWithin x {x}ᶜ)
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [b4c_centeredCoordinate_self hE x] using
        (b4c_centeredCoordinate_contMDiffAt hE x x
          (mem_extChartAt_source x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hs : ∀ᶠ y in nhds x, y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
        (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
      filter_upwards [hs.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hys hyx
      exact b4c_centeredCoordinate_ne hE x y hys hyx
  have hnq := hz.eventually
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hq).mp (by rw [hqo]; simp))
  obtain ⟨y, hy, hny⟩ := (hreg.and hnq).exists
  have hFyfin : F y ≠ OnePoint.infty := by
    rw [show F y = _ from hy]
    exact OnePoint.coe_ne_infty _
  have hFyne : F y ≠ (0 : ℂ) := by
    rw [show F y = _ from hy]
    exact_mod_cast hny
  by_cases hn : a - b < 0
  · have hFx : F x = OnePoint.infty := by
      unfold F b4c_formRatio
      change (if meromorphicOrderAt q 0 < 0 then OnePoint.infty else _) = _
      rw [hqo, if_pos]
      exact_mod_cast hn
    have hnc : ∃ u v, F u ≠ F v := ⟨x, y, by rw [hFx]; exact hFyfin.symm⟩
    have ht := b4c_targetLocal_order hE F hF hnc x (by
      rw [b4c_targetLocal_zero, hFx]
      rfl)
    have hgerm := b4c_targetLocal_formRatio_infty_germ hE w₁ w₂ htop₁ htop₂ x hFx
    have hi : meromorphicOrderAt (b4c_targetLocal hE F x) 0 = -(a - b) := by
      rw [meromorphicOrderAt_congr hgerm]
      change meromorphicOrderAt q⁻¹ 0 = _
      rw [meromorphicOrderAt_inv, hqo]
      simp
    dsimp only [F] at ht hi
    have hram : (b4_ramIndex E ℂ (b4c_formRatio (hE := hE) w₁ w₂) x : ℤ) =
        -(a - b) := by
      exact WithTop.coe_eq_coe.mp (ht.symm.trans hi)
    unfold b4c_ord
    change (if F x = (0 : ℂ) then _ else if F x = OnePoint.infty then _ else _) = _
    rw [hFx, if_neg (by simp), if_pos rfl, hram]
    omega
  · by_cases hz : a - b = 0
    · have hFx0 : F x ≠ (0 : ℂ) := by
        unfold F b4c_formRatio
        change (if meromorphicOrderAt q 0 < 0 then OnePoint.infty
          else if meromorphicOrderAt q 0 = 0 then
            ((meromorphicTrailingCoeffAt q 0 : ℂ) : OnePoint ℂ) else (0 : ℂ)) ≠ _
        rw [hqo]
        simp [hz, hq.meromorphicTrailingCoeffAt_ne_zero (by rw [hqo, hz]; simp)]
      have hFxi : F x ≠ OnePoint.infty := by
        unfold F b4c_formRatio
        change (if meromorphicOrderAt q 0 < 0 then OnePoint.infty
          else if meromorphicOrderAt q 0 = 0 then
            ((meromorphicTrailingCoeffAt q 0 : ℂ) : OnePoint ℂ) else (0 : ℂ)) ≠ _
        rw [hqo]
        simp [hz]
      unfold b4c_ord
      change (if F x = (0 : ℂ) then _ else if F x = OnePoint.infty then _ else _) = _
      rw [if_neg hFx0, if_neg hFxi, hz]
    · have hp : 0 < a - b := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      have hFx : F x = (0 : ℂ) := by
        unfold F b4c_formRatio
        change (if meromorphicOrderAt q 0 < 0 then OnePoint.infty
          else if meromorphicOrderAt q 0 = 0 then
            ((meromorphicTrailingCoeffAt q 0 : ℂ) : OnePoint ℂ) else (0 : ℂ)) = _
        rw [hqo]
        have hnl0 : ¬a - b < 0 := not_lt.mpr hp.le
        have hnl : ¬((a - b : ℤ) : WithTop ℤ) < 0 := by exact_mod_cast hnl0
        have hnz : ((a - b : ℤ) : WithTop ℤ) ≠ 0 := by exact_mod_cast hz
        rw [if_neg hnl, if_neg hnz]
      have hnc : ∃ u v, F u ≠ F v := ⟨x, y, by rw [hFx]; exact hFyne.symm⟩
      have ht := b4c_targetLocal_order hE F hF hnc x (by
        rw [b4c_targetLocal_zero, hFx]
        rfl)
      have hgerm := b4c_targetLocal_formRatio_zero_germ hE w₁ w₂ htop₁ htop₂ x hFx
      have heq : meromorphicOrderAt (b4c_targetLocal hE F x) 0 = (a - b : ℤ) := by
        rw [meromorphicOrderAt_congr hgerm, hqo]
      dsimp only [F] at ht heq
      have hram : (b4_ramIndex E ℂ (b4c_formRatio (hE := hE) w₁ w₂) x : ℤ) =
          a - b := by
        exact WithTop.coe_eq_coe.mp (ht.symm.trans heq)
      unfold b4c_ord
      change (if F x = (0 : ℂ) then _ else if F x = OnePoint.infty then _ else _) = _
      rw [hFx, if_pos rfl, hram]
lemma RiemannRochTop_sphere_ordered_monodromy
    (B : Set (OnePoint ℂ)) (hB : B.Finite) (hinfty : OnePoint.infty ∈ B)
    (hne : ∃ a : ℂ, (a : OnePoint ℂ) ∈ B) (y₀ : {y : OnePoint ℂ // y ∉ B}) :
    ∃ n : ℕ, ∃ j : Fin (n + 1) ≃ {a : ℂ // (a : OnePoint ℂ) ∈ B},
    let β : Fin (n + 2) → OnePoint ℂ :=
      Fin.cases OnePoint.infty (fun i ↦ ((j i : ℂ) : OnePoint ℂ))
    ∃ γ : Fin (n + 2) → FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin (n + 2) → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ →* H,
          ∀ i, φ (γ i) = v i) ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (hE' : Module.finrank ℂ E' = 1) (C' : Type) [TopologicalSpace C'] [ChartedSpace E' C'] [IsManifold 𝓘(ℂ, E') ω C']
        [T2Space C'] [CompactSpace C'] [ConnectedSpace C'] (G : Type) [Group G] [Finite G]
        [MulAction G C'] [FaithfulSMul G C'],
        (∀ g : G, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E') ω (fun x : C' ↦ g • x)) →
        ∀ f : C' → OnePoint ℂ, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, ℂ) ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥) →
        ∀ (j : Fin (n + 2)) (c : Path y₀ y₀), FundamentalGroup.fromPath ⟦c⟧ = γ j →
        ∀ (Γ : C(unitInterval, C')) (k : G), (∀ t, f (Γ t) = (c t : OnePoint ℂ)) →
          Γ 1 = k • Γ 0 → ∃ x, f x = β j ∧ b4_IsRotGen E' x k := by
  obtain ⟨g, hgeom, hout, hu⟩ := RiemannRochTop_sphere_positive_basis_outer B hB hinfty hne y₀
  obtain ⟨n, j, R, hR, w, hw0, hw, havoid, y, k, d, hd, hclass⟩ := hout
  have hu' : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ →* H,
        ∀ i, φ (g (j i)) = v i := by
    intro H _ v
    obtain ⟨φ, hφ, huniq⟩ := hu H (fun a ↦ v (j.symm a))
    refine ⟨φ, fun i ↦ by simpa using hφ (j i), ?_⟩
    intro ψ hψ
    apply huniq
    intro a
    simpa using hψ (j.symm a)
  obtain ⟨hprod, huniv⟩ := RiemannRochTop_adjoin_inverse_product (fun i ↦ g (j i)) hu'
  refine ⟨n, j, _, hprod, huniv, ?_⟩
  intro E' _ _ hE' C' _ _ _ _ _ _ G _ _ _ _ hG f hf hgal hfree i c hc Γ l hΓ hend
  induction i using Fin.cases with
  | zero =>
    apply RiemannRochTop_rotGen_infinity_circle hE' hG f hf hgal B hB hfree
      0 R (by simpa only [zero_add] using havoid) w hw hw0 k d
      (fun t ↦ by rw [zero_add]; exact hd t) c (hc.trans hclass.symm) Γ l hΓ hend
  | succ i =>
    obtain ⟨ρ, v, hv0, hv, hav, z, a, e, he, heclass⟩ := hgeom (j i)
    exact RiemannRochTop_rotGen_affine_circle hE' hG f hf hgal B hB hfree
      (j i) ρ hav v hv hv0 a e he c (hc.trans heclass.symm) Γ l hΓ hend

/-- RiemannRochTop: conjugating one free generator by another is an automorphism. -/
lemma RiemannRochTop_free_conjugate_generator {α : Type} (a b : α) (hab : a ≠ b) :
    ∃ e : FreeGroup α ≃* FreeGroup α, ∀ z,
      e (FreeGroup.of z) = if z = b then
        (FreeGroup.of a)⁻¹ * FreeGroup.of b * FreeGroup.of a else FreeGroup.of z := by
  classical
  let f : FreeGroup α →* FreeGroup α := FreeGroup.lift (fun z ↦ if z = b then
    (FreeGroup.of a)⁻¹ * FreeGroup.of b * FreeGroup.of a else FreeGroup.of z)
  let g : FreeGroup α →* FreeGroup α := FreeGroup.lift (fun z ↦ if z = b then
    FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ else FreeGroup.of z)
  have hf : f.comp g = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro z
    by_cases hz : z = b
    · subst z
      simp [f, g, hab, mul_assoc]
    · simp [f, g, hz]
  have hg : g.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro z
    by_cases hz : z = b
    · subst z
      simp [f, g, hab, mul_assoc]
    · simp [f, g, hz]
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun x ↦ congrArg (fun h : FreeGroup α →* FreeGroup α ↦ h x) hg,
    right_inv := fun x ↦ congrArg (fun h : FreeGroup α →* FreeGroup α ↦ h x) hf,
    map_mul' := f.map_mul }, ?_⟩
  intro z
  exact FreeGroup.lift_apply_of

/-- RiemannRochTop: permuting distinct free generators preserves their product up to a basis-conjugating automorphism. -/
lemma RiemannRochTop_free_reorder {α : Type} {l₁ l₂ : List α}
    (h : l₁.Perm l₂) (hn : l₁.Nodup) :
    ∃ e : FreeGroup α ≃* FreeGroup α,
      e (l₂.map FreeGroup.of).prod = (l₁.map FreeGroup.of).prod ∧
      (∀ a, IsConj (FreeGroup.of a) (e (FreeGroup.of a))) ∧
      (∀ a, a ∉ l₁ → e (FreeGroup.of a) = FreeGroup.of a) := by
  classical
  induction h with
  | nil => exact ⟨MulEquiv.refl _, rfl, (fun _ ↦ IsConj.refl _), fun _ _ ↦ rfl⟩
  | @cons a l₁ l₂ h ih =>
    obtain ⟨e, he, hc, hs⟩ := ih hn.of_cons
    refine ⟨e, ?_, hc, fun z hz ↦ hs z (fun hz' ↦ hz (List.mem_cons_of_mem _ hz'))⟩
    simp only [List.map_cons, List.prod_cons, map_mul, hs a (List.nodup_cons.mp hn).1, he]
  | swap a b l =>
    have hba : b ≠ a := fun hba ↦ (List.nodup_cons.mp hn).1 (by simp [hba])
    obtain ⟨e, he⟩ := RiemannRochTop_free_conjugate_generator a b hba.symm
    have hs : e (l.map FreeGroup.of).prod = (l.map FreeGroup.of).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro z hz
      rw [Function.comp_apply, he, ite_eq_right]
      intro hzb
      exact (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ (hzb ▸ hz))
    refine ⟨e, ?_, ?_, ?_⟩
    · simp [List.map_cons, List.prod_cons, map_mul, he, hba.symm, hs, mul_assoc]
    · intro z
      rw [he]
      split_ifs with hz
      · subst z
        exact isConj_iff.mpr ⟨(FreeGroup.of a)⁻¹, by simp⟩
      · exact IsConj.refl _
    · intro z hz
      rw [he, ite_eq_right]
      intro hzb
      exact hz (by simp [hzb])
  | @trans l₁ l₂ l₃ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁, he₁, hc₁, hs₁⟩ := ih₁ hn
    obtain ⟨e₂, he₂, hc₂, hs₂⟩ := ih₂ (h₁.nodup_iff.mp hn)
    refine ⟨e₂.trans e₁, ?_, ?_, ?_⟩
    · change e₁ (e₂ _) = _
      rw [he₂, he₁]
    · intro a
      exact (hc₁ a).trans (e₁.toMonoidHom.map_isConj (hc₂ a))
    · intro a ha
      change e₁ (e₂ _) = _
      rw [hs₂ a (fun ha₂ ↦ ha (h₁.mem_iff.mpr ha₂)), hs₁ a ha]

/-- RiemannRochTop: a one-relation presentation can be reordered by conjugating its generators. -/
lemma RiemannRochTop_presentation_reorder {α Γ : Type} [Group Γ]
    {l₁ l₂ : List α} (h : l₁.Perm l₂) (hn : l₁.Nodup) (γ : α → Γ)
    (hp : (l₁.map γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : α → H), (l₁.map v).prod = 1 →
      ∃! φ : Γ →* H, ∀ a, φ (γ a) = v a) :
    ∃ δ : α → Γ, (l₂.map δ).prod = 1 ∧
      (∀ a, IsConj (γ a) (δ a)) ∧
      ∀ (H : Type) [Group H] (v : α → H), (l₂.map v).prod = 1 →
        ∃! φ : Γ →* H, ∀ a, φ (δ a) = v a := by
  obtain ⟨e, he, hc, _⟩ := RiemannRochTop_free_reorder h hn
  let F : FreeGroup α →* Γ := FreeGroup.lift γ
  let δ : α → Γ := fun a ↦ F (e (FreeGroup.of a))
  have hmap : (l₂.map δ).prod = F (e (l₂.map FreeGroup.of).prod) := by
    simp only [map_list_prod, List.map_map, Function.comp_def, δ]
  refine ⟨δ, ?_, ?_, ?_⟩
  · rw [hmap, he]
    simpa only [F, map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of] using hp
  · intro a
    simpa only [F, FreeGroup.lift_apply_of] using F.map_isConj (hc a)
  · intro H _ v hv
    let K : FreeGroup α →* H := FreeGroup.lift v
    let V : FreeGroup α →* H := K.comp e.symm.toMonoidHom
    have hV : (l₁.map (fun a ↦ V (FreeGroup.of a))).prod = 1 := by
      have hv' : K (l₂.map FreeGroup.of).prod = 1 := by simpa only [K, map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of] using hv
      have he' : V (l₁.map FreeGroup.of).prod = K (l₂.map FreeGroup.of).prod := by
        rw [← he]
        exact congrArg K (e.symm_apply_apply _)
      simpa only [map_list_prod, List.map_map, Function.comp_def] using he'.trans hv'
    obtain ⟨φ, hφ, huniq⟩ := hu H (fun a ↦ V (FreeGroup.of a)) hV
    have hφF : φ.comp F = V := by
      apply FreeGroup.ext_hom
      simpa only [MonoidHom.comp_apply, F, FreeGroup.lift_apply_of] using hφ
    have hφδ : ∀ a, φ (δ a) = v a := by
      intro a
      change (φ.comp F) (e (FreeGroup.of a)) = v a
      rw [hφF]
      simp [V, K]
    refine ⟨φ, hφδ, ?_⟩
    intro ψ hψ
    have hψK : (ψ.comp F).comp e.toMonoidHom = K := by
      apply FreeGroup.ext_hom
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, K,
        FreeGroup.lift_apply_of, δ] using hψ
    apply huniq
    intro a
    have hEq := congrArg (fun f : FreeGroup α →* H ↦ f (e.symm (FreeGroup.of a))) hψK
    simpa [V, F] using hEq

/-- RiemannRochTop: conjugate loop classes transfer deck endpoints through a covering. -/
lemma RiemannRochTop_coveringOn_conjugate_class_lift
    {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    (f : U → X) (B : Set X) (hf : IsCoveringMapOn f Bᶜ)
    (T : C(U, U)) (hT : ∀ u, f (T u) = f u)
    {x : ↥Bᶜ} (c d : Path x x)
    (hc : IsConj (FundamentalGroup.fromPath ⟦d⟧) (FundamentalGroup.fromPath ⟦c⟧))
    (Δ : C(unitInterval, U)) (hΔ : ∀ t, f (Δ t) = (c t : X))
    (hend : Δ 1 = T (Δ 0)) :
    ∃ Γ : C(unitInterval, U), (∀ t, f (Γ t) = (d t : X)) ∧ Γ 1 = T (Γ 0) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  obtain ⟨a, ha⟩ := Quotient.exists_rep u.toPath
  have hu' : FundamentalGroup.fromPath ⟦a⟧ = u := congrArg FundamentalGroup.fromPath ha
  subst u
  have hclass : FundamentalGroup.fromPath ⟦c⟧ =
      FundamentalGroup.fromPath ⟦a.symm.trans (d.trans a.symm.symm)⟧ := by
    change FundamentalGroup.fromPath ⟦a.symm.trans (d.trans a)⟧ =
      FundamentalGroup.fromPath ⟦c⟧ at hu
    simpa only [Path.symm_symm] using hu.symm
  obtain ⟨Λ, hΛ, hΛ0, hΛ1⟩ := RiemannRochTop_coveringOn_replace_loop f B hf
    c (a.symm.trans (d.trans a.symm.symm)) hclass Δ hΔ
  apply RiemannRochTop_coveringOn_conjugated_loop_lift f B hf T hT a.symm d Λ hΛ
  rw [hΛ1, hΛ0]
  exact hend

/-- RiemannRochTop: adjoining infinity to an affine puncture enumeration enumerates the sphere punctures. -/
lemma RiemannRochTop_puncture_enumeration
    (B : Set (OnePoint ℂ)) (hi : OnePoint.infty ∈ B) {n : ℕ}
    (j : Fin n ≃ {a : ℂ // (a : OnePoint ℂ) ∈ B}) :
    ∃ e : Fin (n + 1) ≃ B, ∀ i,
      (e i : OnePoint ℂ) = Fin.cases OnePoint.infty (fun k ↦ ((j k : ℂ) : OnePoint ℂ)) i := by
  let β : Fin (n + 1) → B := Fin.cases ⟨OnePoint.infty, hi⟩
    (fun k ↦ ⟨((j k : ℂ) : OnePoint ℂ), (j k).property⟩)
  have hβ : Function.Bijective β := by
    constructor
    · intro i k h
      induction i using Fin.cases with
      | zero =>
        induction k using Fin.cases with
        | zero => rfl
        | succ k => exact False.elim (OnePoint.coe_ne_infty _ (congrArg Subtype.val h).symm)
      | succ i =>
        induction k using Fin.cases with
        | zero => exact False.elim (OnePoint.coe_ne_infty _ (congrArg Subtype.val h))
        | succ k =>
          congr 1
          apply j.injective
          exact Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h))
    · intro y
      by_cases hy : (y : OnePoint ℂ) = OnePoint.infty
      · exact ⟨0, Subtype.ext hy.symm⟩
      · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hy
        let a : {a : ℂ // (a : OnePoint ℂ) ∈ B} := ⟨z, hz ▸ y.property⟩
        refine ⟨(j.symm a).succ, ?_⟩
        apply Subtype.ext
        change ((j (j.symm a) : ℂ) : OnePoint ℂ) = y
        rw [j.apply_symm_apply]
        exact hz
  refine ⟨Equiv.ofBijective β hβ, ?_⟩
  intro i
  induction i using Fin.cases <;> rfl

/-- RiemannRochTop: any enumeration of a sphere puncture set supports the ordered monodromy presentation. -/
lemma RiemannRochTop_sphere_enumerated_full
    (B : Set (OnePoint ℂ)) (hB : B.Finite) (hinfty : OnePoint.infty ∈ B)
    (hne : ∃ a : ℂ, (a : OnePoint ℂ) ∈ B) {r : ℕ} (b : Fin r ≃ B)
    (y₀ : {y : OnePoint ℂ // y ∉ B}) :
    ∃ γ : Fin r → FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin r → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ →* H, ∀ j, φ (γ j) = k j) ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (hE' : Module.finrank ℂ E' = 1) (C' : Type) [TopologicalSpace C'] [ChartedSpace E' C'] [IsManifold 𝓘(ℂ, E') ω C']
        [T2Space C'] [CompactSpace C'] [ConnectedSpace C'] (G : Type) [Group G] [Finite G]
        [MulAction G C'] [FaithfulSMul G C'],
        (∀ g : G, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E') ω (fun x : C' ↦ g • x)) →
        ∀ f : C' → OnePoint ℂ, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, ℂ) ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥) →
        ∀ (j : Fin r) (c : Path y₀ y₀), FundamentalGroup.fromPath ⟦c⟧ = γ j →
        ∀ (Γ : C(unitInterval, C')) (k : G), (∀ t, f (Γ t) = (c t : OnePoint ℂ)) →
          Γ 1 = k • Γ 0 → ∃ x, f x = (b j : OnePoint ℂ) ∧ b4_IsRotGen E' x k := by
  obtain ⟨n, j, γ, hp, hu, hm⟩ :=
    RiemannRochTop_sphere_ordered_monodromy B hB hinfty hne y₀
  obtain ⟨e, he⟩ := RiemannRochTop_puncture_enumeration B hinfty j
  let g : B → FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ := fun a ↦ γ (e.symm a)
  have hn : (List.ofFn e).Nodup := List.nodup_ofFn.mpr e.injective
  have hb : (List.ofFn b).Nodup := List.nodup_ofFn.mpr b.injective
  have hperm : (List.ofFn e).Perm (List.ofFn b) := by
    apply (List.perm_ext_iff_of_nodup hn hb).mpr
    intro a
    constructor
    · intro _
      exact List.mem_ofFn.mpr ⟨b.symm a, b.apply_symm_apply a⟩
    · intro _
      exact List.mem_ofFn.mpr ⟨e.symm a, e.apply_symm_apply a⟩
  have hp' : ((List.ofFn e).map g).prod = 1 := by
    simpa only [List.map_ofFn, Function.comp_def, g, e.symm_apply_apply] using hp
  have hu' : ∀ (H : Type) [Group H] (v : B → H), ((List.ofFn e).map v).prod = 1 →
      ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ →* H,
        ∀ a, φ (g a) = v a := by
    intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H (fun i ↦ v (e i))
      (by simpa only [List.map_ofFn, Function.comp_def] using hv)
    refine ⟨φ, ?_, ?_⟩
    · intro a
      simpa only [e.apply_symm_apply] using hφ (e.symm a)
    · intro ψ hψ
      apply huniq
      intro i
      simpa only [g, e.symm_apply_apply] using hψ (e i)
  obtain ⟨δ, hδ, hconj, hδu⟩ := RiemannRochTop_presentation_reorder hperm hn g hp' hu'
  refine ⟨fun i ↦ δ (b i), ?_, ?_, ?_⟩
  · simpa only [List.map_ofFn, Function.comp_def] using hδ
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hδu H (fun a ↦ v (b.symm a))
      (by simpa only [List.map_ofFn, Function.comp_def, b.symm_apply_apply] using hv)
    refine ⟨φ, fun i ↦ by simpa only [b.symm_apply_apply] using hφ (b i), ?_⟩
    intro ψ hψ
    apply huniq
    intro a
    simpa only [b.apply_symm_apply] using hψ (b.symm a)
  · intro E' _ _ hE' C' _ _ _ _ _ _ G _ _ _ _ hG f hf hgal hfree i c hc Γ l hΓ hend
    obtain ⟨d, hd⟩ := Quotient.exists_rep (γ (e.symm (b i))).toPath
    have hd' : FundamentalGroup.fromPath ⟦d⟧ = γ (e.symm (b i)) :=
      congrArg FundamentalGroup.fromPath hd
    have hcd : IsConj (FundamentalGroup.fromPath ⟦d⟧) (FundamentalGroup.fromPath ⟦c⟧) := by
      rw [hd', hc]
      exact hconj (b i)
    obtain ⟨Λ, hΛ, hendΛ⟩ := RiemannRochTop_coveringOn_conjugate_class_lift f B
      (RiemannRochTop_galois_coveringOn hE' hG f hf hgal B hfree)
      ⟨fun x ↦ l • x, (hG l).continuous⟩ (hgal.1 l) c d hcd Γ hΓ hend
    obtain ⟨q, hq, hrot⟩ := hm E' hE' C' G hG f hf hgal hfree
      (e.symm (b i)) d hd' Λ l hΛ hendΛ
    refine ⟨q, hq.trans ?_, hrot⟩
    exact (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply (b i)))

/-- RiemannRochTop: the defining generators have product one and the required universal property. -/
theorem b4c_pi1_puncturedSphere_aux {r : ℕ} (b : Fin r → OnePoint ℂ)
    (hb : Function.Injective b) (y₀ : {y : OnePoint ℂ // y ∉ Set.range b}) :
    ∃ γ : Fin r → FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin r → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ →* H, ∀ j, φ (γ j) = k j) ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (hE' : Module.finrank ℂ E' = 1) (C' : Type) [TopologicalSpace C'] [ChartedSpace E' C'] [IsManifold 𝓘(ℂ, E') ω C']
        [T2Space C'] [CompactSpace C'] [ConnectedSpace C'] (G : Type) [Group G] [Finite G]
        [MulAction G C'] [FaithfulSMul G C'],
        (∀ g : G, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E') ω (fun x : C' ↦ g • x)) →
        ∀ f : C' → OnePoint ℂ, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, ℂ) ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ Set.range b → MulAction.stabilizer G x = ⊥) →
        ∀ (j : Fin r) (c : Path y₀ y₀), FundamentalGroup.fromPath ⟦c⟧ = γ j →
        ∀ (Γ : C(unitInterval, C')) (k : G), (∀ t, f (Γ t) = (c t : OnePoint ℂ)) →
          Γ 1 = k • Γ 0 → ∃ x, f x = b j ∧ b4_IsRotGen E' x k := by
  by_cases hr0 : r = 0
  · subst r
    exact RiemannRochTop_unpunctured_full b hb y₀
  by_cases hr1 : r = 1
  · subst r
    exact RiemannRochTop_single_puncture_full b hb y₀
  have hr : 2 ≤ r := by omega
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  obtain ⟨e, he, hehol, _⟩ := RiemannRochTop_move_puncture_biholomorphic (b i₀)
  let b' : Fin r → OnePoint ℂ := e ∘ b
  have hb' : Function.Injective b' := e.injective.comp hb
  have hi : OnePoint.infty ∈ Set.range b' := ⟨i₀, he⟩
  have hn : ∃ a : ℂ, (a : OnePoint ℂ) ∈ Set.range b' := by
    have hne : b' i₁ ≠ OnePoint.infty := by
      rw [← he]
      intro h
      have hh := hb (e.injective h)
      have := congrArg Fin.val hh
      simp only [i₀, i₁] at this
      omega
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hne
    exact ⟨a, ⟨i₁, ha.symm⟩⟩
  let eB : {y : OnePoint ℂ // y ∉ Set.range b} ≃ₜ
      {y : OnePoint ℂ // y ∉ Set.range b'} :=
    e.subtype (fun y ↦ by simp [b', Set.mem_range, Function.comp_def])
  obtain ⟨δ, hp, hu, hm⟩ := RiemannRochTop_sphere_enumerated_full
    (Set.range b') (Set.finite_range b') hi hn (Equiv.ofInjective b' hb') (eB y₀)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map eB y₀
  refine ⟨fun i ↦ g.symm (δ i), ?_, ?_, ?_⟩
  · have h := congrArg g.symm hp
    simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_one] using h
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H v hv
    refine ⟨φ.comp g.toMonoidHom, ?_, ?_⟩
    · intro i
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.apply_symm_apply] using hφ i
    · intro ψ hψ
      have heq : ψ.comp g.symm.toMonoidHom = φ := huniq _ hψ
      ext x
      have hx := congrArg (fun f ↦ f (g x)) heq
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.symm_apply_apply] using hx
  · intro E' _ _ hE' C' _ _ _ _ _ _ G _ _ _ _ hG f hf hgal hfree i c hc Γ l hΓ hend
    have hgal' : b4_IsGaloisCover G (e ∘ f) := by
      refine ⟨fun k x ↦ congrArg e (hgal.1 k x), ?_⟩
      intro x y hxy
      exact hgal.2 x y (e.injective hxy)
    have hfree' : ∀ x, (e ∘ f) x ∉ Set.range b' → MulAction.stabilizer G x = ⊥ := by
      intro x hx
      apply hfree x
      rintro ⟨j, hj⟩
      exact hx ⟨j, congrArg e hj⟩
    have hc' : FundamentalGroup.fromPath ⟦c.map eB.continuous⟧ = δ i := by
      rw [← hg, hc, g.apply_symm_apply]
    obtain ⟨q, hq, hrot⟩ := hm E' hE' C' G hG (e ∘ f) (hehol.comp hf) hgal' hfree'
      i (c.map eB.continuous) hc' Γ l (fun t ↦ congrArg e (hΓ t)) hend
    exact ⟨q, e.injective hq, hrot⟩

/-- Evaluation of a holomorphic form on the chosen generator of a tangent line. -/
def RiemannRochEichler_eval (hE : Module.finrank ℂ E = 1) (p : C) :
    b3_HolForm E C →ₗ[ℂ] ℂ where
  toFun w := w.1 ⟨p, b4cov_lineEquiv hE 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsManifold 𝓘(ℂ, E) ω C] in
/-- A complex curve has nontrivial punctured neighborhoods. -/
lemma RiemannRochEichler_nhdsNE_neBot (hE : Module.finrank ℂ E = 1) (p : C) :
    NeBot (𝓝[≠] p) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  refine ⟨fun h ↦ ?_⟩
  have hp : IsOpen ({p} : Set C) := (isOpen_singleton_iff_punctured_nhds p).mpr h
  have he : IsOpen ({chartAt E p p} : Set E) := by
    simpa only [Set.image_singleton] using
      (chartAt E p).isOpen_image_of_subset_source hp
        (Set.singleton_subset_iff.mpr (mem_chart_source E p))
  exact not_isOpen_singleton (chartAt E p p) he

/-- Evaluations on any dense set still span the dual of the holomorphic forms. -/
lemma RiemannRochEichler_eval_span_dense [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : Dense S) :
    Submodule.span ℂ (Set.range (fun p : S ↦ RiemannRochEichler_eval hE p.1)) = ⊤ := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have : Module.Finite ℂ (b3_HolForm E C) := b3Forms_holForm_finiteDimensional hE
  apply Submodule.span_eq_top_of_ne_zero
  intro w hw
  by_contra h
  push Not at h
  apply hw
  apply Subtype.ext
  have hd := hS.preimage (FiberBundle.isOpenMap_proj E (TangentSpace 𝓘(ℂ, E)))
  apply Continuous.ext_on hd w.property.1.continuous continuous_zero
  intro v hv
  have hp : w.1 ⟨v.1, b4cov_lineEquiv hE 1⟩ = 0 :=
    h (RiemannRochEichler_eval hE v.1) ⟨⟨v.1, hv⟩, rfl⟩
  have hv' : v.2 = (b4cov_lineEquiv hE).symm v.2 • b4cov_lineEquiv hE 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact ((b4cov_lineEquiv hE).apply_symm_apply (v.2 : E)).symm
  change w.1 ⟨v.1, v.2⟩ = 0
  calc
    w.1 ⟨v.1, v.2⟩ = w.1 ⟨v.1, (b4cov_lineEquiv hE).symm v.2 •
        b4cov_lineEquiv hE 1⟩ := congrArg (fun u : E ↦ w.1 ⟨v.1, u⟩) hv'
    _ = (b4cov_lineEquiv hE).symm v.2 * w.1 ⟨v.1, b4cov_lineEquiv hE 1⟩ :=
      HurwitzPrymRR_IsLinear.smul w.property.2 _ _ _
    _ = 0 := mul_eq_zero_of_right _ hp

/-- Distinct auxiliary points give a normalized basis of holomorphic differentials. -/
lemma RiemannRochEichler_normalized_basis_away
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : Set C) (hF : F.Finite) :
    ∃ (ι : Type) (p : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C)),
      Finite ι ∧ Function.Injective p ∧ (∀ i, p i ∉ F) ∧
      ∀ i j, RiemannRochEichler_eval hE (p i) (b j) = if i = j then 1 else 0 := by
  classical
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have : Module.Finite ℂ (b3_HolForm E C) := b3Forms_holForm_finiteDimensional hE
  have : ∀ p : C, NeBot (𝓝[≠] p) := RiemannRochEichler_nhdsNE_neBot hE
  have hd : Dense Fᶜ := by
    simpa only [← Set.compl_eq_univ_sdiff] using dense_univ.sdiff_finite hF
  let v := fun p : (Fᶜ : Set C) ↦ RiemannRochEichler_eval hE p.1
  obtain ⟨ι, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℂ v
  have htop : Submodule.span ℂ (Set.range (v ∘ a)) = ⊤ :=
    hspan.trans (RiemannRochEichler_eval_span_dense hE Fᶜ hd)
  let d : Module.Basis ι ℂ (Module.Dual ℂ (b3_HolForm E C)) :=
    Module.Basis.mk hlin (by rw [htop])
  have : Finite ι := hlin.finite
  letI : Fintype ι := Fintype.ofFinite ι
  let b := d.dualBasis.map (Module.evalEquiv ℂ (b3_HolForm E C)).symm
  refine ⟨ι, fun i ↦ (a i).1, b, inferInstance, Subtype.val_injective.comp ha,
    fun i ↦ (a i).2, ?_⟩
  intro i j
  have hdi : d i = RiemannRochEichler_eval hE (a i).1 := by
    simp only [d, Module.Basis.mk_apply, Function.comp_apply, v]
  change RiemannRochEichler_eval hE (a i).1
    ((Module.evalEquiv ℂ (b3_HolForm E C)).symm (d.dualBasis j)) = _
  rw [← hdi, Module.apply_evalEquiv_symm_apply, Module.Basis.dualBasis_apply_self]


theorem RiemannRochEichler_inverse_coordinate_punctured
    (hE : Module.finrank ℂ E = 1) (x : C) :
    Tendsto (fun t : ℂ ↦ (extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)) (𝓝[≠] 0) (𝓝[≠] x) := by
  let φ := extChartAt 𝓘(ℂ, E) x
  let L := b4cov_lineEquiv hE
  have hx : x ∈ φ.source := mem_extChartAt_source x
  have ha : Continuous (fun t : ℂ ↦ φ x + L t) := continuous_const.add L.continuous
  have ht : ∀ᶠ t : ℂ in 𝓝 0, φ x + L t ∈ φ.target :=
    ha.continuousAt.preimage_mem_nhds (by
      have hh : φ.target ∈ 𝓝 (φ x) :=
        (isOpen_extChartAt_target x).mem_nhds (φ.map_source hx)
      simpa only [map_zero, add_zero] using hh)
  have hc : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have hh := ((continuousOn_extChartAt_symm x).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hx))).tendsto
    change Tendsto φ.symm (𝓝 (φ x)) (𝓝 (φ.symm (φ x))) at hh
    rwa [φ.left_inv hx] at hh
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply hc.comp
    simpa only [map_zero, add_zero] using (ha.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
    change φ.symm (φ x + L t) ≠ x
    intro he
    have hh := congrArg φ he
    rw [φ.right_inv ht] at hh
    have hz : L t = 0 := add_left_cancel (hh.trans (add_zero (φ x)).symm)
    exact hne (L.map_eq_zero_iff.mp hz)


/-- Punctured centred coordinates avoid every finite subset of the surface. -/
lemma RiemannRochEichler_coordinate_avoid_finite [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite) (p : C) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z) ∉ S := by
  have ha : ∀ᶠ x in 𝓝[≠] p, x ∉ S := by
    have hs : (S \ {p})ᶜ ∈ 𝓝 p :=
      hS.sdiff.isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with x hx hxp
    exact fun h ↦ hx ⟨h, hxp⟩
  exact RiemannRochEichler_inverse_coordinate_punctured hE p ha


/-- In a planar parameter, a holomorphic sphere-valued map has a meromorphic affine value. -/
lemma RiemannRochEichler_affine_meromorphic (f : ℂ → OnePoint ℂ) (z : ℂ)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z) :
    MeromorphicAt (fun t ↦ (f t).elim 0 id) z := by
  have h := (contMDiffAt_iff.mp hf).2
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, Function.comp_id,
    PartialEquiv.refl_coe, id_eq] at h
  have hA : AnalyticAt ℂ (chartAt ℂ (f z) ∘ f) z := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using h.analyticAt
  cases hp : f z using OnePoint.rec with
  | coe a =>
    rw [hp, b4cov_chartAt_coe] at hA
    have hev : ∀ᶠ t in 𝓝 z, f t ≠ OnePoint.infty :=
      hf.continuousAt.eventually_ne (by rw [hp]; exact OnePoint.coe_ne_infty a)
    apply hA.meromorphicAt.congr
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp ht
    rw [Function.comp_apply, ← hb, b4cov_chart0_coe]
    rfl
  | infty =>
    rw [hp, b4cov_chartAt_infty] at hA
    have hev : ∀ᶠ t in 𝓝 z, f t ≠ ((0 : ℂ) : OnePoint ℂ) :=
      hf.continuousAt.eventually_ne (by rw [hp]; exact (OnePoint.coe_ne_infty 0).symm)
    apply hA.meromorphicAt.inv.congr
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ht
    change (b4cov_chartInf (f t))⁻¹ = (f t).elim 0 id
    cases hft : f t using OnePoint.rec with
    | infty => simp only [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe,
        inv_zero, OnePoint.elim_infty]
    | coe b =>
      have hb : b ≠ 0 := fun hb ↦ ht (hft.trans (congrArg (fun w : ℂ ↦ (w : OnePoint ℂ)) hb))
      rw [b4cov_chartInf_apply, b4cov_chart0_sphInv hb, inv_inv]
      rfl

/-- A meromorphic function has a meromorphic coefficient in each centred line coordinate. -/
lemma RiemannRochEichler_fun_loc_meromorphic (hE : Module.finrank ℂ E = 1)
    (f : b4c_MeroFun E C) (p : C) :
    MeromorphicAt (fun z : ℂ ↦
      (f ((extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))).elim 0 id) 0 := by
  let A : ℂ → E := fun z ↦ extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z
  have hA : ContDiff ℂ ω A :=
    contDiff_const.add (b4cov_lineEquiv hE).toContinuousLinearMap.contDiff
  have hA0 : A 0 = extChartAt 𝓘(ℂ, E) p p := by simp only [A, map_zero, add_zero]
  have ht : A 0 ∈ (extChartAt 𝓘(ℂ, E) p).target := by
    rw [hA0]
    exact mem_extChartAt_target p
  have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (extChartAt 𝓘(ℂ, E) p).symm (A 0) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ht)
  apply RiemannRochEichler_affine_meromorphic
  exact (f.property.1 _).comp 0 (hi.comp 0 hA.contMDiff.contMDiffAt)


/-- Multiplication by a meromorphic function preserves meromorphic differentials. -/
lemma RiemannRochEichler_mul_meroForm (hE : Module.finrank ℂ E = 1)
    (f : b4c_MeroFun E C) (w : b4c_MeroForm E C hE) :
    b4c_IsMeroForm hE (fun v : TangentBundle 𝓘(ℂ, E) C ↦
      (f v.1).elim 0 id * w v) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · intro x a v u
    change (f x).elim 0 id * w ⟨x, a • v + u⟩ =
      a * ((f x).elim 0 id * w ⟨x, v⟩) + (f x).elim 0 id * w ⟨x, u⟩
    rw [w.property.1 x a v u]
    ring
  · exact (RiemannRochEichler_fun_loc_meromorphic hE f p).mul (w.property.2 p)

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
