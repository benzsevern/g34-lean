module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part07Part1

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

/-- RiemannRochAna: the affine sphere differential is linear in each tangent fibre. -/
theorem RiemannRochAna_sphere_differential_linear :
    HurwitzPrymRR_IsLinear b4c_dz_sphere := by
  intro x a v w
  dsimp only [b4c_dz_sphere]
  split_ifs <;> simp_all [smul_eq_mul]

/-- RiemannRochAna: the affine coefficient of the sphere differential is constant. -/
theorem RiemannRochAna_sphere_differential_affine (z t v : ℂ) :
    b4cov_coef b4c_dz_sphere (z : OnePoint ℂ) v t = v := by
  have ht : (t : OnePoint ℂ) ∈
      (extChartAt 𝓘(ℂ, ℂ) (z : OnePoint ℂ)).source := by
    rw [extChartAt_source, b4cov_chartAt_coe]
    rw [b4cov_chart0_source]
    exact ⟨t, rfl⟩
  have hv := b4cov_triv_vec (z : OnePoint ℂ) (t : OnePoint ℂ) ht v
  rw [TangentBundle.trivializationAt_apply] at hv
  simp only [b4cov_chartAt_coe, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ] at hv
  have hid : ⇑(b4cov_chart0.extend 𝓘(ℂ, ℂ)) ∘
      ⇑(b4cov_chart0.extend 𝓘(ℂ, ℂ)).symm = id := by
    funext w
    simp [b4cov_chart0_symm, b4cov_chart0_coe]
  rw [hid, fderiv_id] at hv
  unfold b4cov_coef
  rw [extChartAt_coe_symm, b4cov_chartAt_coe]
  simp only [Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq, b4cov_chart0_symm]
  change b4c_dz_sphere ⟨b4cov_chart0.symm t, b4cov_vec (z : OnePoint ℂ) (b4cov_chart0.symm t) v⟩ = v
  rw [b4cov_chart0_symm]
  simpa [b4c_dz_sphere] using hv

#print axioms RiemannRochAna_sphere_differential_linear
#print axioms RiemannRochAna_sphere_differential_affine

/-- RiemannRochAna: the reciprocal-chart coefficient of the sphere differential has a double pole. -/
theorem RiemannRochAna_sphere_differential_reciprocal (t v : ℂ) (ht : t ≠ 0) :
    b4cov_coef b4c_dz_sphere OnePoint.infty v t = -(t⁻¹)^2 * v := by
  have hpt : b4cov_chartInf.symm t = (t⁻¹ : ℂ) := by
    rw [b4cov_chartInf_symm, b4cov_sphInv_coe ht]
  have hs : ((t⁻¹ : ℂ) : OnePoint ℂ) ∈
      (extChartAt 𝓘(ℂ, ℂ) OnePoint.infty).source := by
    rw [extChartAt_source, b4cov_chartAt_infty]
    rw [← hpt]
    exact b4cov_chartInf_symm_mem t
  have hv := b4cov_triv_vec OnePoint.infty ((t⁻¹ : ℂ) : OnePoint ℂ) hs v
  rw [TangentBundle.trivializationAt_apply] at hv
  simp only [b4cov_chartAt_coe, b4cov_chartAt_infty, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ] at hv
  have hF : (⇑(b4cov_chartInf.extend 𝓘(ℂ, ℂ)) ∘
      ⇑(b4cov_chart0.extend 𝓘(ℂ, ℂ)).symm) =ᶠ[𝓝 t⁻¹] fun u ↦ u⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds (inv_ne_zero ht)] with u hu
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
      b4cov_chart0_symm, b4cov_chartInf_apply, b4cov_chart0_sphInv hu]
  have hz : (b4cov_chart0.extend 𝓘(ℂ, ℂ)) ((t⁻¹ : ℂ) : OnePoint ℂ) = t⁻¹ := by
    simp [b4cov_chart0_coe]
  rw [hz, hF.fderiv_eq, fderiv_inv] at hv
  change (show ℂ from b4cov_vec OnePoint.infty ((t⁻¹ : ℂ) : OnePoint ℂ) v) * -((t⁻¹)^2)⁻¹ = v at hv
  have he : (show ℂ from b4cov_vec OnePoint.infty ((t⁻¹ : ℂ) : OnePoint ℂ) v) = -(t⁻¹)^2 * v := by
    calc
      _ = ((show ℂ from b4cov_vec OnePoint.infty ((t⁻¹ : ℂ) : OnePoint ℂ) v) *
          -((t⁻¹)^2)⁻¹) * (-(t⁻¹)^2) := by field_simp
      _ = _ := by rw [hv]; ring
  unfold b4cov_coef
  rw [extChartAt_coe_symm, b4cov_chartAt_infty]
  simp only [Function.comp_apply, modelWithCornersSelf_coe_symm, id_eq, hpt]
  change b4c_dz_sphere ⟨b4cov_chartInf.symm t, b4cov_vec OnePoint.infty (b4cov_chartInf.symm t) v⟩ = _
  rw [hpt]
  simpa [b4c_dz_sphere] using he

#print axioms RiemannRochAna_sphere_differential_reciprocal

/-- RiemannRochAna: in a centred affine coordinate the sphere differential has nonzero constant coefficient. -/
theorem RiemannRochAna_sphere_differential_loc_finite (z : ℂ) :
    HurwitzPrymRR_loc (by simp) b4c_dz_sphere (z : OnePoint ℂ) =
      fun _ ↦ b4cov_lineEquiv (show Module.finrank ℂ ℂ = 1 by simp) 1 := by
  funext t
  exact RiemannRochAna_sphere_differential_affine z _ _

/-- RiemannRochAna: the affine sphere differential has meromorphic coefficients in both charts. -/
theorem RiemannRochAna_sphere_differential_meromorphic (x : OnePoint ℂ) :
    MeromorphicAt (HurwitzPrymRR_loc (by simp) b4c_dz_sphere x) 0 := by
  induction x using OnePoint.rec with
  | coe z =>
    rw [RiemannRochAna_sphere_differential_loc_finite]
    exact analyticAt_const.meromorphicAt
  | infty =>
    let L := b4cov_lineEquiv (show Module.finrank ℂ ℂ = 1 by simp)
    have hm : MeromorphicAt (fun t : ℂ ↦ -((L t)⁻¹)^2 * L 1) 0 :=
      (((L.analyticAt 0).meromorphicAt.inv.pow 2).neg).mul analyticAt_const.meromorphicAt
    apply hm.congr
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hLt : L t ≠ 0 := L.map_ne_zero_iff.mpr ht0
    have hzero : extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ) OnePoint.infty = 0 := by
      change b4cov_chartInf OnePoint.infty = 0
      rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
    simp only [HurwitzPrymRR_loc, hzero, zero_add]
    exact (RiemannRochAna_sphere_differential_reciprocal (L t) (L 1) hLt).symm

#print axioms RiemannRochAna_sphere_differential_meromorphic

/-- RiemannRochAna: the local pullback formula preserves meromorphic coefficients. -/
theorem RiemannRochAna_pullback_meromorphic
    (hE : Module.finrank ℂ E = 1) {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y]
    (hE' : Module.finrank ℂ E' = 1) (f : C → Y)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f)
    (θ : TangentBundle 𝓘(ℂ, E') Y → ℂ) (hθ : b4c_IsMeroForm hE' θ) (x : C) :
    MeromorphicAt (HurwitzPrymRR_loc hE (b3_pullback E E' f θ) x) 0 := by
  letI : FiniteDimensional ℂ E' := Module.finite_of_finrank_eq_succ hE'
  letI : CompleteSpace E' := FiniteDimensional.complete ℂ E'
  let T := b4cov_transport hE hE' (b4cov_expr E E' f x (f x))
    (extChartAt 𝓘(ℂ, E) x x)
  have hG := b4cov_analyticAt_chart f hf x (f x)
    (extChartAt 𝓘(ℂ, E) x x) (mem_extChartAt_target x) (by
      rw [extChartAt_to_inv]; exact mem_extChartAt_source (f x))
  have hT : AnalyticAt ℂ T 0 := b4cov_transport_analyticAt hE hE' hG
  have hT0 : T 0 = 0 := b4cov_transport_zero hE hE' _ _
  have hm : MeromorphicAt (HurwitzPrymRR_loc hE' θ (f x)) (T 0) := by
    rw [hT0]; exact hθ.2 (f x)
  have hp := (hm.comp_analyticAt hT).mul hT.deriv.meromorphicAt
  apply hp.congr
  have he := HurwitzPrymRR_loc_pullback hE hE' f hf x (f x)
    (mem_extChartAt_source (f x)) θ hθ.1
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simpa only [T, Pi.mul_apply, Function.comp_apply, sub_self, map_zero, zero_add] using ht.symm

#print axioms RiemannRochAna_pullback_meromorphic

/-- RiemannRochAna: a nonconstant sphere map pulls the affine differential back to a form with a nonzero germ. -/
theorem RiemannRochAna_pullback_sphere_differential [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (f : C → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) (hnc : ∃ x y, f x ≠ f y) :
    ∃ w : b4c_MeroForm E C hE,
      (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 ∧
      ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤ := by
  let θ := b3_pullback E ℂ f b4c_dz_sphere
  have hθ : b4c_IsMeroForm hE θ := by
    refine ⟨?_, RiemannRochAna_pullback_meromorphic hE (by simp) f hf _
      ⟨RiemannRochAna_sphere_differential_linear,
        RiemannRochAna_sphere_differential_meromorphic⟩⟩
    intro x a v w
    change b4c_dz_sphere ⟨f x, (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) (a • v + w)⟩ = _
    rw [map_add, map_smul]
    exact RiemannRochAna_sphere_differential_linear (f x) a _ _
  obtain ⟨x, hx⟩ := b4cov_surjective (by simp : Module.finrank ℂ ℂ = 1) f hf hnc (0 : ℂ)
  have ho := HurwitzPrymRR_ord_pullback hE (by simp) f hf hnc x b4c_dz_sphere
    RiemannRochAna_sphere_differential_linear
    (RiemannRochAna_sphere_differential_meromorphic (f x))
  have hL : b4cov_lineEquiv (show Module.finrank ℂ ℂ = 1 by simp) 1 ≠ 0 :=
    (b4cov_lineEquiv _).map_ne_zero_iff.mpr one_ne_zero
  rw [hx, RiemannRochAna_sphere_differential_loc_finite,
    meromorphicOrderAt_const, if_neg hL, zero_mul, zero_add] at ho
  have horder : meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 ≠ ⊤ := by
    rw [ho]
    exact WithTop.coe_ne_top
  refine ⟨⟨θ, hθ⟩, ?_, x, horder⟩
  intro he
  change θ = 0 at he
  apply horder
  rw [he]
  change meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0 = ⊤
  rw [meromorphicOrderAt_const, if_pos rfl]

theorem b4c_exists_meroForm_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) : ∃ w : b4c_MeroForm E C hE,
      (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 ∧
      ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤ := by
  haveI : Infinite C := not_finite_iff_infinite.mp (by
    intro h
    letI := h
    obtain ⟨y, hy⟩ := RiemannRochAna_exists_unmarked hE (Classical.arbitrary C) (id : C → C)
    exact hy ⟨y, rfl⟩)
  let p : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) ↪ C :=
    ⟨fun i ↦ Infinite.natEmbedding C i.val,
      (Infinite.natEmbedding C).injective.comp Fin.val_injective⟩
  obtain ⟨f, hnc, _⟩ := b4c_exists_meroFun_aux hE p p.injective
  exact RiemannRochAna_pullback_sphere_differential hE f f.property.1 hnc

#print axioms RiemannRochAna_pullback_sphere_differential
#print axioms b4c_exists_meroForm_aux

/-- RiemannRochAna: every scalar meromorphic germ has an analytic sphere-valued extension. -/
theorem RiemannRochAna_meromorphic_germ_sphere_extension {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) :
    ∃ F : ℂ → OnePoint ℂ, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F x ∧
      ∀ᶠ z in 𝓝[≠] x, F z = ((f z : ℂ) : OnePoint ℂ) := by
  by_cases ho : 0 ≤ meromorphicOrderAt f x
  · obtain ⟨g, hg, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp ho
    refine ⟨fun z ↦ (g z : OnePoint ℂ),
      b4cov_coe_contMDiff.contMDiffAt.comp x hg.contDiffAt.contMDiffAt, ?_⟩
    filter_upwards [hfg] with z hz
    rw [hz]
  · have hneg : meromorphicOrderAt f x < 0 := lt_of_not_ge ho
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
    have hnneg : n < 0 := by exact_mod_cast (hn ▸ hneg)
    have hinv : 0 ≤ meromorphicOrderAt f⁻¹ x := by
      rw [meromorphicOrderAt_inv, ← hn]
      exact_mod_cast neg_nonneg.mpr hnneg.le
    obtain ⟨g, hg, hfg⟩ := hf.inv.meromorphicOrderAt_nonneg_iff.mp hinv
    refine ⟨fun z ↦ b4cov_sphInv (g z : OnePoint ℂ),
      RiemannRochAna_inverse_coe_holomorphic.contMDiffAt.comp x hg.contDiffAt.contMDiffAt, ?_⟩
    have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp hneg.ne_top
    filter_upwards [hfg, hne] with z hz hzf
    have hgz : g z = (f z)⁻¹ := hz.symm
    rw [hgz, b4cov_sphInv_coe (inv_ne_zero hzf), inv_inv]

#print axioms RiemannRochAna_meromorphic_germ_sphere_extension

/-- RiemannRochAna: punctured neighbourhoods on a complex curve are nonempty filters. -/
theorem RiemannRochAna_punctured_neBot (hE : Module.finrank ℂ E = 1) (x : C) :
    (𝓝[≠] x).NeBot := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have hn : ∀ᶠ z in 𝓝[≠] (e x), e.symm z ≠ x := by
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hx)),
      self_mem_nhdsWithin] with z hz hzx
    intro he
    have hzx' : z ≠ e x := hzx
    apply hzx'
    rw [← e.right_inv hz, he]
  have ht : Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, hn⟩
  exact ht.neBot

/-- RiemannRochAna: analytic extensions of compatible punctured germs agree near their centres. -/
theorem RiemannRochAna_glue_punctured_germs [T1Space C]
    [∀ x : C, (𝓝[≠] x).NeBot] (f : C → OnePoint ℂ) (F : C → C → OnePoint ℂ)
    (hF : ∀ x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (F x) x)
    (hfg : ∀ x, F x =ᶠ[𝓝[≠] x] f) :
    ∀ x, (fun y ↦ F y y) =ᶠ[𝓝 x] F x := by
  intro x
  have he : ∀ᶠ z in 𝓝 x, z ≠ x → F x z = f z := by
    simpa only [Filter.EventuallyEq, eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hfg x
  have ha := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hF x)
  filter_upwards [he.eventually_nhds, ha] with y hy hya
  by_cases hyx : y = x
  · subst y; rfl
  have hxy : F x =ᶠ[𝓝 y] f := by
    filter_upwards [hy, eventually_ne_nhds hyx] with z hz hzx
    exact hz hzx
  have hsame : F y =ᶠ[𝓝[≠] y] F x :=
    (hfg y).trans (hxy.filter_mono nhdsWithin_le_nhds).symm
  exact ((hF y).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hya.continuousAt).mp hsame |>.self_of_nhds

/-- RiemannRochAna: compatible analytic punctured extensions define a global analytic map. -/
theorem RiemannRochAna_analytic_of_punctured_extensions [T1Space C]
    [∀ x : C, (𝓝[≠] x).NeBot] (f : C → OnePoint ℂ)
    (h : ∀ x, ∃ F : C → OnePoint ℂ,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F x ∧ F =ᶠ[𝓝[≠] x] f) :
    ∃ F : C → OnePoint ℂ, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F ∧
      ∀ x, F =ᶠ[𝓝[≠] x] f := by
  choose F hF hg using h
  have he := RiemannRochAna_glue_punctured_germs f F hF hg
  refine ⟨fun x ↦ F x x, fun x ↦ (hF x).congr_of_eventuallyEq (he x), ?_⟩
  intro x
  exact ((he x).filter_mono nhdsWithin_le_nhds).trans (hg x)

/-- RiemannRochAna: a scalar meromorphic germ in a centred surface chart extends to the sphere. -/
theorem RiemannRochAna_surface_meromorphic_extension
    (hE : Module.finrank ℂ E = 1) (f : C → ℂ) (x : C)
    (hf : MeromorphicAt (fun t : ℂ ↦ f ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0) :
    ∃ F : C → OnePoint ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F x ∧
      ∀ᶠ y in 𝓝[≠] x, F y = ((f y : ℂ) : OnePoint ℂ) := by
  obtain ⟨F, hF, hfg⟩ := RiemannRochAna_meromorphic_germ_sphere_extension hf
  let z := RiemannRochAna_coordinate hE x
  have hz : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω z x :=
    RiemannRochAna_coordinate_analytic hE x x (mem_extChartAt_source x)
  have hz0 : z x = 0 := RiemannRochAna_coordinate_self hE x
  have hs : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
    (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have ht : Tendsto z (𝓝[≠] x) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hz0] using hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hys hyx
      exact RiemannRochAna_coordinate_ne hE x y hys hyx
  refine ⟨F ∘ z, ?_, ?_⟩
  · apply ContMDiffAt.comp x _ hz
    rwa [hz0]
  · filter_upwards [ht hfg, hs.filter_mono nhdsWithin_le_nhds] with y hy hys
    change F (z y) = _
    rw [hy]
    congr 2
    have he : extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE (z y) =
        extChartAt 𝓘(ℂ, E) x y := by
      dsimp only [z, RiemannRochAna_coordinate]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      abel
    rw [he, (extChartAt 𝓘(ℂ, E) x).left_inv hys]

/-- RiemannRochAna: scalar meromorphic representatives in surface charts normalize to analytic sphere maps. -/
theorem RiemannRochAna_normalize_meromorphic [T1Space C]
    (hE : Module.finrank ℂ E = 1) (f : C → ℂ)
    (hf : ∀ x, MeromorphicAt (fun t : ℂ ↦ f ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0) :
    ∃ F : C → OnePoint ℂ, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F ∧
      ∀ x, ∀ᶠ y in 𝓝[≠] x, F y = ((f y : ℂ) : OnePoint ℂ) := by
  letI : ∀ x : C, (𝓝[≠] x).NeBot := RiemannRochAna_punctured_neBot hE
  exact RiemannRochAna_analytic_of_punctured_extensions (fun y ↦ (f y : OnePoint ℂ))
    (fun x ↦ RiemannRochAna_surface_meromorphic_extension hE f x (hf x))

#print axioms RiemannRochAna_punctured_neBot
#print axioms RiemannRochAna_surface_meromorphic_extension
#print axioms RiemannRochAna_normalize_meromorphic
#print axioms RiemannRochAna_glue_punctured_germs
#print axioms RiemannRochAna_analytic_of_punctured_extensions

/-- RiemannRochAna: normalization preserves values wherever the scalar representative is continuous. -/
theorem RiemannRochAna_normalization_value
    (hE : Module.finrank ℂ E = 1) (f : C → ℂ) (F : C → OnePoint ℂ) (x : C)
    (hF : ContinuousAt F x) (hf : ContinuousAt f x)
    (he : ∀ᶠ y in 𝓝[≠] x, F y = ((f y : ℂ) : OnePoint ℂ)) :
    F x = ((f x : ℂ) : OnePoint ℂ) := by
  letI := RiemannRochAna_punctured_neBot hE x
  exact (hF.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (OnePoint.continuous_coe.continuousAt.comp hf)).mp he |>.self_of_nhds

/-- RiemannRochAna: a meromorphic scalar representative with a regular point gives a meromorphic function. -/
theorem RiemannRochAna_normalize_to_meroFun [T1Space C]
    (hE : Module.finrank ℂ E = 1) (f : C → ℂ)
    (hf : ∀ x, MeromorphicAt (fun t : ℂ ↦ f ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0)
    (x₀ : C) (h₀ : ContinuousAt f x₀) :
    ∃ F : b4c_MeroFun E C,
      (∀ x, ∀ᶠ y in 𝓝[≠] x, F y = ((f y : ℂ) : OnePoint ℂ)) ∧
      ∀ x, ContinuousAt f x → F x = ((f x : ℂ) : OnePoint ℂ) := by
  obtain ⟨F, hF, he⟩ := RiemannRochAna_normalize_meromorphic hE f hf
  have hval (x : C) (hx : ContinuousAt f x) : F x = ((f x : ℂ) : OnePoint ℂ) :=
    RiemannRochAna_normalization_value hE f F x (hF x).continuousAt hx (he x)
  refine ⟨⟨F, hF, x₀, ?_⟩, he, hval⟩
  rw [hval x₀ h₀]
  exact OnePoint.coe_ne_infty _

#print axioms RiemannRochAna_normalization_value
#print axioms RiemannRochAna_normalize_to_meroFun
/-- RiemannRochAna: the inverse centred coordinate carries punctured neighbourhoods to punctured neighbourhoods. -/
theorem RiemannRochAna_inverse_coordinate_punctured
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

/-- RiemannRochAna: normalization preserves the scalar germ in every centred chart. -/
theorem RiemannRochAna_normalization_local_germ
    (hE : Module.finrank ℂ E = 1) (f : C → ℂ) (F : C → OnePoint ℂ) (x : C)
    (he : ∀ᶠ y in 𝓝[≠] x, F y = ((f y : ℂ) : OnePoint ℂ)) :
    (fun t : ℂ ↦ (F ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))).elim 0 id) =ᶠ[𝓝[≠] 0]
    (fun t : ℂ ↦ f ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) := by
  filter_upwards [RiemannRochAna_inverse_coordinate_punctured hE x he] with t ht
  rw [ht]
  rfl

#print axioms RiemannRochAna_inverse_coordinate_punctured
#print axioms RiemannRochAna_normalization_local_germ
/-- RiemannRochAna: the finite-value representative is the affine chart coordinate on its source. -/
theorem RiemannRochAna_finiteValue_chart0 (p : OnePoint ℂ) (hp : p ∈ b4cov_chart0.source) :
    p.elim 0 id = b4cov_chart0 p := by
  rw [b4cov_chart0_source] at hp
  obtain ⟨z, rfl⟩ := hp
  exact (b4cov_chart0_coe z).symm

/-- RiemannRochAna: the finite-value representative is the inverse reciprocal coordinate on its source. -/
theorem RiemannRochAna_finiteValue_chartInf (p : OnePoint ℂ) (hp : p ∈ b4cov_chartInf.source) :
    p.elim 0 id = (b4cov_chartInf p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
    simp
  | coe z =>
    have hz : z ≠ 0 := b4cov_sphInv_ne_infty_iff z |>.mp (by
      simpa only [b4cov_chartInf_source, mem_ofPred_eq] using hp)
    rw [b4cov_chartInf_apply, b4cov_chart0_sphInv hz, inv_inv]
    rfl

/-- RiemannRochAna: the finite-value representative of an analytic sphere map is meromorphic in surface charts. -/
theorem RiemannRochAna_sphere_map_meromorphic
    (hE : Module.finrank ℂ E = 1) (F : C → OnePoint ℂ)
    (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (x : C) :
    MeromorphicAt (fun t : ℂ ↦ (F ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))).elim 0 id) 0 := by
  let φ := extChartAt 𝓘(ℂ, E) x
  let ψ := extChartAt 𝓘(ℂ, ℂ) (F x)
  let L := b4cov_lineEquiv hE
  let A := fun t : ℂ ↦ b4cov_expr E ℂ F x (F x) (φ x + L t)
  have hG := b4cov_analyticAt_chart F hF x (F x) (φ x) (mem_extChartAt_target x) (by
    rw [extChartAt_to_inv]; exact mem_extChartAt_source (F x))
  have hA : AnalyticAt ℂ A 0 := hG.comp_of_eq (analyticAt_const.add (L.analyticAt 0)) (by simp)
  have hs : ∀ᶠ y in 𝓝 x, F y ∈ ψ.source :=
    hF.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (F x)).mem_nhds (mem_extChartAt_source (F x)))
  have ht := RiemannRochAna_inverse_coordinate_punctured hE x
    (hs.filter_mono nhdsWithin_le_nhds)
  by_cases hx : F x = OnePoint.infty
  · apply hA.meromorphicAt.inv.congr
    filter_upwards [ht] with t htp
    change (A t)⁻¹ = _
    have hψ : ∀ p : OnePoint ℂ, ψ p = b4cov_chartInf p := by
      intro p
      simp only [ψ, hx, extChartAt_coe, b4cov_chartAt_infty,
        modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    have hp : F (φ.symm (φ x + L t)) ∈ b4cov_chartInf.source := by
      simpa only [mem_preimage, mem_ofPred_eq, φ, L, ψ, hx, extChartAt_source, b4cov_chartAt_infty] using htp
    change (ψ (F (φ.symm (φ x + L t))))⁻¹ = _
    rw [hψ]
    exact (RiemannRochAna_finiteValue_chartInf _ hp).symm
  · obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hx
    apply hA.meromorphicAt.congr
    filter_upwards [ht] with t htp
    have hψ : ∀ p : OnePoint ℂ, ψ p = b4cov_chart0 p := by
      intro p
      simp only [ψ, ← ha, extChartAt_coe, b4cov_chartAt_coe,
        modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    have hp : F (φ.symm (φ x + L t)) ∈ b4cov_chart0.source := by
      simpa only [mem_preimage, mem_ofPred_eq, φ, L, ψ, ← ha, extChartAt_source, b4cov_chartAt_coe] using htp
    change ψ (F (φ.symm (φ x + L t))) = _
    rw [hψ]
    exact (RiemannRochAna_finiteValue_chart0 _ hp).symm

#print axioms RiemannRochAna_finiteValue_chart0
#print axioms RiemannRochAna_finiteValue_chartInf
#print axioms RiemannRochAna_sphere_map_meromorphic
/-- RiemannRochAna: the finite-value representative of a sphere map is analytic at finite values. -/
theorem RiemannRochAna_finiteValue_analytic (F : C → OnePoint ℂ)
    (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (x : C) (hx : F x ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y ↦ (F y).elim 0 id) x := by
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hx
  apply ((contMDiffAt_iff_target.mp (hF x)).2).congr_of_eventuallyEq
  filter_upwards [(hF x).continuousAt.eventually_ne hx] with y hy
  have hs : F y ∈ b4cov_chart0.source := by
    rw [b4cov_chart0_source]
    exact OnePoint.ne_infty_iff_exists.mp hy
  change (F y).elim 0 id = (extChartAt 𝓘(ℂ, ℂ) (F x)) (F y)
  simpa only [← ha, extChartAt_coe, b4cov_chartAt_coe,
    modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    using RiemannRochAna_finiteValue_chart0 (F y) hs

/-- RiemannRochAna: sums of meromorphic functions extend across their poles and agree with the scalar sum wherever both values are finite. -/
theorem RiemannRochAna_meroFun_add [T1Space C]
    (hE : Module.finrank ℂ E = 1) (F G : b4c_MeroFun E C)
    (x₀ : C) (hF₀ : F x₀ ≠ OnePoint.infty) (hG₀ : G x₀ ≠ OnePoint.infty) :
    ∃ H : b4c_MeroFun E C,
      (∀ x, ∀ᶠ y in 𝓝[≠] x,
        H y = (((F y).elim 0 id + (G y).elim 0 id : ℂ) : OnePoint ℂ)) ∧
      ∀ x, F x ≠ OnePoint.infty → G x ≠ OnePoint.infty →
        H x = (((F x).elim 0 id + (G x).elim 0 id : ℂ) : OnePoint ℂ) := by
  let f : C → ℂ := fun y ↦ (F y).elim 0 id + (G y).elim 0 id
  have hmer (x : C) : MeromorphicAt (fun t : ℂ ↦ f ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0 :=
    (RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x).add
      (RiemannRochAna_sphere_map_meromorphic hE G G.property.1 x)
  have hc (x : C) (hFx : F x ≠ OnePoint.infty) (hGx : G x ≠ OnePoint.infty) :
      ContinuousAt f x :=
    (RiemannRochAna_finiteValue_analytic F F.property.1 x hFx).continuousAt.add
      (RiemannRochAna_finiteValue_analytic G G.property.1 x hGx).continuousAt
  obtain ⟨H, he, hv⟩ := RiemannRochAna_normalize_to_meroFun hE f hmer x₀ (hc x₀ hF₀ hG₀)
  exact ⟨H, he, fun x hFx hGx ↦ hv x (hc x hFx hGx)⟩

#print axioms RiemannRochAna_finiteValue_analytic
#print axioms RiemannRochAna_meroFun_add

/-- RiemannRochAna: scalar multiples of meromorphic functions extend across their poles. -/
theorem RiemannRochAna_meroFun_smul [T1Space C]
    (hE : Module.finrank ℂ E = 1) (a : ℂ) (F : b4c_MeroFun E C) :
    ∃ H : b4c_MeroFun E C,
      (∀ x, ∀ᶠ y in 𝓝[≠] x,
        H y = ((a * (F y).elim 0 id : ℂ) : OnePoint ℂ)) ∧
      ∀ x, F x ≠ OnePoint.infty → H x = ((a * (F x).elim 0 id : ℂ) : OnePoint ℂ) := by
  let f : C → ℂ := fun y ↦ a * (F y).elim 0 id
  have hmer (x : C) : MeromorphicAt (fun t : ℂ ↦ f ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0 :=
    (MeromorphicAt.const a (0 : ℂ)).mul
      (RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x)
  have hc (x : C) (hFx : F x ≠ OnePoint.infty) : ContinuousAt f x :=
    continuousAt_const.mul
      (RiemannRochAna_finiteValue_analytic F F.property.1 x hFx).continuousAt
  obtain ⟨x₀, hF₀⟩ := F.property.2
  obtain ⟨H, he, hv⟩ := RiemannRochAna_normalize_to_meroFun hE f hmer x₀ (hc x₀ hF₀)
  exact ⟨H, he, fun x hFx ↦ hv x (hc x hFx)⟩

/-- RiemannRochAna: the scalar coefficient of a sphere map in a centred surface chart. -/
def RiemannRochAna_functionLocal (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) : ℂ → ℂ :=
  fun t ↦ (F ((extChartAt 𝓘(ℂ, E) x).symm
    (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))).elim 0 id

/-- RiemannRochAna: the normalized sum satisfies the local valuation inequality. -/
theorem RiemannRochAna_meroFun_add_order
    (hE : Module.finrank ℂ E = 1) (F G H : b4c_MeroFun E C) (x : C)
    (hH : ∀ᶠ y in 𝓝[≠] x,
      H y = (((F y).elim 0 id + (G y).elim 0 id : ℂ) : OnePoint ℂ)) :
    min (meromorphicOrderAt (RiemannRochAna_functionLocal hE F x) 0)
        (meromorphicOrderAt (RiemannRochAna_functionLocal hE G x) 0) ≤
      meromorphicOrderAt (RiemannRochAna_functionLocal hE H x) 0 := by
  have he := RiemannRochAna_normalization_local_germ hE
    (fun y ↦ (F y).elim 0 id + (G y).elim 0 id) H x hH
  change RiemannRochAna_functionLocal hE H x =ᶠ[𝓝[≠] 0]
    RiemannRochAna_functionLocal hE F x + RiemannRochAna_functionLocal hE G x at he
  rw [meromorphicOrderAt_congr he]
  exact meromorphicOrderAt_add
    (RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x)
    (RiemannRochAna_sphere_map_meromorphic hE G G.property.1 x)

#print axioms RiemannRochAna_meroFun_smul
#print axioms RiemannRochAna_meroFun_add_order
/-- RiemannRochAna: multiplication by a nonzero scalar preserves local meromorphic orders. -/
theorem RiemannRochAna_meroFun_smul_order
    (hE : Module.finrank ℂ E = 1) (a : ℂ) (ha : a ≠ 0) (F H : b4c_MeroFun E C) (x : C)
    (hH : ∀ᶠ y in 𝓝[≠] x,
      H y = ((a * (F y).elim 0 id : ℂ) : OnePoint ℂ)) :
    meromorphicOrderAt (RiemannRochAna_functionLocal hE H x) 0 =
      meromorphicOrderAt (RiemannRochAna_functionLocal hE F x) 0 := by
  have he := RiemannRochAna_normalization_local_germ hE
    (fun y ↦ a * (F y).elim 0 id) H x hH
  change RiemannRochAna_functionLocal hE H x =ᶠ[𝓝[≠] 0]
    (fun _ : ℂ ↦ a) * RiemannRochAna_functionLocal hE F x at he
  rw [meromorphicOrderAt_congr he]
  have hf : MeromorphicAt (RiemannRochAna_functionLocal hE F x) 0 :=
    RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x
  rw [meromorphicOrderAt_mul (MeromorphicAt.const a 0) hf,
    meromorphicOrderAt_const, if_neg ha, zero_add]

#print axioms RiemannRochAna_meroFun_smul_order

#print axioms b4c_dbar_mem_aux
#print axioms b4c_dbar_holomorphic_aux
#print axioms b4c_dbar_image_eq_aux

/-- RiemannRochAna: the target chart expression in a centred source coordinate. -/
def RiemannRochAna_targetLocal (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) : ℂ → ℂ :=
  fun t ↦ b4cov_expr E ℂ F x (F x)
    (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)

/-- RiemannRochAna: the centred target chart expression is analytic. -/
theorem RiemannRochAna_targetLocal_analytic (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (x : C) :
    AnalyticAt ℂ (RiemannRochAna_targetLocal hE F x) 0 := by
  have hG := b4cov_analyticAt_chart F hF x (F x)
    (extChartAt 𝓘(ℂ, E) x x) (mem_extChartAt_target x) (by
      rw [extChartAt_to_inv]; exact mem_extChartAt_source (F x))
  exact hG.comp_of_eq (analyticAt_const.add ((b4cov_lineEquiv hE).analyticAt 0)) (by simp)

#print axioms RiemannRochAna_targetLocal_analytic

/-- RiemannRochAna: scalar representatives agree with the target coordinate, inverted at a pole. -/
theorem RiemannRochAna_functionLocal_target_germ (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (x : C) :
    RiemannRochAna_functionLocal hE F x =ᶠ[𝓝[≠] 0]
      if F x = OnePoint.infty then (RiemannRochAna_targetLocal hE F x)⁻¹
      else RiemannRochAna_targetLocal hE F x := by
  classical
  let φ := extChartAt 𝓘(ℂ, E) x
  let ψ := extChartAt 𝓘(ℂ, ℂ) (F x)
  let L := b4cov_lineEquiv hE
  have hs : ∀ᶠ y in 𝓝 x, F y ∈ ψ.source :=
    hF.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (F x)).mem_nhds (mem_extChartAt_source (F x)))
  have ht := RiemannRochAna_inverse_coordinate_punctured hE x
    (hs.filter_mono nhdsWithin_le_nhds)
  by_cases hx : F x = OnePoint.infty
  · rw [if_pos hx]
    filter_upwards [ht] with t htp
    have hp : F (φ.symm (φ x + L t)) ∈ b4cov_chartInf.source := by
      simpa only [mem_preimage, mem_ofPred_eq, φ, L, ψ, hx, extChartAt_source,
        b4cov_chartAt_infty] using htp
    change (F (φ.symm (φ x + L t))).elim 0 id =
      (ψ (F (φ.symm (φ x + L t))))⁻¹
    simpa only [ψ, hx, extChartAt_coe, b4cov_chartAt_infty,
      modelWithCornersSelf_coe, Function.comp_apply, id_eq]
      using RiemannRochAna_finiteValue_chartInf _ hp
  · rw [if_neg hx]
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hx
    filter_upwards [ht] with t htp
    have hp : F (φ.symm (φ x + L t)) ∈ b4cov_chart0.source := by
      simpa only [mem_preimage, mem_ofPred_eq, φ, L, ψ, ← ha, extChartAt_source,
        b4cov_chartAt_coe] using htp
    change (F (φ.symm (φ x + L t))).elim 0 id =
      ψ (F (φ.symm (φ x + L t)))
    simpa only [ψ, ← ha, extChartAt_coe, b4cov_chartAt_coe,
      modelWithCornersSelf_coe, Function.comp_apply, id_eq]
      using RiemannRochAna_finiteValue_chart0 _ hp

#print axioms RiemannRochAna_functionLocal_target_germ

/-- RiemannRochAna: a target coordinate vanishing at the centre has order equal to the ramification index. -/
theorem RiemannRochAna_targetLocal_order [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : C → OnePoint ℂ)
    (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (hnc : ∃ x y, F x ≠ F y) (x : C)
    (hzero : RiemannRochAna_targetLocal hE F x 0 = 0) :
    meromorphicOrderAt (RiemannRochAna_targetLocal hE F x) 0 =
      ((b4_ramIndex E ℂ F x : ℤ) : WithTop ℤ) := by
  classical
  let G := b4cov_expr E ℂ F x (F x)
  let z := extChartAt 𝓘(ℂ, E) x x
  let L := b4cov_lineEquiv (show Module.finrank ℂ ℂ = 1 by simp)
  let T := b4cov_transport hE (show Module.finrank ℂ ℂ = 1 by simp) G z
  have hG := b4cov_analyticAt_chart F hF x (F x) z (mem_extChartAt_target x) (by
    rw [extChartAt_to_inv]; exact mem_extChartAt_source (F x))
  have hT : AnalyticAt ℂ T 0 := b4cov_transport_analyticAt hE (by simp) hG
  obtain ⟨he, hne, hlow⟩ := b4cov_ramIndex_spec F hF hnc x
  have hTo : analyticOrderAt T 0 = b4_ramIndex E ℂ F x :=
    b4cov_analyticOrderAt_transport hE (by simp) hG he hlow hne
  have hG0 : G z = 0 := by
    simpa only [RiemannRochAna_targetLocal, map_zero, add_zero] using hzero
  have hL (t : ℂ) : L t = L 1 * t := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul t 1
  have hA : RiemannRochAna_targetLocal hE F x = (fun _ : ℂ ↦ L 1) * T := by
    funext t
    change G (z + b4cov_lineEquiv hE t) = L 1 * T t
    rw [← hL]
    simp only [T, b4cov_transport, hG0, map_zero, sub_zero]
    exact (L.apply_symm_apply _).symm
  have hc : L 1 ≠ 0 := L.map_ne_zero_iff.mpr one_ne_zero
  rw [hA, meromorphicOrderAt_mul (MeromorphicAt.const (L 1) 0) hT.meromorphicAt,
    meromorphicOrderAt_const, if_neg hc, zero_add, hT.meromorphicOrderAt_eq, hTo]
  simp only [ENat.map_natCast]

#print axioms RiemannRochAna_targetLocal_order

/-- RiemannRochAna: the target coordinate at the centre equals the finite-value representative. -/
theorem RiemannRochAna_targetLocal_zero (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) :
    RiemannRochAna_targetLocal hE F x 0 = (F x).elim 0 id := by
  simp only [RiemannRochAna_targetLocal, b4cov_expr, Function.comp_apply,
    map_zero, add_zero, extChartAt_to_inv]
  generalize F x = p
  induction p using OnePoint.rec with
  | infty =>
    change b4cov_chartInf OnePoint.infty = 0
    rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
  | coe a => exact b4cov_chart0_coe a

#print axioms RiemannRochAna_targetLocal_zero

/-- RiemannRochAna: the integer order of a nonzero meromorphic function is its
local scalar meromorphic order. -/
theorem RiemannRochAna_ord_eq_local [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : b4c_MeroFun E C)
    (hF : ∃ y, F y ≠ (0 : ℂ)) (x : C) :
    ((b4c_ord E F x : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (RiemannRochAna_functionLocal hE F x) 0 := by
  classical
  by_cases hnc : ∃ y z, F y ≠ F z
  · have hg := RiemannRochAna_functionLocal_target_germ hE F F.property.1 x
    by_cases hzero : F x = (0 : ℂ)
    · have ht := RiemannRochAna_targetLocal_order hE F F.property.1 hnc x (by
        rw [RiemannRochAna_targetLocal_zero, hzero]
        rfl)
      rw [b4c_ord, if_pos hzero, meromorphicOrderAt_congr hg]
      simp only [hzero, OnePoint.coe_ne_infty, if_false]
      exact ht.symm
    · by_cases hinf : F x = OnePoint.infty
      · have ht := RiemannRochAna_targetLocal_order hE F F.property.1 hnc x (by
          rw [RiemannRochAna_targetLocal_zero, hinf]
          rfl)
        rw [b4c_ord, if_neg hzero, if_pos hinf, meromorphicOrderAt_congr hg,
          if_pos hinf, meromorphicOrderAt_inv, ht]
        simp
      · rw [b4c_ord, if_neg hzero, if_neg hinf, meromorphicOrderAt_congr hg,
          if_neg hinf]
        have ha := RiemannRochAna_targetLocal_analytic hE F F.property.1 x
        rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2]
        · simp
        · rw [RiemannRochAna_targetLocal_zero]
          obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hinf
          rw [← ha]
          change a ≠ 0
          intro ha0
          apply hzero
          rw [← ha, ha0]
  · push_neg at hnc
    obtain ⟨y, hy⟩ := hF
    have hxy : F x = F y := hnc x y
    have hx0 : F x ≠ (0 : ℂ) := hxy ▸ hy
    have hxi : F x ≠ OnePoint.infty := by
      obtain ⟨z, hz⟩ := F.property.2
      exact hnc x z ▸ hz
    have heq : RiemannRochAna_functionLocal hE F x =
        fun _ : ℂ ↦ (F x).elim 0 id := by
      funext t
      simp only [RiemannRochAna_functionLocal, hnc _ x]
    rw [b4c_ord, if_neg hx0, if_neg hxi, heq, meromorphicOrderAt_const]
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hxi
    have ha0 : a ≠ 0 := by
      intro ha0
      apply hx0
      rw [← ha, ha0]
    rw [← ha]
    simp [ha0]

theorem b4c_L_eq_restrictions_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    (b4c_L (E := E) D : Set ({x : C // x ∉ D.support} → ℂ)) =
      {g | g = 0 ∨ ∃ f : b4c_MeroFun E C,
        (∃ x, f x ≠ (0 : ℂ)) ∧
        (∀ x, x ∉ D.support → f x ≠ OnePoint.infty) ∧
        (∀ x, 0 ≤ b4c_ord E f x + D x) ∧
        g = fun x ↦ (f x.1).elim 0 id} := by
  classical
  let S : Set ({x : C // x ∉ D.support} → ℂ) := {g | ∃ f : b4c_MeroFun E C,
    (∃ x, f x ≠ (0 : ℂ)) ∧ (∀ x, x ∉ D.support → f x ≠ OnePoint.infty) ∧
    (∀ x, 0 ≤ b4c_ord E f x + D x) ∧ g = fun x ↦ (f x.1).elim 0 id}
  change (Submodule.span ℂ S : Set _) = {g | g = 0 ∨ g ∈ S}
  apply Set.Subset.antisymm
  · intro g hg
    refine Submodule.span_induction (p := fun g _ ↦ g = 0 ∨ g ∈ S) ?_ ?_ ?_ ?_ hg
    · exact fun g hg ↦ Or.inr hg
    · exact Or.inl rfl
    · intro g h _ _ hg hh
      rcases hg with rfl | ⟨F, hFn, hFfin, hFord, rfl⟩
      · simpa using hh
      rcases hh with rfl | ⟨G, hGn, hGfin, hGord, rfl⟩
      · exact Or.inr ⟨F, hFn, hFfin, hFord, by simp⟩
      haveI : Infinite C := not_finite_iff_infinite.mp (by
        intro h
        letI := h
        obtain ⟨y, hy⟩ := RiemannRochAna_exists_unmarked hE (Classical.arbitrary C) (id : C → C)
        exact hy ⟨y, rfl⟩)
      obtain ⟨x₀, hx₀'⟩ := RiemannRochAna_exists_unmarked hE
        (Classical.arbitrary C) (fun i : D.support ↦ i.1)
      have hx₀ : x₀ ∉ D.support := by
        intro hx
        exact hx₀' ⟨⟨x₀, hx⟩, rfl⟩
      obtain ⟨H, hHgerm, hHval⟩ := RiemannRochAna_meroFun_add hE F G x₀
        (hFfin x₀ hx₀) (hGfin x₀ hx₀)
      by_cases hz : (fun x : {x : C // x ∉ D.support} ↦
          (F x.1).elim 0 id + (G x.1).elim 0 id) = 0
      · left
        ext x
        exact congrFun hz x
      · right
        have hHfin (x : C) (hx : x ∉ D.support) : H x ≠ OnePoint.infty := by
          rw [hHval x (hFfin x hx) (hGfin x hx)]
          exact OnePoint.coe_ne_infty _
        have hHn : ∃ x, H x ≠ (0 : ℂ) := by
          obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
          refine ⟨x.1, ?_⟩
          change (H : C → OnePoint ℂ) x.1 ≠ ((0 : ℂ) : OnePoint ℂ)
          rw [hHval x.1 (hFfin x.1 x.2) (hGfin x.1 x.2)]
          exact_mod_cast hx
        refine ⟨H, hHn, hHfin, ?_, ?_⟩
        · intro x
          have ho := RiemannRochAna_meroFun_add_order hE F G H x (hHgerm x)
          rw [← RiemannRochAna_ord_eq_local hE F hFn x,
            ← RiemannRochAna_ord_eq_local hE G hGn x,
            ← RiemannRochAna_ord_eq_local hE H hHn x] at ho
          have hoZ : min (b4c_ord E F x) (b4c_ord E G x) ≤ b4c_ord E H x := by
            exact_mod_cast ho
          have hm : 0 ≤ min (b4c_ord E F x) (b4c_ord E G x) + D x := by
            simpa using min_le_min (hFord x) (hGord x)
          omega
        · funext x
          rw [hHval x.1 (hFfin x.1 x.2) (hGfin x.1 x.2)]
          rfl
    · intro a g _ hg
      rcases hg with rfl | ⟨F, hFn, hFfin, hFord, heqF⟩
      · exact Or.inl (smul_zero a)
      by_cases ha : a = 0
      · exact Or.inl (by simp [ha])
      · obtain ⟨H, hHgerm, hHval⟩ := RiemannRochAna_meroFun_smul hE a F
        right
        have hHn : ∃ x, H x ≠ (0 : ℂ) := by
          by_contra hn
          push_neg at hn
          have hFn' := hFn
          obtain ⟨x, _⟩ := hFn
          have ho := RiemannRochAna_meroFun_smul_order hE a ha F H x (hHgerm x)
          have hz : RiemannRochAna_functionLocal hE H x = fun _ : ℂ ↦ 0 := by
            funext t
            simp only [RiemannRochAna_functionLocal, hn]
            rfl
          rw [hz, meromorphicOrderAt_const, if_pos rfl,
            ← RiemannRochAna_ord_eq_local hE F hFn' x] at ho
          exact WithTop.coe_ne_top ho.symm
        refine ⟨H, hHn, ?_, ?_, ?_⟩
        · intro x hx
          rw [hHval x (hFfin x hx)]
          exact OnePoint.coe_ne_infty _
        · intro x
          have ho := RiemannRochAna_meroFun_smul_order hE a ha F H x (hHgerm x)
          rw [← RiemannRochAna_ord_eq_local hE H hHn x,
            ← RiemannRochAna_ord_eq_local hE F hFn x] at ho
          have hoZ : b4c_ord E H x = b4c_ord E F x := by exact_mod_cast ho
          rw [hoZ]
          exact hFord x
        · funext x
          rw [heqF]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hHval x.1 (hFfin x.1 x.2)]
          rfl
  · rintro g (rfl | hg)
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span hg

/-- RiemannRochAna: coefficients of polar parts allowed by the positive part of a divisor. -/
abbrev RiemannRochAna_PrincipalData (D : C →₀ ℤ) :=
  (x : D.support) → Fin (Int.toNat (D x.1)) → ℂ

/-- RiemannRochAna: the principal-data space has one dimension for every allowed polar coefficient. -/
theorem RiemannRochAna_principalData_finrank (D : C →₀ ℤ) :
    Module.finrank ℂ (RiemannRochAna_PrincipalData D) =
      D.sum fun _ n ↦ Int.toNat n := by
  classical
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finsupp.sum]
  exact Finset.sum_attach D.support (fun x ↦ Int.toNat (D x))

/-- RiemannRochAna: for an effective divisor, principal-data dimension is its degree. -/
theorem RiemannRochAna_principalData_finrank_effective (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) :
    (Module.finrank ℂ (RiemannRochAna_PrincipalData D) : ℤ) = b4c_deg D := by
  rw [RiemannRochAna_principalData_finrank]
  simp only [b4c_deg, Finsupp.sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact Int.toNat_of_nonneg (hD x)

attribute [local instance] b3Forms_isManifold_real

/-- RiemannRochAna: the smooth obstruction associated with a cutoff polar monomial. -/
def RiemannRochAna_principalObstructionPow (hE : Module.finrank ℂ E = 1)
    (x : C) (χ : C → ℝ) (n : ℕ) : TangentBundle 𝓘(ℂ, E) C → ℂ :=
  fun p ↦ b4c_dbar E C (fun y ↦ (χ y : ℂ)) p /
    RiemannRochAna_coordinate hE x p.1 ^ (n + 1)

/-- RiemannRochAna: cutoff polar monomials define smooth antiholomorphic obstruction forms. -/
theorem RiemannRochAna_principalObstructionPow_mem [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (χ : C → ℝ) (n : ℕ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hχx : χ =ᶠ[𝓝 x] 1)
    (hs : tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) x).source) :
    RiemannRochAna_principalObstructionPow hE x χ n ∈ b4c_Smooth01 E C := by
  let u : b4c_SmoothFun E C := ⟨fun y ↦ (χ y : ℂ), Complex.ofRealCLM.contMDiff.comp hχ⟩
  have hd := b4c_dbar_mem_aux u
  refine ⟨?_, ?_⟩
  · intro p
    have hzero (a : ℝ) (hc : χ =ᶠ[𝓝 p.1] fun _ ↦ a) :
        ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℂ) ∞
          (RiemannRochAna_principalObstructionPow hE x χ n) p := by
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hh := RiemannRochAna_dbar_eventually_zero (E := E)
        (hc.mono fun z hz ↦ congrArg Complex.ofReal hz)
      have hp := (FiberBundle.continuous_proj E
        (TangentSpace 𝓘(ℂ, E) : C → Type)).continuousAt (x := p)
      filter_upwards [hp.preimage_mem_nhds hh] with q hq
      simp only [RiemannRochAna_principalObstructionPow, hq q.2, zero_div]
    by_cases hpx : p.1 = x
    · apply hzero 1
      rw [hpx]
      exact hχx
    by_cases hps : p.1 ∈ tsupport χ
    · have hc := RiemannRochAna_coordinate_analytic hE x p.1 (hs hps)
      have hcr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
          (RiemannRochAna_coordinate hE x) p.1 :=
        (b3A_contMDiffWithinAt_real hc).of_le (by simp)
      have hi := ((contDiffAt_inv (𝕜 := ℝ)
        (RiemannRochAna_coordinate_ne hE x p.1 (hs hps) hpx)).pow (n + 1)).contMDiffAt.comp p.1 hcr
      convert hd.1.contMDiffAt.mul
        (hi.comp p RiemannRochAna_projection_smooth.contMDiffAt) using 1
      funext q
      simp only [u, RiemannRochAna_principalObstructionPow, Function.comp_apply,
        Pi.mul_apply, div_eq_mul_inv, inv_pow]
    · exact hzero 0 (notMem_tsupport_iff_eventuallyEq.mp hps)
  · intro y a v z
    simp only [RiemannRochAna_principalObstructionPow]
    have hh := hd.2 y a v z
    change b4c_dbar E C (fun y ↦ (χ y : ℂ)) ⟨y, a • v + z⟩ = _ at hh
    rw [hh]
    ring

/-- RiemannRochAna: separated cutoff functions attached to the support of a divisor. -/
noncomputable def RiemannRochAna_divisorCutoff [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) : D.support → C → ℝ :=
  Classical.choose (RiemannRochAna_separated_cutoffs hE
    (fun x : D.support ↦ x.1) Subtype.val_injective)

/-- RiemannRochAna: divisor cutoffs are smooth, equal one at their centre, and separated. -/
theorem RiemannRochAna_divisorCutoff_spec [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (i : D.support) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (RiemannRochAna_divisorCutoff hE D i) ∧
      RiemannRochAna_divisorCutoff hE D i =ᶠ[𝓝 i.1] 1 ∧
      tsupport (RiemannRochAna_divisorCutoff hE D i) ⊆
        (extChartAt 𝓘(ℂ, E) i.1).source ∧
      ∀ j, j ≠ i → j.1 ∉ tsupport (RiemannRochAna_divisorCutoff hE D i) :=
  Classical.choose_spec (RiemannRochAna_separated_cutoffs hE
    (fun x : D.support ↦ x.1) Subtype.val_injective) i

/-- RiemannRochAna: a collection of polar coefficients determines its smooth obstruction form. -/
noncomputable def RiemannRochAna_principalObstructionLinear [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    RiemannRochAna_PrincipalData D →ₗ[ℂ] b4c_Smooth01 E C where
  toFun c := ∑ i, ∑ n, c i n •
    (⟨RiemannRochAna_principalObstructionPow hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n,
      RiemannRochAna_principalObstructionPow_mem hE i.1
        (RiemannRochAna_divisorCutoff hE D i) n
        (RiemannRochAna_divisorCutoff_spec hE D i).1
        (RiemannRochAna_divisorCutoff_spec hE D i).2.1
        (RiemannRochAna_divisorCutoff_spec hE D i).2.2.1⟩ : b4c_Smooth01 E C)
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- RiemannRochAna: the Dolbeault class obstructing a collection of principal parts. -/
noncomputable def RiemannRochAna_principalClassLinear [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    RiemannRochAna_PrincipalData D →ₗ[ℂ] b4c_Dolbeault01 E C :=
  (((Submodule.span ℂ
      (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)))).comap
        (b4c_Smooth01 E C).subtype).mkQ).comp
    (RiemannRochAna_principalObstructionLinear hE D)

/-- RiemannRochAna: away from its pole, a higher cutoff obstruction is the
conjugate differential of the corresponding polar monomial. -/
theorem RiemannRochAna_principalObstructionPow_eq_dbar [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (χ : C → ℝ) (n : ℕ)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt 𝓘(ℂ, E) x).source)
    (y : C) (hy : y ≠ x) (v : E) :
    b4c_dbar E C (fun z ↦ (χ z : ℂ) /
      RiemannRochAna_coordinate hE x z ^ (n + 1)) ⟨y, v⟩ =
      RiemannRochAna_principalObstructionPow hE x χ n ⟨y, v⟩ := by
  by_cases hys : y ∈ tsupport χ
  · have hc := RiemannRochAna_coordinate_analytic hE x y (hs hys)
    have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
        (fun z ↦ (RiemannRochAna_coordinate hE x z)⁻¹ ^ (n + 1)) y :=
      ((contDiffAt_inv (𝕜 := ℂ)
        (RiemannRochAna_coordinate_ne hE x y (hs hys) hy)).pow (n + 1)).contMDiffAt.comp y hc
    have hh := hi.mdifferentiableAt (by simp)
    have hr := (b3A_mdifferentiableAt_real hh).1
    have hχr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun z ↦ (χ z : ℂ)) y :=
      (Complex.ofRealCLM.contMDiff.comp hχ).mdifferentiable (by simp) y
    rw [show (fun z ↦ (χ z : ℂ) /
        RiemannRochAna_coordinate hE x z ^ (n + 1)) =
      fun z ↦ (χ z : ℂ) * (RiemannRochAna_coordinate hE x z)⁻¹ ^ (n + 1) by
        funext z
        rw [div_eq_mul_inv, inv_pow]]
    rw [RiemannRochAna_dbar_mul_at (fun z ↦ (χ z : ℂ)) _ y hχr hr v,
      RiemannRochAna_dbar_holomorphic_at _ y hh v]
    simp only [mul_zero, zero_add, RiemannRochAna_principalObstructionPow,
      div_eq_mul_inv, inv_pow]
    exact mul_comm _ _
  · have hz : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hys
    have hquot : (fun z ↦ (χ z : ℂ) /
        RiemannRochAna_coordinate hE x z ^ (n + 1)) =ᶠ[𝓝 y]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hz] with z hz
      simp only [show χ z = 0 from hz, Complex.ofReal_zero, zero_div]
    rw [RiemannRochAna_dbar_const_germ hquot v]
    have hc : χ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hz
    have hh := RiemannRochAna_dbar_eventually_zero (E := E)
      (hc.mono fun z hz ↦ congrArg Complex.ofReal hz)
    have := (hh.self_of_nhds v)
    simp only [RiemannRochAna_principalObstructionPow, this, zero_div]

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
