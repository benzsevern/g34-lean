module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part09Part1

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

/-- Changes on finitely many fibres preserve every punctured differential coefficient germ. -/
lemma RiemannRochEichler_loc_congr_off_finite [T1Space C]
    (hE : Module.finrank ℂ E = 1) (S : Set C) (hS : S.Finite)
    (v w : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (he : ∀ p ∉ S, ∀ u : TangentSpace 𝓘(ℂ, E) p, v ⟨p, u⟩ = w ⟨p, u⟩) :
    ∀ p, HurwitzPrymRR_loc hE v p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p := by
  intro p
  let L := b4cov_lineEquiv hE
  let e := extChartAt 𝓘(ℂ, E) p
  let A : ℂ → E := fun z ↦ e p + L z
  let k : ℂ → C := fun z ↦ e.symm (A z)
  have hA : ContinuousAt A 0 := continuous_const.continuousAt.add L.continuous.continuousAt
  have hA0 : A 0 = e p := by simp [A]
  have hk0 : k 0 = p := by simp [k, hA0, e]
  have hAt : A 0 ∈ e.target := by rw [hA0]; exact mem_extChartAt_target p
  have hk : ContinuousAt k 0 :=
    ((continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hAt)).comp hA
  have hav : ∀ᶠ z in 𝓝 (0 : ℂ), A z ∈ e.target :=
    hA.preimage_mem_nhds ((isOpen_extChartAt_target p).mem_nhds hAt)
  have havoid : ∀ᶠ z in 𝓝 (0 : ℂ), k z ∉ S \ {p} := by
    change k ⁻¹' (S \ {p})ᶜ ∈ 𝓝 (0 : ℂ)
    apply hk.preimage_mem_nhds
    apply hS.sdiff.isClosed.isOpen_compl.mem_nhds
    rw [hk0]
    exact fun h ↦ h.2 rfl
  filter_upwards [hav.filter_mono nhdsWithin_le_nhds,
    havoid.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hzt hzs hz0
  have hkp : k z ≠ p := by
    intro hkp
    have hAz : A z = e p := (e.right_inv hzt).symm.trans (congrArg e hkp)
    have hL : L z = 0 := by
      have h : e p + L z = e p + 0 := by simpa only [add_zero] using hAz
      exact add_left_cancel h
    exact hz0 (L.injective (hL.trans (map_zero L).symm))
  exact he (k z) (fun h ↦ hzs ⟨h, hkp⟩) (b4cov_vec p (k z) (L 1))


/-- Multiplication realizes the span defining a Riemann--Roch space as meromorphic differentials. -/
lemma RiemannRochEichler_L_mul_linear [T1Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (w : b4c_MeroForm E C hE) :
    ∃ M : b4c_L (E := E) D →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ),
      (∀ g t, M g t = if ht : t.1 ∉ D.support then g.1 ⟨t.1, ht⟩ * w t else 0) ∧
      ∀ g, b4c_IsMeroForm hE (M g) := by
  classical
  let M : ({x : C // x ∉ D.support} → ℂ) →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ) :=
    { toFun := fun g t ↦ if ht : t.1 ∉ D.support then g ⟨t.1, ht⟩ * w t else 0
      map_add' := by
        intro f g
        funext t
        by_cases ht : t.1 ∉ D.support
        · simp only [dite_eq_left ht, Pi.add_apply, add_mul]
        · simp only [dite_eq_right ht, Pi.add_apply, add_zero]
      map_smul' := by
        intro a g
        funext t
        by_cases ht : t.1 ∉ D.support
        · simp only [dite_eq_left ht, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        · simp only [dite_eq_right ht, Pi.smul_apply, smul_zero] }
  refine ⟨M.comp (b4c_L (E := E) D).subtype, fun _ _ ↦ rfl, ?_⟩
  intro g
  refine ⟨?_, ?_⟩
  · intro x a u v
    change (if hx : x ∉ D.support then g.1 ⟨x, hx⟩ * w ⟨x, a • u + v⟩ else 0) =
      a * (if hx : x ∉ D.support then g.1 ⟨x, hx⟩ * w ⟨x, u⟩ else 0) +
      (if hx : x ∉ D.support then g.1 ⟨x, hx⟩ * w ⟨x, v⟩ else 0)
    by_cases hx : x ∉ D.support
    · simp only [dite_eq_left hx]
      rw [w.property.1 x a u v]
      ring
    · simp only [dite_eq_right hx, mul_zero, add_zero]
  · intro p
    change MeromorphicAt (HurwitzPrymRR_loc hE (M g.1) p) 0
    generalize heq : g.1 = f
    have hg : f ∈ b4c_L (E := E) D := heq ▸ g.property
    clear heq
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨f, _, _, _, rfl⟩ := hf
      have hm := RiemannRochEichler_mul_meroForm hE f w
      have he := RiemannRochEichler_loc_congr_off_finite hE (D.support : Set C)
        D.support.finite_toSet
        (M (fun x ↦ (f x.1).elim 0 id)) (fun t ↦ (f t.1).elim 0 id * w t)
        (by
          intro x hx u
          change x ∉ D.support at hx
          exact dite_eq_left hx) p
      exact (hm.2 p).congr he.symm
    | zero =>
      simp only [map_zero]
      exact analyticAt_const.meromorphicAt
    | add f g _ _ hf hg =>
      have he : HurwitzPrymRR_loc hE (M (f + g)) p =
          HurwitzPrymRR_loc hE (M f) p + HurwitzPrymRR_loc hE (M g) p := by
        funext z
        exact congrFun (M.map_add f g) _
      rw [he]
      exact hf.add hg
    | smul a f _ hf =>
      have he : HurwitzPrymRR_loc hE (M (a • f)) p =
          a • HurwitzPrymRR_loc hE (M f) p := by
        funext z
        exact congrFun (M.map_smul a f) _
      rw [he]
      exact hf.const_smul a


def RiemannRochEichler_functionLocal (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) : ℂ → ℂ :=
  fun t ↦ (F ((extChartAt 𝓘(ℂ, E) x).symm
    (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))).elim 0 id


def RiemannRochEichler_targetLocal (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) : ℂ → ℂ :=
  fun t ↦ b4cov_expr E ℂ F x (F x)
    (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)


theorem RiemannRochEichler_finiteValue_chartInf (p : OnePoint ℂ) (hp : p ∈ b4cov_chartInf.source) :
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


theorem RiemannRochEichler_finiteValue_chart0 (p : OnePoint ℂ) (hp : p ∈ b4cov_chart0.source) :
    p.elim 0 id = b4cov_chart0 p := by
  rw [b4cov_chart0_source] at hp
  obtain ⟨z, rfl⟩ := hp
  exact (b4cov_chart0_coe z).symm


theorem RiemannRochEichler_functionLocal_target_germ (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (x : C) :
    RiemannRochEichler_functionLocal hE F x =ᶠ[𝓝[≠] 0]
      if F x = OnePoint.infty then (RiemannRochEichler_targetLocal hE F x)⁻¹
      else RiemannRochEichler_targetLocal hE F x := by
  classical
  let φ := extChartAt 𝓘(ℂ, E) x
  let ψ := extChartAt 𝓘(ℂ, ℂ) (F x)
  let L := b4cov_lineEquiv hE
  have hs : ∀ᶠ y in 𝓝 x, F y ∈ ψ.source :=
    hF.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (F x)).mem_nhds (mem_extChartAt_source (F x)))
  have ht := RiemannRochEichler_inverse_coordinate_punctured hE x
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
      using RiemannRochEichler_finiteValue_chartInf _ hp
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
      using RiemannRochEichler_finiteValue_chart0 _ hp


theorem RiemannRochEichler_targetLocal_order [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : C → OnePoint ℂ)
    (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (hnc : ∃ x y, F x ≠ F y) (x : C)
    (hzero : RiemannRochEichler_targetLocal hE F x 0 = 0) :
    meromorphicOrderAt (RiemannRochEichler_targetLocal hE F x) 0 =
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
    simpa only [RiemannRochEichler_targetLocal, map_zero, add_zero] using hzero
  have hL (t : ℂ) : L t = L 1 * t := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul t 1
  have hA : RiemannRochEichler_targetLocal hE F x = (fun _ : ℂ ↦ L 1) * T := by
    funext t
    change G (z + b4cov_lineEquiv hE t) = L 1 * T t
    rw [← hL]
    simp only [T, b4cov_transport, hG0, map_zero, sub_zero]
    exact (L.apply_symm_apply _).symm
  have hc : L 1 ≠ 0 := L.map_ne_zero_iff.mpr one_ne_zero
  rw [hA, meromorphicOrderAt_mul (MeromorphicAt.const (L 1) 0) hT.meromorphicAt,
    meromorphicOrderAt_const, if_neg hc, zero_add, hT.meromorphicOrderAt_eq, hTo]
  simp only [ENat.map_natCast]


theorem RiemannRochEichler_targetLocal_zero (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) :
    RiemannRochEichler_targetLocal hE F x 0 = (F x).elim 0 id := by
  simp only [RiemannRochEichler_targetLocal, b4cov_expr, Function.comp_apply,
    map_zero, add_zero, extChartAt_to_inv]
  generalize F x = p
  induction p using OnePoint.rec with
  | infty =>
    change b4cov_chartInf OnePoint.infty = 0
    rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
  | coe a => exact b4cov_chart0_coe a


theorem RiemannRochEichler_targetLocal_analytic (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (x : C) :
    AnalyticAt ℂ (RiemannRochEichler_targetLocal hE F x) 0 := by
  have hG := b4cov_analyticAt_chart F hF x (F x)
    (extChartAt 𝓘(ℂ, E) x x) (mem_extChartAt_target x) (by
      rw [extChartAt_to_inv]; exact mem_extChartAt_source (F x))
  exact hG.comp_of_eq (analyticAt_const.add ((b4cov_lineEquiv hE).analyticAt 0)) (by simp)


theorem RiemannRochEichler_ord_eq_local [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : b4c_MeroFun E C)
    (hF : ∃ y, F y ≠ (0 : ℂ)) (x : C) :
    ((b4c_ord E F x : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (RiemannRochEichler_functionLocal hE F x) 0 := by
  classical
  by_cases hnc : ∃ y z, F y ≠ F z
  · have hg := RiemannRochEichler_functionLocal_target_germ hE F F.property.1 x
    by_cases hzero : F x = (0 : ℂ)
    · have ht := RiemannRochEichler_targetLocal_order hE F F.property.1 hnc x (by
        rw [RiemannRochEichler_targetLocal_zero, hzero]
        rfl)
      rw [b4c_ord, if_pos hzero, meromorphicOrderAt_congr hg]
      simp only [hzero, OnePoint.coe_ne_infty, if_false]
      exact ht.symm
    · by_cases hinf : F x = OnePoint.infty
      · have ht := RiemannRochEichler_targetLocal_order hE F F.property.1 hnc x (by
          rw [RiemannRochEichler_targetLocal_zero, hinf]
          rfl)
        rw [b4c_ord, if_neg hzero, if_pos hinf, meromorphicOrderAt_congr hg,
          if_pos hinf, meromorphicOrderAt_inv, ht]
        simp
      · rw [b4c_ord, if_neg hzero, if_neg hinf, meromorphicOrderAt_congr hg,
          if_neg hinf]
        have ha := RiemannRochEichler_targetLocal_analytic hE F F.property.1 x
        rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2]
        · simp
        · rw [RiemannRochEichler_targetLocal_zero]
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
    have heq : RiemannRochEichler_functionLocal hE F x =
        fun _ : ℂ ↦ (F x).elim 0 id := by
      funext t
      simp only [RiemannRochEichler_functionLocal, hnc _ x]
    rw [b4c_ord, if_neg hx0, if_neg hxi, heq, meromorphicOrderAt_const]
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hxi
    have ha0 : a ≠ 0 := by
      intro ha0
      apply hx0
      rw [← ha, ha0]
    rw [← ha]
    simp [ha0]


/-- One nonzero meromorphic germ forces finite orders everywhere on a connected curve. -/
lemma RiemannRochEichler_finite_orders [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : ∃ p, meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 ≠ ⊤) :
    ∀ p, meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 ≠ ⊤ := by
  have hstatus {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f x) :
      ∀ᶠ y in 𝓝 x, (meromorphicOrderAt f y = ⊤ ↔ meromorphicOrderAt f x = ⊤) := by
    by_cases hx : meromorphicOrderAt f x = ⊤
    · have hzero := meromorphicOrderAt_eq_top_iff.mp hx
      have hspread : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝[{x}ᶜ] y, f z = 0 :=
        eventually_nhds_nhdsWithin.mpr hzero
      filter_upwards [hspread] with y hy
      have hyTop : meromorphicOrderAt f y = ⊤ := by
        by_cases hyx : y = x
        · simpa only [hyx] using hx
        · rw [meromorphicOrderAt_eq_top_iff]
          have hy' := eventually_nhdsWithin_iff.mp hy
          have hz : ∀ᶠ z in 𝓝 y, f z = 0 := by
            filter_upwards [hy', eventually_ne_nhds hyx] with z hz hzx
            exact hz hzx
          exact hz.filter_mono nhdsWithin_le_nhds
      exact iff_of_true hyTop hx
    · have hn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp hx
      have hp : ∀ᶠ y in 𝓝[≠] x, meromorphicOrderAt f y ≠ ⊤ := by
        filter_upwards [hf.eventually_analyticAt, hn] with y hay hny
        rw [hay.meromorphicOrderAt_eq, hay.analyticOrderAt_eq_zero.mpr hny]
        simp
      filter_upwards [eventually_nhdsWithin_iff.mp hp] with y hy
      have hny : meromorphicOrderAt f y ≠ ⊤ := by
        by_cases hyx : y = x
        · simpa only [hyx] using hx
        · exact hy hyx
      exact iff_of_false hny hx
  have hlocal (p : C) : ∀ᶠ q in 𝓝 p,
      (meromorphicOrderAt (HurwitzPrymRR_loc hE w q) 0 = ⊤ ↔
        meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 = ⊤) := by
    let e := extChartAt 𝓘(ℂ, E) p
    let z : C → ℂ := fun q ↦ (b4cov_lineEquiv hE).symm (e q - e p)
    have hz0 : z p = 0 := by simp [z]
    have hz : ContinuousAt z p :=
      (b4cov_lineEquiv hE).symm.continuous.continuousAt.comp
        ((continuousAt_extChartAt p).sub continuousAt_const)
    have ht : Tendsto z (𝓝 p) (𝓝 0) := by simpa only [hz0] using hz.tendsto
    have hs : ∀ᶠ q in 𝓝 p, q ∈ e.source :=
      (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
    filter_upwards [hs, ht (hstatus (w.property.2 p))] with q hqs hq
    rw [HurwitzPrymRR_ord_chart hE w w.property.1 p q hqs]
    exact hq
  let S := {p : C | meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 ≠ ⊤}
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    filter_upwards [hlocal p] with q hq
    exact fun h ↦ hp (hq.mp h)
  have hSc : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hp' : meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 = ⊤ := not_not.mp hp
    filter_upwards [hlocal p] with q hq
    exact not_not.mpr (hq.mpr hp')
  rcases isClopen_iff.mp ⟨hSc, hSo⟩ with hs | hs
  · obtain ⟨p, hp⟩ := hw
    have hpS : p ∈ S := hp
    rw [hs] at hpS
    exact hpS.elim
  · intro p
    have hp : p ∈ S := by rw [hs]; trivial
    exact hp


/-- Canonical divisor coefficients recover the finite orders of differential germs. -/
lemma RiemannRochEichler_divForm_order [T1Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : ∃ p, meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 ≠ ⊤) (x : C) :
    ((b4c_divForm (hE := hE) w x : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 := by
  have hfinite := RiemannRochEichler_finite_orders hE w hw
  have hg : {p : C | b4c_ordForm (hE := hE) w p = 0} ∈ codiscrete C := by
    rw [mem_codiscrete_iff_forall_mem_nhdsNE]
    intro p
    let e := extChartAt 𝓘(ℂ, E) p
    let z : C → ℂ := fun q ↦ (b4cov_lineEquiv hE).symm (e q - e p)
    have hz0 : z p = 0 := by simp [z]
    have he : ContinuousAt e p := continuousAt_extChartAt p
    have hz : ContinuousAt z p :=
      (b4cov_lineEquiv hE).symm.continuous.continuousAt.comp (he.sub continuousAt_const)
    have hs : ∀ᶠ q in 𝓝 p, q ∈ e.source :=
      (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
    have ht : Tendsto z (𝓝[≠] p) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [hz0] using hz.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqp
        change z q ≠ 0
        intro hzero
        have heq : e q = e p := by
          apply sub_eq_zero.mp
          have h := congrArg (b4cov_lineEquiv hE) hzero
          simpa only [z, ContinuousLinearEquiv.apply_symm_apply, map_zero] using h
        exact hqp (e.injOn hq (mem_extChartAt_source p) heq)
    have ho : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        meromorphicOrderAt (HurwitzPrymRR_loc hE w p) z = 0 := by
      filter_upwards [(w.property.2 p).eventually_analyticAt,
        (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w.property.2 p)).mp
          (hfinite p)] with z ha hn
      rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
      rfl
    filter_upwards [ht ho, hs.filter_mono nhdsWithin_le_nhds] with q hqo hqs
    change (meromorphicOrderAt (HurwitzPrymRR_loc hE w q) 0).untop₀ = 0
    rw [HurwitzPrymRR_ord_chart hE w w.property.1 p q hqs, hqo]
    rfl
  have hs : (Function.support (b4c_ordForm (hE := hE) w)).Finite :=
    mem_cofinite.mp (cofinite_le_codiscrete hg)
  simp only [b4c_divForm, dite_eq_left hs, Finsupp.onFinset_apply, b4c_ordForm]
  exact WithTop.coe_untop₀_of_ne_top (hfinite x)


/-- Divisor inequalities bound the orders of every differential in the multiplication family. -/
lemma RiemannRochEichler_L_mul_order [T1Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (w : b4c_MeroForm E C hE)
    (hw : ∃ p, meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 ≠ ⊤)
    (g : b4c_L (E := E) D) (p : C) :
    (((b4c_divForm (hE := hE) w p - D p : ℤ)) : WithTop ℤ) ≤
      meromorphicOrderAt (HurwitzPrymRR_loc hE
        (fun t ↦ if ht : t.1 ∉ D.support then g.1 ⟨t.1, ht⟩ * w t else 0) p) 0 := by
  classical
  let M : ({x : C // x ∉ D.support} → ℂ) →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ) :=
    { toFun := fun g t ↦ if ht : t.1 ∉ D.support then g ⟨t.1, ht⟩ * w t else 0
      map_add' := by
        intro f g
        funext t
        by_cases ht : t.1 ∉ D.support
        · simp only [dite_eq_left ht, Pi.add_apply, add_mul]
        · simp only [dite_eq_right ht, Pi.add_apply, add_zero]
      map_smul' := by
        intro a g
        funext t
        by_cases ht : t.1 ∉ D.support
        · simp only [dite_eq_left ht, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        · simp only [dite_eq_right ht, Pi.smul_apply, smul_zero] }
  suffices hh : MeromorphicAt (HurwitzPrymRR_loc hE (M g.1) p) 0 ∧
      ((b4c_divForm (hE := hE) w p - D p : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (HurwitzPrymRR_loc hE (M g.1) p) 0 from hh.2
  generalize heq : g.1 = f
  have hg : f ∈ b4c_L (E := E) D := heq ▸ g.property
  clear heq
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨f, hf0, _, hfo, rfl⟩ := hf
    have hm := RiemannRochEichler_mul_meroForm hE f w
    have he := RiemannRochEichler_loc_congr_off_finite hE (D.support : Set C)
      D.support.finite_toSet
      (M (fun x ↦ (f x.1).elim 0 id)) (fun t ↦ (f t.1).elim 0 id * w t)
      (by
        intro x hx u
        change x ∉ D.support at hx
        exact dite_eq_left hx) p
    refine ⟨(hm.2 p).congr he.symm, ?_⟩
    rw [meromorphicOrderAt_congr he]
    change ((b4c_divForm (hE := hE) w p - D p : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (RiemannRochEichler_functionLocal hE f p *
        HurwitzPrymRR_loc hE w p) 0
    have hfm : MeromorphicAt (RiemannRochEichler_functionLocal hE f p) 0 :=
      RiemannRochEichler_fun_loc_meromorphic hE f p
    rw [meromorphicOrderAt_mul hfm (w.property.2 p), ← RiemannRochEichler_ord_eq_local hE f hf0 p,
      ← RiemannRochEichler_divForm_order hE w hw p, ← WithTop.coe_add]
    apply WithTop.coe_le_coe.mpr
    have := hfo p
    omega
  | zero =>
    simp only [map_zero]
    refine ⟨analyticAt_const.meromorphicAt, ?_⟩
    change _ ≤ meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0
    rw [meromorphicOrderAt_const, if_pos rfl]
    exact le_top
  | add f g _ _ hf hg =>
    have he : HurwitzPrymRR_loc hE (M (f + g)) p =
        HurwitzPrymRR_loc hE (M f) p + HurwitzPrymRR_loc hE (M g) p := by
      funext z
      exact congrFun (M.map_add f g) _
    rw [he]
    exact ⟨hf.1.add hg.1, (le_min hf.2 hg.2).trans (meromorphicOrderAt_add hf.1 hg.1)⟩
  | smul a f _ hf =>
    have he : HurwitzPrymRR_loc hE (M (a • f)) p =
        a • HurwitzPrymRR_loc hE (M f) p := by
      funext z
      exact congrFun (M.map_smul a f) _
    rw [he]
    refine ⟨hf.1.const_smul a, ?_⟩
    by_cases ha : a = 0
    · simp [ha]
    · rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt ha]
      exact hf.2


/-- A coefficient with at most a simple pole splits into its residue and an analytic remainder. -/
lemma RiemannRochEichler_simple_pole_split {f : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicAt f a) (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f a) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      f =ᶠ[𝓝[≠] a] fun z ↦ residue f a / (z - a) + g z := by
  obtain ⟨φ, hφ, heq⟩ := exists_analyticAt_eventuallyEq_zpow_smul hf ho
  have heq' : f =ᶠ[𝓝[≠] a] fun z ↦ φ z / (z - a) := by
    simpa only [zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_comm] using heq
  have hr : residue f a = φ a := by
    rw [residue_congr_nhdsNE heq']
    simpa using residue_div_sub_pow_of_analyticAt hφ 0
  obtain ⟨P, hP⟩ := hφ
  refine ⟨dslope φ a, ⟨P.fslope, hP.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [heq', self_mem_nhdsWithin] with z hz hza
  rw [hz, hr, dslope_of_ne φ hza]
  simp only [slope, smul_eq_mul, vsub_eq_sub, div_eq_mul_inv]
  ring


/-- Vanishing residue removes a pole of order at most one at the level of analytic germs. -/
lemma RiemannRochEichler_simple_pole_removable {f : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicAt f a) (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f a) :
    residue f a = 0 ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝[≠] a] g := by
  constructor
  · intro hr
    obtain ⟨g, hg, he⟩ := RiemannRochEichler_simple_pole_split hf ho
    exact ⟨g, hg, by simpa only [hr, zero_div, zero_add] using he⟩
  · rintro ⟨g, hg, he⟩
    rw [residue_congr_nhdsNE he]
    exact residue_eq_zero_of_analyticAt hg


/-- An analytic differential coefficient remains analytic when recentered in another chart. -/
lemma RiemannRochEichler_loc_analytic_of_chart (hE : Module.finrank ℂ E = 1)
    (w : TangentBundle 𝓘(ℂ, E) C → ℂ) (hw : HurwitzPrymRR_IsLinear w)
    (p q : C) (hq : q ∈ (extChartAt 𝓘(ℂ, E) p).source)
    (ha : AnalyticAt ℂ (HurwitzPrymRR_loc hE w p)
      ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) p q - extChartAt 𝓘(ℂ, E) p p))) :
    AnalyticAt ℂ (HurwitzPrymRR_loc hE w q) 0 := by
  have hid : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (id : C → C) := contMDiff_id
  have he := HurwitzPrymRR_loc_pullback hE hE id hid q p hq w hw
  rw [HurwitzPrymRR_pullback_id] at he
  let G := b4cov_expr E E (id : C → C) q p
  let T := b4cov_transport hE hE G (extChartAt 𝓘(ℂ, E) q q)
  let c := (b4cov_lineEquiv hE).symm
    (extChartAt 𝓘(ℂ, E) p q - extChartAt 𝓘(ℂ, E) p p)
  have hG : AnalyticAt ℂ G (extChartAt 𝓘(ℂ, E) q q) :=
    b4cov_analyticAt_chart id hid q p _ (mem_extChartAt_target q)
      (by simpa only [extChartAt_to_inv, id_eq] using hq)
  have hT : AnalyticAt ℂ T 0 := b4cov_transport_analyticAt hE hE hG
  have hA : AnalyticAt ℂ (fun z ↦ c + T z) 0 := analyticAt_const.add hT
  have hc : c + T 0 = c := by simp only [T, b4cov_transport_zero, add_zero]
  have ha' : AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) (c + T 0) := by
    rw [hc]
    exact ha
  have hcomp : AnalyticAt ℂ (fun z ↦ HurwitzPrymRR_loc hE w p (c + T z)) 0 :=
    AnalyticAt.comp (g := HurwitzPrymRR_loc hE w p) (f := fun z : ℂ ↦ c + T z) ha' hA
  exact (hcomp.mul hT.deriv).congr he.symm


/-- A meromorphic differential on a compact curve has only finitely many nonanalytic centres. -/
lemma RiemannRochEichler_nonanalytic_finite [T1Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) :
    {p : C | ¬ AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0}.Finite := by
  have hg : {p : C | AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0} ∈ codiscrete C := by
    rw [mem_codiscrete_iff_forall_mem_nhdsNE]
    intro p
    let e := extChartAt 𝓘(ℂ, E) p
    let z : C → ℂ := fun q ↦ (b4cov_lineEquiv hE).symm (e q - e p)
    have hz0 : z p = 0 := by simp [z]
    have he : ContinuousAt e p := continuousAt_extChartAt p
    have hz : ContinuousAt z p :=
      (b4cov_lineEquiv hE).symm.continuous.continuousAt.comp (he.sub continuousAt_const)
    have hs : ∀ᶠ q in 𝓝 p, q ∈ e.source :=
      (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
    have ht : Tendsto z (𝓝[≠] p) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [hz0] using hz.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqp
        change z q ≠ 0
        intro hzero
        have heq : e q = e p := by
          apply sub_eq_zero.mp
          have h := congrArg (b4cov_lineEquiv hE) hzero
          simpa only [z, ContinuousLinearEquiv.apply_symm_apply, map_zero] using h
        exact hqp (e.injOn hq (mem_extChartAt_source p) heq)
    filter_upwards [ht (w.property.2 p).eventually_analyticAt,
      hs.filter_mono nhdsWithin_le_nhds] with q hqa hqs
    exact RiemannRochEichler_loc_analytic_of_chart hE w w.property.1 p q hqs hqa
  exact mem_cofinite.mp (cofinite_le_codiscrete hg)


/-- Analytic centred coefficients characterize holomorphic fibrewise linear differentials. -/
lemma RiemannRochEichler_holForm_of_loc_analytic (hE : Module.finrank ℂ E = 1)
    (w : TangentBundle 𝓘(ℂ, E) C → ℂ) (hw : HurwitzPrymRR_IsLinear w)
    (ha : ∀ p, AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0) :
    w ∈ b3_HolForm E C := by
  apply b4cov_mem_holForm_of_coef hE w hw
  intro p
  let c := extChartAt 𝓘(ℂ, E) p p
  let A : E → ℂ := fun t ↦ (b4cov_lineEquiv hE).symm (t - c)
  have hA : AnalyticAt ℂ A c :=
    ((b4cov_lineEquiv hE).symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hA0 : A c = 0 := by simp [A]
  have hp : AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) (A c) := by
    rw [hA0]
    exact ha p
  have h := hp.comp hA
  convert h using 1
  funext t
  simp only [Function.comp_apply, HurwitzPrymRR_loc, A,
    ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  dsimp only [c]
  abel


/-- A meromorphic differential without poles has a holomorphic representative with the same germs. -/
lemma RiemannRochEichler_regularize_no_poles [T1Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (ho : ∀ p, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0) :
    ∃ v : b3_HolForm E C, ∀ p,
      HurwitzPrymRR_loc hE v p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p := by
  classical
  choose g hg he using fun p ↦ (w.property.2 p).meromorphicOrderAt_nonneg_iff.mp (ho p)
  let S := {p : C | ¬ AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0}
  have hS : S.Finite := RiemannRochEichler_nonanalytic_finite hE w
  let L := b4cov_lineEquiv hE
  let W : TangentBundle 𝓘(ℂ, E) C → ℂ := fun t ↦ L.symm t.2 * g t.1 0
  have hW : HurwitzPrymRR_IsLinear W := by
    intro p a u v
    change E at u v
    change L.symm (a • (u : E) + (v : E)) * g p 0 =
      a * (L.symm (u : E) * g p 0) + L.symm (v : E) * g p 0
    rw [map_add, map_smul]
    simp only [smul_eq_mul]
    ring
  have hgood (p : C) (hp : p ∉ S) (v : TangentSpace 𝓘(ℂ, E) p) :
      W ⟨p, v⟩ = w ⟨p, v⟩ := by
    have ha : AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0 := not_not.mp hp
    have hv0 : HurwitzPrymRR_loc hE w p 0 = g p 0 :=
      (ha.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        (hg p).continuousAt).mp (he p) |>.self_of_nhds
    have hloc0 : HurwitzPrymRR_loc hE w p 0 = w ⟨p, L 1⟩ := by
      change w ⟨(extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0), _⟩ = _
      rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
    have hv : v = L.symm v • L 1 := by
      change (v : E) = L.symm (v : E) • L 1
      rw [← map_smul, smul_eq_mul, mul_one]
      exact (L.apply_symm_apply (v : E)).symm
    change L.symm v * g p 0 = w ⟨p, v⟩
    rw [← hv0, hloc0]
    exact (w.property.1.smul p (L.symm v) (L 1)).symm.trans
      (congrArg (fun u : E ↦ w ⟨p, u⟩) hv.symm)
  have hloc (p : C) : HurwitzPrymRR_loc hE W p =ᶠ[𝓝[≠] 0]
      HurwitzPrymRR_loc hE w p := by
    let e := extChartAt 𝓘(ℂ, E) p
    let A : ℂ → E := fun z ↦ e p + L z
    let k : ℂ → C := fun z ↦ e.symm (A z)
    have hA : ContinuousAt A 0 := continuous_const.continuousAt.add L.continuous.continuousAt
    have hA0 : A 0 = e p := by simp [A]
    have hk0 : k 0 = p := by simp [k, hA0, e]
    have hAt : A 0 ∈ e.target := by rw [hA0]; exact mem_extChartAt_target p
    have hk : ContinuousAt k 0 :=
      ((continuousOn_extChartAt_symm p).continuousAt
        ((isOpen_extChartAt_target p).mem_nhds hAt)).comp hA
    have hav : ∀ᶠ z in 𝓝 (0 : ℂ), A z ∈ e.target :=
      hA.preimage_mem_nhds ((isOpen_extChartAt_target p).mem_nhds hAt)
    have havoid : ∀ᶠ z in 𝓝 (0 : ℂ), k z ∉ S \ {p} := by
      change k ⁻¹' (S \ {p})ᶜ ∈ 𝓝 (0 : ℂ)
      apply hk.preimage_mem_nhds
      apply hS.sdiff.isClosed.isOpen_compl.mem_nhds
      rw [hk0]
      exact fun h ↦ h.2 rfl
    filter_upwards [hav.filter_mono nhdsWithin_le_nhds,
      havoid.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hzt hzs hz0
    have hkp : k z ≠ p := by
      intro hkp
      have hAz : A z = e p := (e.right_inv hzt).symm.trans (congrArg e hkp)
      have hL : L z = 0 := by
        have h : e p + L z = e p + 0 := by simpa only [add_zero] using hAz
        exact add_left_cancel h
      exact hz0 (L.injective (hL.trans (map_zero L).symm))
    have hkS : k z ∉ S := fun h ↦ hzs ⟨h, hkp⟩
    exact hgood (k z) hkS (b4cov_vec p (k z) (L 1))
  have haW (p : C) : AnalyticAt ℂ (HurwitzPrymRR_loc hE W p) 0 := by
    have heq : HurwitzPrymRR_loc hE W p =ᶠ[𝓝[≠] 0] g p := (hloc p).trans (he p)
    have hzero : HurwitzPrymRR_loc hE W p 0 = g p 0 := by
      change W ⟨(extChartAt 𝓘(ℂ, E) p).symm
        (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0), _⟩ = _
      rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
      change L.symm (L 1) * g p 0 = g p 0
      rw [ContinuousLinearEquiv.symm_apply_apply, one_mul]
    exact (hg p).congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE heq hzero).symm
  exact ⟨⟨W, RiemannRochEichler_holForm_of_loc_analytic hE W hW haW⟩, hloc⟩


/-- A holomorphic form has an analytic coefficient in the centred line chart. -/
lemma RiemannRochEichler_loc_analytic (hE : Module.finrank ℂ E = 1)
    (w : b3_HolForm E C) (p : C) : AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0 := by
  have hA := b4cov_coef_analyticAt w w.property.1 p (b4cov_lineEquiv hE 1)
    (extChartAt 𝓘(ℂ, E) p p) (mem_extChartAt_target p)
  have hB : AnalyticAt ℂ (fun z : ℂ ↦ extChartAt 𝓘(ℂ, E) p p +
      b4cov_lineEquiv hE z) 0 :=
    analyticAt_const.add ((b4cov_lineEquiv hE).toContinuousLinearMap.analyticAt 0)
  have hA' : AnalyticAt ℂ (b4cov_coef w p (b4cov_lineEquiv hE 1))
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0) := by
    simpa only [map_zero, add_zero] using hA
  exact AnalyticAt.comp (f := fun z : ℂ ↦ extChartAt 𝓘(ℂ, E) p p +
    b4cov_lineEquiv hE z) (g := b4cov_coef w p (b4cov_lineEquiv hE 1)) hA' hB

/-- Punctured centred coefficient germs determine a holomorphic differential. -/
lemma RiemannRochEichler_holForm_germ_ext (hE : Module.finrank ℂ E = 1)
    (v w : b3_HolForm E C)
    (he : ∀ p, HurwitzPrymRR_loc hE v.1 p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w.1 p) :
    v = w := by
  apply Subtype.ext
  funext t
  have hp : v.1 ⟨t.1, b4cov_lineEquiv hE 1⟩ = w.1 ⟨t.1, b4cov_lineEquiv hE 1⟩ := by
    have hc := (RiemannRochEichler_loc_analytic hE v t.1).continuousAt
    have h := (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (RiemannRochEichler_loc_analytic hE w t.1).continuousAt).mp (he t.1) |>.self_of_nhds
    change v.1 ⟨(extChartAt 𝓘(ℂ, E) t.1).symm
      (extChartAt 𝓘(ℂ, E) t.1 t.1 + b4cov_lineEquiv hE 0), _⟩ =
      w.1 ⟨(extChartAt 𝓘(ℂ, E) t.1).symm
      (extChartAt 𝓘(ℂ, E) t.1 t.1 + b4cov_lineEquiv hE 0), _⟩ at h
    rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self] at h
    exact h
  have ht : t.2 = (b4cov_lineEquiv hE).symm t.2 • b4cov_lineEquiv hE 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact ((b4cov_lineEquiv hE).apply_symm_apply (t.2 : E)).symm
  change v.1 ⟨t.1, t.2⟩ = w.1 ⟨t.1, t.2⟩
  calc
    v.1 ⟨t.1, t.2⟩ = v.1 ⟨t.1, (b4cov_lineEquiv hE).symm t.2 • b4cov_lineEquiv hE 1⟩ :=
      congrArg (fun u : E ↦ v.1 ⟨t.1, u⟩) ht
    _ = (b4cov_lineEquiv hE).symm t.2 * v.1 ⟨t.1, b4cov_lineEquiv hE 1⟩ :=
      HurwitzPrymRR_IsLinear.smul v.property.2 _ _ _
    _ = (b4cov_lineEquiv hE).symm t.2 * w.1 ⟨t.1, b4cov_lineEquiv hE 1⟩ := by rw [hp]
    _ = w.1 ⟨t.1, (b4cov_lineEquiv hE).symm t.2 • b4cov_lineEquiv hE 1⟩ :=
      (HurwitzPrymRR_IsLinear.smul w.property.2 _ _ _).symm
    _ = w.1 ⟨t.1, t.2⟩ := congrArg (fun u : E ↦ w.1 ⟨t.1, u⟩) ht.symm


/-- Regularization of a linear family without poles is linear. -/
lemma RiemannRochEichler_linear_regularize [T1Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ))
    (hF : ∀ v, b4c_IsMeroForm hE (F v))
    (ho : ∀ v p, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0) :
    ∃ R : V →ₗ[ℂ] b3_HolForm E C, ∀ v p,
      HurwitzPrymRR_loc hE (R v).1 p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE (F v) p := by
  choose R hR using fun v ↦ RiemannRochEichler_regularize_no_poles hE ⟨F v, hF v⟩ (ho v)
  refine ⟨{ toFun := R, map_add' := ?_, map_smul' := ?_ }, hR⟩
  · intro u v
    apply RiemannRochEichler_holForm_germ_ext hE
    intro p
    filter_upwards [hR (u + v) p, hR u p, hR v p] with z huv hu hv
    change HurwitzPrymRR_loc hE (R (u + v)).1 p z =
      HurwitzPrymRR_loc hE (R u).1 p z + HurwitzPrymRR_loc hE (R v).1 p z
    rw [huv, hu, hv]
    exact congrFun (F.map_add u v) _
  · intro a v
    apply RiemannRochEichler_holForm_germ_ext hE
    intro p
    filter_upwards [hR (a • v) p, hR v p] with z hav hv
    change HurwitzPrymRR_loc hE (R (a • v)).1 p z =
      a • HurwitzPrymRR_loc hE (R v).1 p z
    rw [hav, hv]
    exact congrFun (F.map_smul a v) _


/-- A family without poles that is separated by its germs has dimension at most the genus. -/
lemma RiemannRochEichler_no_poles_finrank_le [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ))
    (hF : ∀ v, b4c_IsMeroForm hE (F v))
    (ho : ∀ v p, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0)
    (hsep : ∀ v, (∀ p, HurwitzPrymRR_loc hE (F v) p =ᶠ[𝓝[≠] 0] 0) → v = 0) :
    Module.finrank ℂ V ≤ Module.finrank ℂ (b3_HolForm E C) := by
  haveI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  haveI : Module.Finite ℂ (b3_HolForm E C) := b3Forms_holForm_finiteDimensional hE
  obtain ⟨R, hR⟩ := RiemannRochEichler_linear_regularize hE F hF ho
  apply LinearMap.finrank_le_finrank_of_injective (f := R)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  apply hsep v
  intro p
  have h := hR v p
  rw [hv] at h
  exact h.symm


/-- A simple-pole family larger than the holomorphic space has a nonzero residue. -/
lemma RiemannRochEichler_exists_nonzero_residue [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ))
    (hF : ∀ v, b4c_IsMeroForm hE (F v))
    (ho : ∀ v p, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0)
    (hsep : ∀ v, (∀ p, HurwitzPrymRR_loc hE (F v) p =ᶠ[𝓝[≠] 0] 0) → v = 0)
    (hdim : Module.finrank ℂ (b3_HolForm E C) < Module.finrank ℂ V) :
    ∃ v p, b4c_res (hE := hE) (F v) p ≠ 0 := by
  by_contra h
  push_neg at h
  have hn : ∀ v p, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) p) 0 := by
    intro v p
    apply ((hF v).2 p).meromorphicOrderAt_nonneg_iff.mpr
    exact (RiemannRochEichler_simple_pole_removable ((hF v).2 p) (ho v p)).mp (h v p)
  exact (not_lt_of_ge (RiemannRochEichler_no_poles_finrank_le hE F hF hn hsep)) hdim


/-- A sufficiently large two-pole family supplies a differential with residues minus one and one. -/
lemma RiemannRochEichler_third_kind_of_family [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ))
    (hF : ∀ v, b4c_IsMeroForm hE (F v)) (p q : C) (hpq : p ≠ q)
    (ho : ∀ v x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) x) 0)
    (hout : ∀ v x, x ≠ p → x ≠ q →
      0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE (F v) x) 0)
    (hsep : ∀ v, (∀ x, HurwitzPrymRR_loc hE (F v) x =ᶠ[𝓝[≠] 0] 0) → v = 0)
    (hdim : Module.finrank ℂ (b3_HolForm E C) < Module.finrank ℂ V) :
    ∃ w : b4c_MeroForm E C hE,
      b4c_res (hE := hE) w p = -1 ∧ b4c_res (hE := hE) w q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) ∧
      ∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 := by
  classical
  obtain ⟨v, x, hx⟩ := RiemannRochEichler_exists_nonzero_residue hE F hF ho hsep hdim
  let w : b4c_MeroForm E C hE := ⟨F v, hF v⟩
  have hs : Function.support (b4c_res (hE := hE) w) ⊆ ({p, q} : Finset C) := by
    intro y hy
    change y ∈ ({p, q} : Finset C)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    exact hy (residue_eq_zero_of_meromorphicOrderAt_nonneg (hout v y h.1 h.2))
  have hsum : b4c_res (hE := hE) w p + b4c_res (hE := hE) w q = 0 := by
    have h := b4c_residue_sum_aux hE w
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_pair hpq] at h
    exact h
  have hp : b4c_res (hE := hE) w p ≠ 0 := by
    intro hp
    have hq : b4c_res (hE := hE) w q = 0 := by simpa only [hp, zero_add] using hsum
    have hm := hs hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hx hp
    · exact hx hq
  let c : ℂ := -(b4c_res (hE := hE) w p)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hp)
  have hmw : b4c_IsMeroForm hE (fun t ↦ c * w t) := by
    refine ⟨?_, fun y ↦ (w.property.2 y).const_smul c⟩
    intro y a u t
    change c * w ⟨y, a • u + t⟩ = _
    rw [w.property.1 y a u t]
    ring
  let w' : b4c_MeroForm E C hE := ⟨fun t ↦ c * w t, hmw⟩
  have hr (y : C) : b4c_res (hE := hE) w' y = c * b4c_res (hE := hE) w y := by
    change residue (fun z ↦ c * HurwitzPrymRR_loc hE w y z) 0 =
      c * residue (HurwitzPrymRR_loc hE w y) 0
    exact residue_const_mul c
  have hord (y : C) : meromorphicOrderAt (HurwitzPrymRR_loc hE w' y) 0 =
      meromorphicOrderAt (HurwitzPrymRR_loc hE w y) 0 :=
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc
  refine ⟨w', ?_, ?_, ?_, ?_⟩
  · rw [hr]
    simp only [c, neg_mul, inv_mul_cancel₀ hp]
  · rw [hr, eq_neg_of_add_eq_zero_right hsum]
    simp only [c, neg_mul_neg, inv_mul_cancel₀ hp]
  · intro y
    rw [hord]
    exact ho v y
  · intro y hyp hyq
    rw [hord]
    exact hout v y hyp hyq


/-- Elements of a Riemann--Roch space are continuous on the complement of the divisor support. -/
lemma RiemannRochEichler_L_continuous (D : C →₀ ℤ) (g : b4c_L (E := E) D) :
    Continuous g.1 := by
  rcases g with ⟨g, hg⟩
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, _, hf, _, rfl⟩ := hg
    have hsrc (x : {x : C // x ∉ D.support}) : f x.1 ∈ b4cov_chart0.source := by
      rw [b4cov_chart0_source]
      exact OnePoint.ne_infty_iff_exists.mp (hf x.1 x.2)
    have hc := b4cov_chart0.continuousOn.comp_continuous
      (f.property.1.continuous.comp continuous_subtype_val) hsrc
    apply hc.congr
    intro x
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hf x.1 x.2)
    change b4cov_chart0 (f x.1) = (f x.1).elim 0 id
    rw [← hz, b4cov_chart0_coe]
    rfl
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact continuous_const.smul hf


/-- Multiplication by a differential with finite orders separates Riemann--Roch restrictions in germs. -/
lemma RiemannRochEichler_L_mul_germ_separating [T1Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (w : b4c_MeroForm E C hE)
    (hw : ∀ p, meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0 ≠ ⊤)
    (M : b4c_L (E := E) D →ₗ[ℂ] (TangentBundle 𝓘(ℂ, E) C → ℂ))
    (hM : ∀ g t, M g t = if ht : t.1 ∉ D.support then g.1 ⟨t.1, ht⟩ * w t else 0)
    (g : b4c_L (E := E) D)
    (hg : ∀ p, HurwitzPrymRR_loc hE (M g) p =ᶠ[𝓝[≠] 0] 0) : g = 0 := by
  classical
  let G : C → ℂ := fun x ↦ if hx : x ∉ D.support then g.1 ⟨x, hx⟩ else 0
  have hGc : ContinuousOn G {x : C | x ∉ D.support} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (RiemannRochEichler_L_continuous D g).congr
    intro x
    change g.1 x = if hx : x.1 ∉ D.support then g.1 ⟨x.1, hx⟩ else 0
    simp only [dite_eq_left x.2]
  apply Subtype.ext
  funext x
  let p := x.1
  let L := b4cov_lineEquiv hE
  let e := extChartAt 𝓘(ℂ, E) p
  let A : ℂ → E := fun z ↦ e p + L z
  let k : ℂ → C := fun z ↦ e.symm (A z)
  have hA : ContinuousAt A 0 := continuous_const.continuousAt.add L.continuous.continuousAt
  have hA0 : A 0 = e p := by simp [A]
  have hk0 : k 0 = p := by simp [k, hA0, e]
  have hAt : A 0 ∈ e.target := by rw [hA0]; exact mem_extChartAt_target p
  have hk : ContinuousAt k 0 :=
    ((continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hAt)).comp hA
  have hGp : ContinuousAt G p := hGc.continuousAt
    (D.support.finite_toSet.isClosed.isOpen_compl.mem_nhds x.2)
  have hGk : ContinuousAt (fun z ↦ G (k z)) 0 := by
    have hc : ContinuousAt G (k 0) := by rw [hk0]; exact hGp
    exact hc.comp hk
  have hmul (z : ℂ) : HurwitzPrymRR_loc hE (M g) p z =
      G (k z) * HurwitzPrymRR_loc hE w p z := by
    rw [HurwitzPrymRR_loc, b4cov_coef, hM]
    change (if ht : k z ∉ D.support then g.1 ⟨k z, ht⟩ * _ else 0) = _
    by_cases hz : k z ∉ D.support
    · simp only [dite_eq_left hz, G]
      rfl
    · simp only [dite_eq_right hz, G]
      exact (zero_mul _).symm
  have he : (fun z ↦ G (k z)) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [hg p,
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w.property.2 p)).mp (hw p)] with z hz hn
    rw [hmul] at hz
    exact (mul_eq_zero.mp hz).resolve_right hn
  have hz := (hGk.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp he |>.self_of_nhds
  change G (k 0) = 0 at hz
  rw [hk0] at hz
  change (if hx : x.1 ∉ D.support then g.1 ⟨x.1, hx⟩ else 0) = 0 at hz
  rw [dite_eq_left x.2] at hz
  exact hz


structure RiemannRochRR_GenusZeroMapData (E C : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C] where
  toFun : C → OnePoint ℂ
  contMDiff_toFun : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω toFun
  bijective : Function.Bijective toFun
  ramIndex_one : ∀ x, b4_ramIndex E ℂ toFun x = 1

noncomputable def RiemannRochRR_genusZeroMapData [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (hg : Module.finrank ℂ (b3_HolForm E C) = 0) :
    RiemannRochRR_GenusZeroMapData E C := by
  let p₀ : C := Classical.choice (inferInstance : Nonempty C)
  let p : Fin (Module.finrank ℂ (b3_HolForm E C) + 1) → C := fun _ ↦ p₀
  have hp : Function.Injective p := by
    intro i j _
    apply Fin.eq_of_val_eq
    omega
  let hex := b4c_exists_meroFun_aux hE p hp
  let f := Classical.choose hex
  have hfSpec := Classical.choose_spec hex
  have hnc := hfSpec.1
  have hord := hfSpec.2
  change ∃ x y, f x ≠ f y at hnc
  change ∀ x, -(1 : ℤ) ≤ b4c_ord E f x ∧
    (x ∉ Set.range p → 0 ≤ b4c_ord E f x) at hord
  have hf := f.2.1
  have hsurj : Function.Surjective f := b4cov_surjective (by simp) f hf hnc
  let xInf := Classical.choose (hsurj OnePoint.infty)
  have hxInf := Classical.choose_spec (hsurj OnePoint.infty)
  have hinf0 : OnePoint.infty ≠ ((0 : ℂ) : OnePoint ℂ) := (OnePoint.coe_ne_infty 0).symm
  have hxInf0 : f xInf ≠ ((0 : ℂ) : OnePoint ℂ) := by rw [hxInf]; exact hinf0
  have hxInfRange : xInf ∈ Set.range p := by
    by_contra hx
    have hord0 := (hord xInf).2 hx
    have hpos : 1 ≤ b4_ramIndex E ℂ f xInf := b4cov_ramIndex_pos f hf hnc xInf
    simp only [b4c_ord] at hord0
    rw [hxInf] at hord0
    simp at hord0
    omega
  have hxInfP : xInf = p₀ := by
    let i := Classical.choose hxInfRange
    have hi := Classical.choose_spec hxInfRange
    simpa [p] using hi.symm
  have hramInf : b4_ramIndex E ℂ f xInf = 1 := by
    have hlower := (hord xInf).1
    have hpos : 1 ≤ b4_ramIndex E ℂ f xInf := b4cov_ramIndex_pos f hf hnc xInf
    simp only [b4c_ord] at hlower
    rw [hxInf] at hlower
    simp only [Int.reduceNeg, OnePoint.infty_ne_coe, ↓reduceIte, neg_le_neg_iff, Nat.cast_le_one] at hlower
    exact Nat.le_antisymm hlower hpos
  have hfiberInf : f ⁻¹' {OnePoint.infty} = {xInf} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxrange : x ∈ Set.range p := by
        by_contra hxr
        have hord0 := (hord x).2 hxr
        have hpos : 1 ≤ b4_ramIndex E ℂ f x := b4cov_ramIndex_pos f hf hnc x
        have hx0 : f x ≠ ((0 : ℂ) : OnePoint ℂ) := by rw [hx]; exact hinf0
        simp only [b4c_ord] at hord0
        rw [hx] at hord0
        simp at hord0
        omega
      let i := Classical.choose hxrange
      have hi := Classical.choose_spec hxrange
      have hxp : x = p₀ := by simpa [p] using hi.symm
      exact hxp.trans hxInfP.symm
    · rintro rfl
      exact hxInf
  have hdegInf : b4_fiberDegree E ℂ f OnePoint.infty = 1 := by
    simp [b4_fiberDegree, hfiberInf, hramInf]
  have hdeg (y : OnePoint ℂ) : b4_fiberDegree E ℂ f y = 1 :=
    (b4cov_fiberDegree_eq hE (by simp) f hf hnc y OnePoint.infty).trans hdegInf
  have hram (x : C) : b4_ramIndex E ℂ f x = 1 := by
    have hfin := b4cov_fiber_finite hE f hf hnc (f x)
    have hxmem : x ∈ f ⁻¹' {f x} := by simp
    have hle : b4_ramIndex E ℂ f x ≤ b4_fiberDegree E ℂ f (f x) := by
      rw [b4_fiberDegree]
      rw [finsum_mem_def]
      have hsupp : Function.HasFiniteSupport
          (fun z ↦ if z ∈ f ⁻¹' {f x} then b4_ramIndex E ℂ f z else 0) := by
        apply hfin.subset
        intro z hz
        by_contra hzm
        change (if z ∈ f ⁻¹' {f x} then b4_ramIndex E ℂ f z else 0) ≠ 0 at hz
        rw [if_neg hzm] at hz
        exact hz rfl
      simpa [Set.indicator, hxmem] using
        single_le_finsum x hsupp (fun z ↦ by positivity)
    rw [hdeg] at hle
    exact Nat.le_antisymm hle (b4cov_ramIndex_pos f hf hnc x)
  have hcard (y : OnePoint ℂ) : (f ⁻¹' {y}).ncard = 1 := by
    rw [← hdeg y, b4_fiberDegree, ← finsum_one]
    exact finsum_mem_congr rfl fun x _ ↦ (hram x).symm
  have hinj : Function.Injective f := by
    intro x x' hxx'
    let a := Classical.choose (Set.ncard_eq_one.mp (hcard (f x)))
    have ha := Classical.choose_spec (Set.ncard_eq_one.mp (hcard (f x)))
    have hx : x ∈ f ⁻¹' {f x} := by simp
    have hx' : x' ∈ f ⁻¹' {f x} := by simpa [hxx']
    rw [ha] at hx hx'
    simpa using hx.trans hx'.symm
  exact ⟨f, hf, ⟨hinj, hsurj⟩, hram⟩


end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
