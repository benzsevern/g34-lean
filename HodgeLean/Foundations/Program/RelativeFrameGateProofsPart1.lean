module

public import HodgeLean.Foundations.Program.RelativeFrameGateDefs

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace HodgeLean.Foundations.Program
set_option maxHeartbeats 400000 in
local instance rf2_decidableProofs (p : Prop) : Decidable p := Classical.propDecidable p

set_option maxHeartbeats 400000 in
theorem rf2_bddHol_closed {U : Set ℂ} (hU : IsOpen U) :
    IsClosed (b63r_bddHol U : Set (U →ᵇ ℂ)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro F f hF hlim
  choose g hg he using hF
  let g₀ : ℂ → ℂ := fun z ↦ if hz : z ∈ U then f ⟨z, hz⟩ else 0
  refine ⟨g₀, ?_, ?_⟩
  · have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
    have hu' : TendstoUniformlyOn g g₀ atTop U := by
      rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
      have he' : (fun n (z : U) ↦ g n z) = (fun n (z : U) ↦ F n z) := by
        funext n z
        exact (he n z).symm
      rw [he']
      have he₀ : g₀ ∘ (Subtype.val : U → ℂ) = (fun z : U ↦ f z) := by
        funext z
        exact dif_pos z.property
      rw [he₀]
      exact hu
    exact hu'.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hg) hU
  · intro z
    simp only [g₀, dite_eq_left z.property]

set_option maxHeartbeats 400000 in
theorem rf2_bddForm_banach_aux {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} (P : rf2_PieceCover C O) :
    IsClosed (rf2_bddForm P : Set (∀ i, b63r_bddHol (P.piece i))) ∧
      CompleteSpace (rf2_bddForm P) := by
  have hf : IsClosed (rf2_bddForm P : Set (∀ i, b63r_bddHol (P.piece i))) := by
    change IsClosed {f : ∀ i, b63r_bddHol (P.piece i) | ∀ i j (z : P.piece i) (w : P.piece j),
      (P.chart i).symm z = (P.chart j).symm w →
      (f i : P.piece i →ᵇ ℂ) z = (f j : P.piece j →ᵇ ℂ) w *
        deriv (P.chart j ∘ (P.chart i).symm) z}
    simp only [setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro z
    apply isClosed_iInter
    intro w
    apply isClosed_iInter
    intro h
    apply isClosed_eq <;> fun_prop
  letI : ∀ i, CompleteSpace (b63r_bddHol (P.piece i)) :=
    fun i ↦ (rf2_bddHol_closed (P.isOpen i)).completeSpace_coe
  exact ⟨hf, hf.completeSpace_coe⟩

set_option maxHeartbeats 400000 in
theorem rf2_bddForm_coeff_bound_aux {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} (P : rf2_PieceCover C O) (i : Fin P.n) :
    ‖rf2_bddForm_coeff P i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖f.val i‖ ≤ 1 * ‖f.val‖
  simpa only [one_mul] using (norm_le_pi_norm f.val i)

set_option maxHeartbeats 400000 in
theorem rf2_wirtingerDbar_contDiffOn {U : Set ℂ} (hU : IsOpen U)
    {a : ℂ → ℂ} (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (wirtingerDbar a) U := by
  unfold wirtingerDbar
  exact (antiLinearPart.contDiff.comp_contDiffOn
    (ha.fderiv_of_isOpen hU (by simp))).clm_apply contDiffOn_const

set_option maxHeartbeats 400000 in
theorem rf2_antiLinearPart_scalar (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    antiLinearPart L a = star a * antiLinearPart L 1 := by
  have he := RiemannRochAna_antilinear (E := ℂ) L a 1 0
  simpa only [smul_eq_mul, mul_one, add_zero, map_zero, mul_zero, zero_div,
    antiLinearPart_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    div_eq_mul_inv, zero_mul, add_zero, mul_comm (2⁻¹ : ℂ)] using he

set_option maxHeartbeats 400000 in
theorem rf2_wirtingerDbar_comp {g t : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (t z)) (ht : DifferentiableAt ℂ t z) :
    wirtingerDbar (g ∘ t) z = star (deriv t z) * wirtingerDbar g (t z) := by
  unfold wirtingerDbar
  rw [fderiv_comp z hg (ht.restrictScalars ℝ), ht.fderiv_restrictScalars ℝ,
    antiLinearPart_comp_restrictScalars]
  change antiLinearPart (fderiv ℝ g (t z)) ((fderiv ℂ t z) 1) = _
  rw [fderiv_eq_deriv_mul, mul_one, rf2_antiLinearPart_scalar]

set_option maxHeartbeats 400000 in
theorem rf2_wirtingerDbar_mul {g h : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    wirtingerDbar (fun z ↦ g z * h z) z =
      g z * wirtingerDbar h z + h z * wirtingerDbar g z := by
  simp only [wirtingerDbar, fderiv_fun_mul hg hh, antiLinearPart_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_one]
  ring

set_option maxHeartbeats 400000 in
theorem rf2_wirtingerDbar_hol {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) : wirtingerDbar g z = 0 := by
  unfold wirtingerDbar
  rw [hg.fderiv_restrictScalars ℝ, antiLinearPart_restrictScalars]
  rfl

set_option maxHeartbeats 400000 in
theorem rf2_chart_transition_analytic (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (x y : C) (z : ℂ)
    (hz : z ∈ (chartAt ℂ x).target)
    (hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source) :
    AnalyticAt ℂ (chartAt ℂ y ∘ (chartAt ℂ x).symm) z := by
  simpa only [extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp] using
    b4cov_analyticAt_chart (id : C → C) contMDiff_id x y z
      (by simpa only [mfld_simps] using hz)
      (by simpa only [mfld_simps] using hy)

set_option maxHeartbeats 400000 in
theorem rf2_dbar10_smooth_aux (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (v : rf2_smoothForms C 1 0) :
    rf2_dbar10 C v.val ∈ rf2_smoothForms C 1 1 := by
  choose g hg he using v.property.1
  have hder (x : C) (z : (chartAt ℂ x).target) :
      wirtingerDbar (rf2_extend C v.val x) z = wirtingerDbar (g x) z := by
    have heq : rf2_extend C v.val x =ᶠ[𝓝 (z : ℂ)] g x := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds z.property] with u hu
      simp only [rf2_extend, dite_eq_left hu, he x ⟨u, hu⟩]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ antiLinearPart L 1) heq.fderiv_eq
  constructor
  · intro x
    refine ⟨fun z ↦ -wirtingerDbar (g x) z,
      (rf2_wirtingerDbar_contDiffOn (chartAt ℂ x).open_target (hg x)).neg, ?_⟩
    intro z
    exact congrArg Neg.neg (hder x z)
  · intro x y z w hzw
    let t : ℂ → ℂ := chartAt ℂ y ∘ (chartAt ℂ x).symm
    have hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source := by
      rw [hzw]
      exact (chartAt ℂ y).map_target w.property
    have htw : t z = w := by
      dsimp [t]
      rw [hzw, (chartAt ℂ y).right_inv w.property]
    have ht : AnalyticAt ℂ t z := rf2_chart_transition_analytic C x y z z.property hy
    have hgy : DifferentiableAt ℝ (g y) (t z) := by
      rw [htw]
      exact ((hg y w w.property).contDiffAt
        ((chartAt ℂ y).open_target.mem_nhds w.property)).differentiableAt (by simp)
    have heq : g x =ᶠ[𝓝 (z : ℂ)] (fun u ↦ g y (t u) * deriv t u) := by
      let e := (chartAt ℂ x).symm.trans (chartAt ℂ y)
      have hz : (z : ℂ) ∈ e.source := ⟨z.property, hy⟩
      filter_upwards [e.open_source.mem_nhds hz] with u hu
      have htu : t u ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hu.2
      have hh := v.property.2 x y ⟨u, hu.1⟩ ⟨t u, htu⟩
        ((chartAt ℂ y).left_inv hu.2).symm
      simpa only [he, pow_one, pow_zero, mul_one] using hh
    have hd : wirtingerDbar (g x) z =
        deriv t z * (star (deriv t z) * wirtingerDbar (g y) (t z)) := by
      have hh : wirtingerDbar (g x) z =
          wirtingerDbar (fun u ↦ g y (t u) * deriv t u) z :=
        congrArg (fun L : ℂ →L[ℝ] ℂ ↦ antiLinearPart L 1) heq.fderiv_eq
      rw [hh]
      change wirtingerDbar (fun u ↦ (g y ∘ t) u * deriv t u) (z : ℂ) = _
      rw [rf2_wirtingerDbar_mul (hgy.comp (z : ℂ) (ht.differentiableAt.restrictScalars ℝ))
        (ht.deriv.differentiableAt.restrictScalars ℝ),
        rf2_wirtingerDbar_hol ht.deriv.differentiableAt, mul_zero, zero_add]
      rw [rf2_wirtingerDbar_comp hgy ht.differentiableAt]
    change -wirtingerDbar (rf2_extend C v.val x) z =
      -wirtingerDbar (rf2_extend C v.val y) w * deriv t z ^ 1 * star (deriv t z) ^ 1
    rw [hder x z, hder y w, hd, htw, pow_one, pow_one]
    ring

set_option maxHeartbeats 400000 in
local instance rf2_tangentCharted (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] : ChartedSpace (ℂ × ℂ) (TangentBundle 𝓘(ℂ, ℂ) C) :=
  inferInstanceAs (ChartedSpace (ModelProd ℂ ℂ) (TangentBundle 𝓘(ℂ, ℂ) C))

set_option maxHeartbeats 400000 in
def rf2_coeffToTangent (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] :
    rf2_smoothForms C 0 1 →ₗ[ℂ] (TangentBundle 𝓘(ℂ, ℂ) C → ℂ) where
  toFun f p := f.val p.1 ⟨chartAt ℂ p.1 p.1, mem_chart_target ℂ p.1⟩ * (starRingEnd ℂ) p.2
  map_add' := by intros; ext p; exact add_mul _ _ _
  map_smul' := by intros; ext p; exact mul_assoc _ _ _

set_option maxHeartbeats 400000 in
theorem rf2_coeffToTangent_fibre (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (f : rf2_smoothForms C 0 1)
    (x : C) (a v w : ℂ) :
    rf2_coeffToTangent C f ⟨x, a • v + w⟩ =
      star a * rf2_coeffToTangent C f ⟨x, v⟩ + rf2_coeffToTangent C f ⟨x, w⟩ := by
  change _ * star (a * v + w) = _
  rw [star_add, star_mul]
  change _ = star a * (_ * star v) + _ * star w
  ring

set_option maxHeartbeats 400000 in
theorem rf2_coeffToTangent_chartVec (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (f : rf2_smoothForms C 0 1)
    (x : C) (z : (chartAt ℂ x).target) (v : ℂ) :
    rf2_coeffToTangent C f (b3Forms_chartVec x v z) = f.val x z * star v := by
  let y : C := (chartAt ℂ x).symm z
  have he := f.property.2 x y z
    ⟨chartAt ℂ y y, mem_chart_target ℂ y⟩ (by
      exact ((chartAt ℂ y).left_inv (mem_chart_source ℂ y)).symm)
  simp only [pow_zero, pow_one, mul_one] at he
  change f.val y ⟨chartAt ℂ y y, mem_chart_target ℂ y⟩ *
    star (fderiv ℂ (b3Forms_tr (E := ℂ) x y) (z : ℂ) v) = _
  rw [fderiv_eq_deriv_mul, star_mul, he]
  simp only [b3Forms_tr]
  ring

set_option maxHeartbeats 400000 in
theorem rf2_tangentChart_symm (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (p : TangentBundle 𝓘(ℂ, ℂ) C)
    (u : ℂ × ℂ) (hu : u.1 ∈ (chartAt ℂ p.1).target) :
    (chartAt (ℂ × ℂ) p).symm u = b3Forms_chartVec p.1 u.2 u.1 := by
  change (⟨(chartAt ℂ p.1).symm u.1,
    (tangentBundleCore 𝓘(ℂ, ℂ) C).coordChange (achart ℂ p.1)
      (achart ℂ ((chartAt ℂ p.1).symm u.1)) ((chartAt ℂ p.1).symm u.1) u.2⟩ :
      TangentBundle 𝓘(ℂ, ℂ) C) = _
  simp only [tangentBundleCore_coordChange, mfld_simps,
    (chartAt ℂ p.1).right_inv hu, b3Forms_chartVec, b3Forms_tr, fderivWithin_univ]

attribute [local instance] b3Forms_isManifold_real

set_option maxHeartbeats 400000 in
theorem rf2_coeffToTangent_smooth (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (f : rf2_smoothForms C 0 1) :
    ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞ (rf2_coeffToTangent C f) := by
  intro p
  obtain ⟨g, hg, he⟩ := f.property.1 p.1
  let q : ℂ × ℂ := chartAt (ℂ × ℂ) p p
  have hq : q.1 ∈ (chartAt ℂ p.1).target := mem_chart_target ℂ p.1
  have hA : ContDiffAt ℝ ∞ (fun u : ℂ × ℂ ↦ g u.1 * star u.2) q :=
    ((hg q.1 hq).contDiffAt ((chartAt ℂ p.1).open_target.mem_nhds hq)).comp q contDiffAt_fst |>.mul
      (Complex.conjCLE.contDiff.contDiffAt.comp q contDiffAt_snd)
  rw [contMDiffAt_iff_source]
  simp only [ModelWithCorners.tangent, ← modelWithCornersSelf_prod, mfld_simps]
  apply hA.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ p.1).open_target.preimage continuous_fst |>.mem_nhds hq] with u hu
  change rf2_coeffToTangent C f ((chartAt (ℂ × ℂ) p).symm u) = g u.1 * star u.2
  rw [rf2_tangentChart_symm C p u hu, rf2_coeffToTangent_chartVec C f p.1 ⟨u.1, hu⟩ u.2,
    he ⟨u.1, hu⟩]

set_option maxHeartbeats 400000 in
theorem rf2_chartVec_transition (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (x y : C) (z : (chartAt ℂ x).target)
    (w : (chartAt ℂ y).target)
    (hzw : (chartAt ℂ x).symm z = (chartAt ℂ y).symm w) :
    b3Forms_chartVec x (1 : ℂ) z =
      b3Forms_chartVec y (deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z) w := by
  let p : C := (chartAt ℂ y).symm w
  have hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source := by
    rw [hzw]
    exact (chartAt ℂ y).map_target w.property
  have hp : (chartAt ℂ x).symm z ∈ (chartAt ℂ p).source := by
    rw [hzw]
    exact mem_chart_source ℂ p
  have ht : b3Forms_tr x y (z : ℂ) = w := by
    change chartAt ℂ y ((chartAt ℂ x).symm z) = w
    rw [hzw, (chartAt ℂ y).right_inv w.property]
  have hd := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1)
    (b3Forms_fderiv_tr_comp_complex (x := x) (y := y) (z := p) ⟨z.property, hy⟩ hp)
  rw [ContinuousLinearMap.comp_apply, ht, fderiv_eq_deriv_mul, mul_one] at hd
  simp only [b3Forms_chartVec, hzw]
  congr 1

set_option maxHeartbeats 400000 in
def rf2_tangentToCoeff (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] :
    b4c_Smooth01 ℂ C →ₗ[ℂ] rf2_smoothForms C 0 1 where
  toFun θ := ⟨fun x z ↦ θ.val (b3Forms_chartVec x (1 : ℂ) z), by
    constructor
    · intro x
      refine ⟨fun z ↦ θ.val (b3Forms_chartVec x (1 : ℂ) z), ?_, fun _ ↦ rfl⟩
      have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
          (b3Forms_chartVec x (1 : ℂ)) (chartAt ℂ x).target := by
        intro u hu
        have h := b3Forms_contMDiffOn_chartVec x (1 : ℂ) u hu
        simp only [ModelWithCorners.tangent, ← modelWithCornersSelf_prod] at h ⊢
        exact (b3A_contMDiffWithinAt_real h).of_le (by simp)
      exact (θ.property.1.comp_contMDiffOn hc).contDiffOn
    · intro x y z w hzw
      simp only [pow_zero, pow_one, mul_one]
      rw [rf2_chartVec_transition C x y z w hzw]
      let a := deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) (z : ℂ)
      have hθ := θ.property.2 ((chartAt ℂ y).symm w) a
        ((b3Forms_chartVec y (1 : ℂ) w).2) 0
      simp only [add_zero, RiemannRochAna_zero_fibre θ, add_zero] at hθ
      simp only [b3Forms_chartVec, fderiv_eq_smul_deriv, one_smul] at hθ ⊢
      change θ.val ⟨(chartAt ℂ y).symm w,
        a * deriv (b3Forms_tr (E := ℂ) y ((chartAt ℂ y).symm w)) (w : ℂ)⟩ =
        star a * θ.val ⟨(chartAt ℂ y).symm w,
          deriv (b3Forms_tr (E := ℂ) y ((chartAt ℂ y).symm w)) (w : ℂ)⟩ at hθ
      change θ.val ⟨(chartAt ℂ y).symm w,
        a * deriv (b3Forms_tr (E := ℂ) y ((chartAt ℂ y).symm w)) (w : ℂ)⟩ =
        θ.val ⟨(chartAt ℂ y).symm w,
          deriv (b3Forms_tr (E := ℂ) y ((chartAt ℂ y).symm w)) (w : ℂ)⟩ * star a
      exact hθ.trans (mul_comm _ _)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

set_option maxHeartbeats 400000 in
def rf2_coeffToSmoothTangent (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] :
    rf2_smoothForms C 0 1 →ₗ[ℂ] b4c_Smooth01 ℂ C :=
  (rf2_coeffToTangent C).codRestrict (b4c_Smooth01 ℂ C) (fun f ↦
    ⟨rf2_coeffToTangent_smooth C f, rf2_coeffToTangent_fibre C f⟩)

set_option maxHeartbeats 400000 in
def rf2_smooth01Equiv (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] :
    rf2_smoothForms C 0 1 ≃ₗ[ℂ] b4c_Smooth01 ℂ C where
  toLinearMap := rf2_coeffToSmoothTangent C
  invFun := rf2_tangentToCoeff C
  left_inv f := by
    apply Subtype.ext
    funext x z
    change rf2_coeffToTangent C f (b3Forms_chartVec x (1 : ℂ) z) = f.val x z
    simpa only [star_one, mul_one] using rf2_coeffToTangent_chartVec C f x z 1
  right_inv θ := by
    apply Subtype.ext
    funext p
    have hv : b3Forms_chartVec p.1 (1 : ℂ) (chartAt ℂ p.1 p.1) =
        (⟨p.1, (1 : ℂ)⟩ : TangentBundle 𝓘(ℂ, ℂ) C) := by
      simp only [b3Forms_chartVec, (chartAt ℂ p.1).left_inv (mem_chart_source ℂ p.1)]
      rw [(b3Forms_tr_self_eventuallyEq (mem_chart_target ℂ p.1)).fderiv_eq, fderiv_id]
      rw [(chartAt ℂ p.1).left_inv (mem_chart_source ℂ p.1)]
      rfl
    change θ.val (b3Forms_chartVec p.1 (1 : ℂ) (chartAt ℂ p.1 p.1)) * (starRingEnd ℂ) p.2 = θ.val p
    rw [hv]
    have hθ := θ.property.2 p.1 (p.2 : ℂ) (1 : ℂ) (0 : ℂ)
    simp only [smul_eq_mul, mul_one, add_zero, RiemannRochAna_zero_fibre θ, add_zero] at hθ
    change θ.val p = (starRingEnd ℂ) p.2 * θ.val ⟨p.1, (1 : ℂ)⟩ at hθ
    exact (mul_comm _ _).trans hθ.symm

set_option maxHeartbeats 400000 in
theorem rf2_dbar_chart (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (u : b4c_SmoothFun ℂ C)
    (x : C) (z : (chartAt ℂ x).target) :
    b4c_dbar ℂ C u (b3Forms_chartVec x (1 : ℂ) z) =
      wirtingerDbar ((u : C → ℂ) ∘ (chartAt ℂ x).symm) z := by
  let p : C := (chartAt ℂ x).symm z
  let t : ℂ → ℂ := chartAt ℂ p ∘ (chartAt ℂ x).symm
  let k : ℂ → ℂ := (u : C → ℂ) ∘ (chartAt ℂ p).symm
  have ht : AnalyticAt ℂ t z :=
    rf2_chart_transition_analytic C x p z z.property (mem_chart_source ℂ p)
  have hk : DifferentiableAt ℝ k (t z) :=
    differentiableAt_comp_chartAt_symm (by simp) (u.property p)
  have heq : (u : C → ℂ) ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (z : ℂ)] k ∘ t := by
    filter_upwards [(b3Forms_isOpen_trDom x p).mem_nhds
      (b3Forms_mem_trDom_self z.property)] with w hw
    simp only [k, t, Function.comp_apply, (chartAt ℂ p).left_inv hw.2]
  have hr : wirtingerDbar ((u : C → ℂ) ∘ (chartAt ℂ x).symm) z =
      star (deriv t z) * wirtingerDbar k (t z) := by
    unfold wirtingerDbar
    rw [heq.fderiv_eq]
    exact rf2_wirtingerDbar_comp hk ht.differentiableAt
  rw [hr]
  have hm := mfderiv_eq_fderiv_comp_chartAt_symm
    (u.property.mdifferentiable (by simp) p)
  let du : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u : C → ℂ) p
  change (du ((fderiv ℂ t z) 1) + Complex.I * du (Complex.I * ((fderiv ℂ t z) 1))) / 2 = _
  have hdu : du = fderiv ℝ k (t z) := hm
  rw [hdu, fderiv_eq_deriv_mul, mul_one]
  have ha := rf2_antiLinearPart_scalar (fderiv ℝ k (t z)) (deriv t z)
  simpa only [wirtingerDbar, antiLinearPart_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv,
    mul_comm (2⁻¹ : ℂ), smul_eq_mul] using ha

set_option maxHeartbeats 400000 in
def rf2_dbar00Linear (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] : b4c_SmoothFun ℂ C →ₗ[ℂ] rf2_smoothForms C 0 1 :=
  (rf2_tangentToCoeff C).comp
    ((RiemannRochAna_dbarLinear (E := ℂ) (C := C)).codRestrict (b4c_Smooth01 ℂ C)
      (fun u ↦ b4c_dbar_mem u))

set_option maxHeartbeats 400000 in
theorem rf2_dbar00Linear_val (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (u : b4c_SmoothFun ℂ C) :
    (rf2_dbar00Linear C u).val = rf2_dbar00 C u := by
  funext x z
  exact rf2_dbar_chart C u x z

set_option maxHeartbeats 400000 in
theorem rf2_dbar00_image_span (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] :
    (Submodule.span ℂ (rf2_dbar00 C '' (b4c_SmoothFun ℂ C : Set (C → ℂ))) :
      Set (rf2_Coeff C)) = rf2_dbar00 C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)) := by
  let L := (rf2_smoothForms C 0 1).subtype.comp (rf2_dbar00Linear C)
  have he : rf2_dbar00 C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)) = (L.range : Set _) := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rf2_dbar00Linear_val C ⟨u, hu⟩⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.property, (rf2_dbar00Linear_val C u).symm⟩
  rw [he, Submodule.span_eq]

set_option maxHeartbeats 400000 in
theorem rf2_dolbeault01_compare_aux (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] :
    Nonempty (((rf2_smoothForms C 0 1) ⧸ rf2_boundaries01 C) ≃ₗ[ℂ]
      b4c_Dolbeault01 ℂ C) := by
  let e := rf2_smooth01Equiv C
  let Q : Submodule ℂ (b4c_Smooth01 ℂ C) :=
    (Submodule.span ℂ (b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)))).comap
      (b4c_Smooth01 ℂ C).subtype
  have hmem (f : rf2_smoothForms C 0 1) :
      f ∈ rf2_boundaries01 C ↔ e f ∈ Q := by
    change f.val ∈ Submodule.span ℂ (rf2_dbar00 C '' (b4c_SmoothFun ℂ C : Set (C → ℂ))) ↔
      (e f).val ∈ Submodule.span ℂ (b4c_dbar ℂ C '' (b4c_SmoothFun ℂ C : Set (C → ℂ)))
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, rf2_dbar00_image_span C,
      b4c_dbar_image_eq (E := ℂ) (C := C) (Module.finrank_self ℂ)]
    constructor
    · rintro ⟨u, hu, he⟩
      refine ⟨u, hu, ?_⟩
      have hf : rf2_dbar00Linear C ⟨u, hu⟩ = f :=
        Subtype.ext ((rf2_dbar00Linear_val C ⟨u, hu⟩).trans he)
      rw [← hf]
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨b4c_dbar ℂ C u, b4c_dbar_mem ⟨u, hu⟩⟩)).symm
    · rintro ⟨u, hu, he⟩
      refine ⟨u, hu, ?_⟩
      have hf : (e f) = ⟨b4c_dbar ℂ C u, b4c_dbar_mem ⟨u, hu⟩⟩ := Subtype.ext he.symm
      have hi := congrArg (fun θ ↦ (e.symm θ).val) hf
      rw [e.symm_apply_apply] at hi
      exact (rf2_dbar00Linear_val C ⟨u, hu⟩).symm.trans hi.symm
  have hmap : (rf2_boundaries01 C).map e.toLinearMap = Q := by
    ext θ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hmem f).mp hf
    · intro hθ
      exact ⟨e.symm θ, (hmem _).mpr (by simpa only [e.apply_symm_apply] using hθ),
        e.apply_symm_apply θ⟩
  exact ⟨Submodule.Quotient.equiv (rf2_boundaries01 C) Q e hmap⟩

set_option maxHeartbeats 400000 in
theorem rf2_cutoff (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball 0 R ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, χ z = 1) := by
  let b : ContDiffBump (0 : ℂ) := ⟨r, (r + R) / 2, hr, by linarith⟩
  refine ⟨fun z ↦ (b z : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff, ?_, ?_, ?_⟩
  · exact b.hasCompactSupport.comp_left (g := fun t : ℝ ↦ (t : ℂ)) Complex.ofReal_zero
  · have hs : tsupport (fun z ↦ (b z : ℂ)) ⊆ tsupport b :=
      tsupport_comp_subset (g := fun t : ℝ ↦ (t : ℂ)) (by simp) b
    exact hs.trans (by rw [b.tsupport_eq]; exact Metric.closedBall_subset_ball (by change (r + R) / 2 < R; linarith))
  · intro z hz
    change (b z : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    exact Complex.ofReal_one

set_option maxHeartbeats 400000 in
theorem rf2_cutoff_extend (a χ : ℂ → ℂ) (R : ℝ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 R)) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Metric.ball 0 R) :
    ContDiff ℝ ∞ (fun z ↦ if z ∈ Metric.ball (0 : ℂ) R then -(χ z * a z) else 0) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) R
  · apply ((hχ.contDiffAt.mul ((ha z hz).contDiffAt
        (Metric.isOpen_ball.mem_nhds hz))).neg).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact if_pos hw
  · have hz' : z ∉ tsupport χ := fun h ↦ hz (hs h)
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ ↦ (0 : ℂ)) z).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz'] with w hw
    have hw' := image_eq_zero_of_notMem_tsupport hw
    simp only [hw', zero_mul, neg_zero, ite_self]

set_option maxHeartbeats 400000 in
theorem rf2_local_cauchy_aux (a : ℂ → ℂ) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 R)) :
    ∃ χ ψ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧
      HasCompactSupport χ ∧ HasCompactSupport ψ ∧
      tsupport χ ⊆ Metric.ball 0 R ∧ tsupport ψ ⊆ Metric.ball 0 ((r + R) / 2) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ((r + R) / 2), χ z = 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ψ z = 1) ∧
      let v := fun z ↦ ψ z * cauchyTransform
        (fun ζ ↦ if ζ ∈ Metric.ball (0 : ℂ) R then -(χ ζ * a ζ) else 0) z
      ContDiff ℝ ∞ v ∧ tsupport v ⊆ Metric.ball 0 R ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, -wirtingerDbar v z = a z := by
  obtain ⟨χ, hχ, hcχ, hsχ, hoχ⟩ := rf2_cutoff ((r + R) / 2) R (by linarith) (by linarith)
  obtain ⟨ψ, hψ, hcψ, hsψ, hoψ⟩ := rf2_cutoff r ((r + R) / 2) hr (by linarith)
  let g : ℂ → ℂ := fun ζ ↦ if ζ ∈ Metric.ball (0 : ℂ) R then -(χ ζ * a ζ) else 0
  have hg : ContDiff ℝ ∞ g := rf2_cutoff_extend a χ R ha hχ hsχ
  have hsg : Function.support g ⊆ Function.support χ := by
    intro z hz
    by_contra hzχ
    have hzχ' : χ z = 0 := by simpa only [Function.mem_support, not_not] using hzχ
    exact hz (by simp only [g, hzχ', zero_mul, neg_zero, ite_self])
  have hcg : HasCompactSupport g := hcχ.mono hsg
  refine ⟨χ, ψ, hχ, hψ, hcχ, hcψ, hsχ, hsψ, hoχ, hoψ, ?_⟩
  refine ⟨hψ.mul (spec_contDiff_cauchyTransform hg hcg), ?_, ?_⟩
  · exact tsupport_mul_subset_left.trans (hsψ.trans (Metric.ball_subset_ball (by linarith)))
  · intro z hz
    have he : (fun z ↦ ψ z * cauchyTransform g z) =ᶠ[𝓝 z] cauchyTransform g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      rw [hoψ w hw, one_mul]
    unfold wirtingerDbar
    rw [he.fderiv_eq]
    change -wirtingerDbar (cauchyTransform g) z = a z
    rw [spec_wirtingerDbar_cauchyTransform (hg.of_le (by simp)) hcg]
    have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hrR.le hz
    have hzM : z ∈ Metric.ball (0 : ℂ) ((r + R) / 2) :=
      Metric.ball_subset_ball (by linarith) hz
    simp only [g, if_pos hzR, hoχ z hzM, one_mul, neg_neg]

set_option maxHeartbeats 400000 in
theorem rf2_smoothForms_star (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {p q : ℕ} (f : rf2_smoothForms C p q) :
    (fun x z ↦ star (f.val x z)) ∈ rf2_smoothForms C q p := by
  constructor
  · intro x
    obtain ⟨g, hg, he⟩ := f.property.1 x
    refine ⟨fun z ↦ star (g z), Complex.conjCLE.contDiff.comp_contDiffOn hg, ?_⟩
    intro z
    exact congrArg star (he z)
  · intro x y z w h
    dsimp only
    rw [f.property.2 x y z w h]
    simp only [star_mul, star_pow, star_star]
    ring

set_option maxHeartbeats 400000 in
theorem rf2_smoothForms_mul (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {p q r s : ℕ}
    (f : rf2_smoothForms C p q) (g : rf2_smoothForms C r s) :
    (fun x z ↦ f.val x z * g.val x z) ∈ rf2_smoothForms C (p + r) (q + s) := by
  constructor
  · intro x
    obtain ⟨a, ha, he⟩ := f.property.1 x
    obtain ⟨b, hb, hf⟩ := g.property.1 x
    refine ⟨fun z ↦ a z * b z, ha.mul hb, ?_⟩
    intro z
    dsimp only
    rw [he z, hf z]
  · intro x y z w h
    dsimp only
    rw [f.property.2 x y z w h, g.property.2 x y z w h]
    simp only [pow_add]
    ring

set_option maxHeartbeats 400000 in
def rf2_scalarCoeffs (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (u : b4c_SmoothFun ℂ C) : rf2_smoothForms C 0 0 := by
  refine ⟨fun x z ↦ u.val ((chartAt ℂ x).symm z), ?_⟩
  constructor
  · intro x
    refine ⟨u.val ∘ (chartAt ℂ x).symm, ?_, fun _ ↦ rfl⟩
    exact (u.property.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x))).contDiffOn
  · intro x y z w h
    dsimp only
    simp only [h, pow_zero, mul_one]

set_option maxHeartbeats 400000 in
def rf2_chartSmoothScalar (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] (x : C) (g : ℂ → ℂ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ (chartAt ℂ x).target) : b4c_SmoothFun ℂ C := by
  let f : C → ℂ := fun p ↦ if p ∈ (chartAt ℂ x).source then g (chartAt ℂ x p) else 0
  let S : Set C := (chartAt ℂ x).symm '' tsupport g
  have hSc : IsCompact S := hc.isCompact.image_of_continuousOn
    ((chartAt ℂ x).continuousOn_symm.mono hs)
  have hfs : Function.support f ⊆ S := by
    intro p hp
    by_cases hx : p ∈ (chartAt ℂ x).source
    · have hg' : g (chartAt ℂ x p) ≠ 0 := by simpa only [Function.mem_support, f, if_pos hx] using hp
      exact ⟨chartAt ℂ x p, subset_tsupport g hg', (chartAt ℂ x).left_inv hx⟩
    · exact False.elim (hp (by simp only [f, if_neg hx]))
  refine ⟨f, ?_⟩
  intro p
  by_cases hx : p ∈ (chartAt ℂ x).source
  · have hchart := (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_source.mem_nhds hx)
    apply (hg.contDiffAt.contMDiffAt.comp p hchart).congr_of_eventuallyEq
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hx] with q hq
    exact if_pos hq
  · have hp : p ∉ S := by
      rintro ⟨u, hu, rfl⟩
      exact hx ((chartAt ℂ x).map_target (hs hu))
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hp] with q hq
    by_contra hn
    exact hq (hfs hn)

set_option maxHeartbeats 400000 in
theorem rf2_local_primitive (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] (x : C)
    (U : Set C) (hU : IsOpen U) (hx : x ∈ U) (τ : rf2_smoothForms C 1 1) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (chartAt ℂ x x) r ⊆
      (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U ∧
      ∃ v : rf2_smoothForms C 1 0,
        (∀ y (z : (chartAt ℂ y).target), (chartAt ℂ y).symm z ∉ U → v.val y z = 0) ∧
        ∀ z : (chartAt ℂ x).target, (z : ℂ) ∈ Metric.ball (chartAt ℂ x x) r →
          τ.val x z = rf2_dbar10 C v.val x z := by
  let c : ℂ := chartAt ℂ x x
  have hV : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm hU
  have hcV : c ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U := by
    refine ⟨mem_chart_target ℂ x, ?_⟩
    change (chartAt ℂ x).symm (chartAt ℂ x x) ∈ U
    rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hV c hcV
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  obtain ⟨g, hg, he⟩ := τ.property.1 x
  let a : ℂ → ℂ := fun z ↦ g (z + c)
  have ha : ContDiffOn ℝ ∞ a (Metric.ball 0 R) := by
    apply hg.comp (contDiffOn_id.add contDiffOn_const)
    intro z hz
    exact (hball (by simpa only [Function.id_def, Pi.add_apply, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right,
      sub_zero] using hz)).1
  obtain ⟨χ, ψ, hχ, hψ, hcχ, hcψ, hsχ, hsψ, hoχ, hoψ, hv0, hs0, hsolve⟩ :=
    rf2_local_cauchy_aux a r R hr hrR ha
  let v0 : ℂ → ℂ := fun z ↦ ψ z * cauchyTransform
    (fun ζ ↦ if ζ ∈ Metric.ball (0 : ℂ) R then -(χ ζ * a ζ) else 0) z
  change ContDiff ℝ ∞ v0 at hv0
  change tsupport v0 ⊆ Metric.ball 0 R at hs0
  have hshift (k : ℂ → ℂ) (hk : tsupport k ⊆ Metric.ball 0 R) :
      tsupport (fun u ↦ k (u - c)) ⊆ Metric.ball c R := by
    apply (tsupport_comp_subset_preimage k (continuous_id.sub continuous_const)).trans
    intro u hu
    simpa only [Function.id_def, Pi.sub_apply, Metric.mem_ball, dist_eq_norm, sub_zero] using hk hu
  let V : ℂ → ℂ := fun u ↦ v0 (u - c)
  have hVd : ContDiff ℝ ∞ V := hv0.comp (contDiff_id.sub contDiff_const)
  have hVs : tsupport V ⊆ Metric.ball c R := hshift v0 hs0
  have hVc : HasCompactSupport V := (isCompact_closedBall c R).of_isClosed_subset
    (isClosed_tsupport V) (hVs.trans Metric.ball_subset_closedBall)
  let B : ℂ → ℂ := fun u ↦ χ (u - c) * u
  have hBd : ContDiff ℝ ∞ B := (hχ.comp (contDiff_id.sub contDiff_const)).mul contDiff_id
  have hBs : tsupport B ⊆ Metric.ball c R := tsupport_mul_subset_left.trans (hshift χ hsχ)
  have hBc : HasCompactSupport B := (isCompact_closedBall c R).of_isClosed_subset
    (isClosed_tsupport B) (hBs.trans Metric.ball_subset_closedBall)
  let f := rf2_chartSmoothScalar C x V hVd hVc (hVs.trans (hball.trans inter_subset_left))
  let h := rf2_chartSmoothScalar C x B hBd hBc (hBs.trans (hball.trans inter_subset_left))
  let hb : b4c_SmoothFun ℂ C :=
    ⟨fun p ↦ star (h.val p), Complex.conjCLE.contDiff.contMDiff.comp h.property⟩
  let φ : rf2_smoothForms C 1 0 :=
    ⟨fun y z ↦ star ((rf2_dbar00Linear C hb).val y z),
      rf2_smoothForms_star C (rf2_dbar00Linear C hb)⟩
  let v : rf2_smoothForms C 1 0 :=
    ⟨fun y z ↦ (rf2_scalarCoeffs C f).val y z * φ.val y z,
      rf2_smoothForms_mul C (rf2_scalarCoeffs C f) φ⟩
  have hrball : Metric.ball c r ⊆ Metric.ball c R := Metric.ball_subset_ball hrR.le
  have hval : ∀ u (hu : u ∈ Metric.ball c r), v.val x ⟨u, (hball (hrball hu)).1⟩ = V u := by
    intro u hu
    have huT := (hball (hrball hu)).1
    have hh : h.val ∘ (chartAt ℂ x).symm =ᶠ[𝓝 u] (id : ℂ → ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
      have hwT := (hball (hrball hw)).1
      change (if (chartAt ℂ x).symm w ∈ (chartAt ℂ x).source then
        B (chartAt ℂ x ((chartAt ℂ x).symm w)) else 0) = w
      rw [if_pos ((chartAt ℂ x).map_target hwT), (chartAt ℂ x).right_inv hwT]
      have hw0 : w - c ∈ Metric.ball (0 : ℂ) ((r + R) / 2) := by
        exact Metric.ball_subset_ball (show r ≤ (r + R) / 2 by linarith)
          (show w - c ∈ Metric.ball (0 : ℂ) r from by
            simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hw)
      change χ (w - c) * w = w
      rw [hoχ (w - c) hw0, one_mul]
    have hhb : hb.val ∘ (chartAt ℂ x).symm =ᶠ[𝓝 u] (starRingEnd ℂ : ℂ → ℂ) := by
      filter_upwards [hh] with w hw
      exact congrArg star hw
    have hdb : wirtingerDbar (hb.val ∘ (chartAt ℂ x).symm) u = 1 := by
      unfold wirtingerDbar
      rw [hhb.fderiv_eq]
      rw [show fderiv ℝ (starRingEnd ℂ) u = (Complex.conjCLE : ℂ →L[ℝ] ℂ) from Complex.conjCLE.fderiv]
      norm_num [antiLinearPart_apply, Complex.conjCLE_apply, Complex.I_mul_I]
    have hφ : φ.val x ⟨u, huT⟩ = 1 := by
      change star ((rf2_dbar00Linear C hb).val x ⟨u, huT⟩) = 1
      rw [rf2_dbar00Linear_val]
      change star (wirtingerDbar (hb.val ∘ (chartAt ℂ x).symm) u) = 1
      rw [hdb, star_one]
    change f.val ((chartAt ℂ x).symm u) * φ.val x ⟨u, huT⟩ = V u
    rw [hφ, mul_one]
    change (if (chartAt ℂ x).symm u ∈ (chartAt ℂ x).source then
      V (chartAt ℂ x ((chartAt ℂ x).symm u)) else 0) = V u
    rw [if_pos ((chartAt ℂ x).map_target huT), (chartAt ℂ x).right_inv huT]
  refine ⟨r, hr, hrball.trans hball, v, ?_, ?_⟩
  · intro y z hz
    change f.val ((chartAt ℂ y).symm z) * φ.val y z = 0
    have hf0 : f.val ((chartAt ℂ y).symm z) = 0 := by
      set p := (chartAt ℂ y).symm z
      change (if p ∈ (chartAt ℂ x).source then V (chartAt ℂ x p) else 0) = 0
      split_ifs with hp
      · by_contra hn
        have hpV := hVs (subset_tsupport V hn)
        have hpU := (hball hpV).2
        change (chartAt ℂ x).symm (chartAt ℂ x p) ∈ U at hpU
        rw [(chartAt ℂ x).left_inv hp] at hpU
        exact hz hpU
      · rfl
    rw [hf0, zero_mul]
  · intro z hz
    have hE : rf2_extend C v.val x =ᶠ[𝓝 (z : ℂ)] V := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
      change (if h : u ∈ (chartAt ℂ x).target then v.val x ⟨u, h⟩ else 0) = V u
      rw [dite_eq_left ((hball (hrball hu)).1)]
      exact hval u hu
    have hd : wirtingerDbar (rf2_extend C v.val x) z = wirtingerDbar V z :=
      congrArg (fun L : ℂ →L[ℝ] ℂ ↦ antiLinearPart L 1) hE.fderiv_eq
    have hDV : wirtingerDbar V z = wirtingerDbar v0 ((z : ℂ) - c) := by
      change wirtingerDbar (v0 ∘ (fun u : ℂ ↦ u - c)) (z : ℂ) = _
      have ht : DifferentiableAt ℂ (fun u : ℂ ↦ u - c) (z : ℂ) :=
        differentiableAt_id.sub_const c
      rw [rf2_wirtingerDbar_comp (g := v0) (t := fun u : ℂ ↦ u - c)
        (z := (z : ℂ)) (hv0.differentiable (by simp)).differentiableAt ht]
      simp only [deriv_sub_const, deriv_id'', star_one, one_mul]
    change τ.val x z = -wirtingerDbar (rf2_extend C v.val x) z
    rw [he z, hd, hDV]
    have hz0 : (z : ℂ) - c ∈ Metric.ball (0 : ℂ) r := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
    simpa only [a, sub_add_cancel] using (hsolve ((z : ℂ) - c) hz0).symm

set_option maxHeartbeats 400000 in
theorem rf2_dbar10_sum (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {ι : Type*} (s : Finset ι)
    (v : ι → rf2_smoothForms C 1 0) :
    rf2_dbar10 C (∑ i ∈ s, v i).val = ∑ i ∈ s, rf2_dbar10 C (v i).val := by
  have hcoe : (∑ i ∈ s, v i).val = ∑ i ∈ s, (v i).val :=
    map_sum (rf2_smoothForms C 1 0).subtype v s
  rw [hcoe]
  funext x z
  have he : rf2_extend C (∑ i ∈ s, (v i).val) x =
      fun u ↦ ∑ i ∈ s, rf2_extend C (v i).val x u := by
    funext u
    by_cases hu : u ∈ (chartAt ℂ x).target
    · simp only [rf2_extend, dite_eq_left hu, Finset.sum_apply]
    · simp only [rf2_extend, dite_eq_right hu, Finset.sum_const_zero]
  have hd (i : ι) (_ : i ∈ s) : DifferentiableAt ℝ (rf2_extend C (v i).val x) z := by
    obtain ⟨g, hg, hv⟩ := (v i).property.1 x
    apply (((hg z z.property).contDiffAt
      ((chartAt ℂ x).open_target.mem_nhds z.property)).differentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds z.property] with u hu
    simp only [rf2_extend, dite_eq_left hu]
    exact hv ⟨u, hu⟩
  change -antiLinearPart (fderiv ℝ (rf2_extend C (∑ i ∈ s, (v i).val) x) z) 1 = _
  rw [he, fderiv_fun_sum hd]
  simp only [map_sum, ContinuousLinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_neg_distrib, rf2_dbar10, wirtingerDbar]

set_option maxHeartbeats 400000 in
theorem rf2_dbar10_zero_on (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (U : Set C) (hU : IsOpen U) (f : rf2_Coeff C)
    (hf : ∀ x (z : (chartAt ℂ x).target), (chartAt ℂ x).symm z ∈ U → f x z = 0)
    (x : C) (z : (chartAt ℂ x).target) (hz : (chartAt ℂ x).symm z ∈ U) :
    rf2_dbar10 C f x z = 0 := by
  have he : rf2_extend C f x =ᶠ[𝓝 (z : ℂ)] 0 := by
    filter_upwards [((chartAt ℂ x).isOpen_inter_preimage_symm hU).mem_nhds
      (show (z : ℂ) ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U from
        ⟨z.property, hz⟩)] with u hu
    change (if h : u ∈ (chartAt ℂ x).target then f x ⟨u, h⟩ else 0) = 0
    rw [dite_eq_left hu.1]
    exact hf x ⟨u, hu.1⟩ hu.2
  change -antiLinearPart (fderiv ℝ (rf2_extend C f x) z) 1 = 0
  rw [he.fderiv_eq]
  simp only [fderiv_zero, Pi.zero_apply, map_zero, ContinuousLinearMap.zero_apply, neg_zero]

set_option maxHeartbeats 400000 in
theorem rf2_dbar11_localize_aux (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C] (Z : Finset C) (τ : rf2_smoothForms C 1 1) :
    ∃ (N : Set C) (v : rf2_smoothForms C 1 0), IsOpen N ∧ (↑Z : Set C) ⊆ N ∧
      ∀ x (z : (chartAt ℂ x).target), (chartAt ℂ x).symm z ∈ N →
        τ.val x z - rf2_dbar10 C v.val x z = 0 := by
  obtain ⟨U, hU, hdisj⟩ := (Z.finite_toSet).t2_separation
  have hlocal (x : C) := rf2_local_primitive C x (U x) (hU x).2 (hU x).1 τ
  choose r hr hrt v hv0 hveq using hlocal
  let V : rf2_smoothForms C 1 0 := ∑ i ∈ Z, v i
  let D : rf2_smoothForms C 1 1 := ⟨rf2_dbar10 C V.val, rf2_dbar10_smooth_aux C V⟩
  let N : Set C := ⋃ i : {x // x ∈ Z}, (chartAt ℂ i.val).source ∩
    (chartAt ℂ i.val) ⁻¹' Metric.ball (chartAt ℂ i.val i.val) (r i.val)
  refine ⟨N, V, isOpen_iUnion (fun i ↦ (chartAt ℂ i.val).isOpen_inter_preimage Metric.isOpen_ball), ?_, ?_⟩
  · intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, mem_chart_source ℂ x, ?_⟩
    exact Metric.mem_ball_self (hr x)
  · intro y z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    let w : (chartAt ℂ i.val).target := ⟨chartAt ℂ i.val ((chartAt ℂ y).symm z),
      (chartAt ℂ i.val).map_source hi.1⟩
    have hpt : (chartAt ℂ y).symm z = (chartAt ℂ i.val).symm w :=
      ((chartAt ℂ i.val).left_inv hi.1).symm
    have hpU : (chartAt ℂ i.val).symm w ∈ U i.val := (hrt i.val hi.2).2
    have hsum := congrArg (fun f : rf2_Coeff C ↦ f i.val w) (rf2_dbar10_sum C Z v)
    simp only [Finset.sum_apply] at hsum
    have hself : rf2_dbar10 C V.val i.val w = rf2_dbar10 C (v i.val).val i.val w := by
      rw [hsum]
      apply Finset.sum_eq_single i.val
      · intro j hj hji
        apply rf2_dbar10_zero_on C (U i.val) (hU i.val).2 (v j).val _ i.val w hpU
        intro a b hp
        apply hv0 j a b
        intro hpj
        exact Set.disjoint_left.mp (hdisj i.property hj (Ne.symm hji)) hp hpj
      · exact fun h ↦ False.elim (h i.property)
    have hτ := τ.property.2 y i.val z w hpt
    have hD := D.property.2 y i.val z w hpt
    have he : D.val i.val w = τ.val i.val w := hself.trans (hveq i.val w hi.2).symm
    rw [he] at hD
    exact sub_eq_zero.mpr (hτ.trans hD.symm)

set_option maxHeartbeats 400000 in
theorem rf2_normalized_unit_at (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [ConnectedSpace C]
    (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w x) 0 ≠ ⊤)
    (x : C) (hx : b4c_ordForm (hE := Module.finrank_self ℂ) w x = 0) :
    AnalyticAt ℂ (HurwitzPrymRR_loc (Module.finrank_self ℂ)
      (b4c_residue_normalizedForm (Module.finrank_self ℂ) w) x) 0 ∧
      HurwitzPrymRR_loc (Module.finrank_self ℂ)
        (b4c_residue_normalizedForm (Module.finrank_self ℂ) w) x 0 ≠ 0 := by
  have hfin := b4c_meroForm_order_ne_top (Module.finrank_self ℂ) w hgw x
  rw [b4c_ordForm, WithTop.untop₀_eq_zero] at hx
  have ho := hx.resolve_right hfin
  refine ⟨b4c_residue_normalizedForm_analytic (Module.finrank_self ℂ) w x (by rw [ho]), ?_⟩
  rw [(b4c_residue_normalizedForm_loc (Module.finrank_self ℂ) w x).eq_of_nhds]
  exact ((w.property.2 x).meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero).mp ho

set_option maxHeartbeats 400000 in
theorem rf2_inverse_chart_vector (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (x : C) (z : (chartAt ℂ x).target) (v : ℂ) :
    (⟨(chartAt ℂ x).symm z,
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x).symm z v⟩ :
      TangentBundle 𝓘(ℂ, ℂ) C) = b3Forms_chartVec x v z := by
  have h := tangentMap_chart_symm (I := 𝓘(ℂ, ℂ))
    (p := (⟨x, (0 : ℂ)⟩ : TangentBundle 𝓘(ℂ, ℂ) C))
    (q := (⟨(z : ℂ), v⟩ : TangentBundle 𝓘(ℂ, ℂ) ℂ)) z.property
  exact h.trans (rf2_tangentChart_symm C ⟨x, (0 : ℂ)⟩ ((z : ℂ), v) z.property)

set_option maxHeartbeats 400000 in
theorem rf2_linear_chart_transition (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (hθ : HurwitzPrymRR_IsLinear θ) (x y : C) (z : (chartAt ℂ x).target)
    (w : (chartAt ℂ y).target)
    (hzw : (chartAt ℂ x).symm z = (chartAt ℂ y).symm w) :
    θ (b3Forms_chartVec x (1 : ℂ) z) = θ (b3Forms_chartVec y (1 : ℂ) w) *
      deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z := by
  rw [rf2_chartVec_transition C x y z w hzw]
  let a := deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) (z : ℂ)
  have hz : θ ⟨(chartAt ℂ y).symm w, (0 : ℂ)⟩ = 0 := by
    rw [b4c_residue_linear_value (Module.finrank_self ℂ) θ hθ]
    simp only [map_zero, mul_zero]
  have hh := hθ ((chartAt ℂ y).symm w) a ((b3Forms_chartVec y (1 : ℂ) w).2) 0
  simp only [add_zero, hz, add_zero] at hh
  simp only [b3Forms_chartVec, fderiv_eq_smul_deriv, one_smul] at hh ⊢
  change θ ⟨(chartAt ℂ y).symm w,
    a * deriv (b3Forms_tr (E := ℂ) y ((chartAt ℂ y).symm w)) (w : ℂ)⟩ = _ at hh
  change θ ⟨(chartAt ℂ y).symm w,
    a * deriv (b3Forms_tr (E := ℂ) y ((chartAt ℂ y).symm w)) (w : ℂ)⟩ = _
  exact hh.trans (mul_comm _ _)

set_option maxHeartbeats 400000 in
theorem rf2_linear_chart_coefficient (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (θ : TangentBundle 𝓘(ℂ, ℂ) C → ℂ)
    (hθ : HurwitzPrymRR_IsLinear θ) (x : C) (z : (chartAt ℂ x).target) :
    θ (b3Forms_chartVec x (1 : ℂ) z) =
      HurwitzPrymRR_loc (Module.finrank_self ℂ) θ x
        ((b4cov_lineEquiv (Module.finrank_self ℂ)).symm ((z : ℂ) - chartAt ℂ x x)) *
          (b4cov_lineEquiv (Module.finrank_self ℂ)).symm 1 := by
  apply Complex.ext
  · have h := b4c_residue_loc_realForm_coefficient (Module.finrank_self ℂ) θ hθ
      Complex.reCLM z.property (1 : ℂ)
    rwa [b4c_residue_loc_realForm_apply (Module.finrank_self ℂ) θ hθ
      Complex.reCLM z.property (1 : ℂ)] at h
  · have h := b4c_residue_loc_realForm_coefficient (Module.finrank_self ℂ) θ hθ
      Complex.imCLM z.property (1 : ℂ)
    rwa [b4c_residue_loc_realForm_apply (Module.finrank_self ℂ) θ hθ
      Complex.imCLM z.property (1 : ℂ)] at h

set_option maxHeartbeats 400000 in
theorem rf2_chart_transition_deriv_ne_zero (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] (x y : C) (z : (chartAt ℂ x).target)
    (hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source) :
    deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z ≠ 0 := by
  have h := b3Forms_fderiv_tr_comp_complex (x := x) (y := y) (z := x)
    ⟨z.property, hy⟩ ((chartAt ℂ x).map_target z.property)
  rw [(b3Forms_tr_self_eventuallyEq z.property).fderiv_eq, fderiv_id] at h
  have hh := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) h
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    fderiv_eq_deriv_mul, mul_one] at hh
  change deriv (b3Forms_tr (E := ℂ) x y) (z : ℂ) ≠ 0
  intro hd
  rw [hd, mul_zero] at hh
  exact one_ne_zero hh

set_option maxHeartbeats 400000 in
theorem rf2_meroCoeff_regular (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [ConnectedSpace C]
    (w : b4c_MeroForm ℂ C (Module.finrank_self ℂ))
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc (Module.finrank_self ℂ) w x) 0 ≠ ⊤)
    (x : C) (z : (chartAt ℂ x).target)
    (hz : b4c_ordForm (hE := Module.finrank_self ℂ) w ((chartAt ℂ x).symm z) = 0) :
    AnalyticAt ℂ (rf2_extend C (rf2_meroCoeff C w) x) z ∧ rf2_meroCoeff C w x z ≠ 0 := by
  let p : C := (chartAt ℂ x).symm z
  let θ := b4c_residue_normalizedForm (Module.finrank_self ℂ) w
  have hθ : HurwitzPrymRR_IsLinear θ := b4c_residue_normalizedForm_linear _ w
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  let H := HurwitzPrymRR_loc (Module.finrank_self ℂ) θ p
  let t : ℂ → ℂ := chartAt ℂ p ∘ (chartAt ℂ x).symm
  have ht : AnalyticAt ℂ t z :=
    rf2_chart_transition_analytic C x p z z.property (mem_chart_source ℂ p)
  have hunit := rf2_normalized_unit_at C w hgw p hz
  have harg : AnalyticAt ℂ (fun u ↦ L.symm (t u - chartAt ℂ p p)) z :=
    (L.symm.toContinuousLinearMap.analyticAt _).comp (ht.sub analyticAt_const)
  have harg0 : L.symm (t z - chartAt ℂ p p) = 0 := by
    simp only [t, Function.comp_apply, ← show (chartAt ℂ x).symm z = p from rfl,
      sub_self, map_zero]
  have hH : AnalyticAt ℂ H (L.symm (t z - chartAt ℂ p p)) := by
    rw [harg0]
    exact hunit.1
  let G : ℂ → ℂ := fun u ↦ H (L.symm (t u - chartAt ℂ p p)) * L.symm 1 * deriv t u
  have hG : AnalyticAt ℂ G z := ((hH.comp (f := fun u : ℂ ↦ L.symm (t u - chartAt ℂ p p)) harg).mul
    analyticAt_const).mul ht.deriv
  have he : rf2_extend C (rf2_meroCoeff C w) x =ᶠ[𝓝 (z : ℂ)] G := by
    filter_upwards [(b3Forms_isOpen_trDom x p).mem_nhds
      (b3Forms_mem_trDom_self z.property)] with u hu
    have htu : t u ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hu.2
    have hp : (chartAt ℂ x).symm u = (chartAt ℂ p).symm (t u) :=
      ((chartAt ℂ p).left_inv hu.2).symm
    change (if h : u ∈ (chartAt ℂ x).target then
      rf2_meroCoeff C w x ⟨u, h⟩ else 0) = G u
    rw [dite_eq_left hu.1]
    change θ ⟨(chartAt ℂ x).symm u,
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x).symm u (1 : ℂ)⟩ = G u
    rw [rf2_inverse_chart_vector C x ⟨u, hu.1⟩ (1 : ℂ),
      rf2_linear_chart_transition C θ hθ x p ⟨u, hu.1⟩ ⟨t u, htu⟩ hp,
      rf2_linear_chart_coefficient C θ hθ p ⟨t u, htu⟩]
  have hL : L.symm 1 ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (L.symm.injective (h.trans (map_zero _).symm))
  have hn : G z ≠ 0 := by
    dsimp only [G]
    rw [harg0]
    exact mul_ne_zero (mul_ne_zero hunit.2 hL)
      (rf2_chart_transition_deriv_ne_zero C x p z (mem_chart_source ℂ p))
  refine ⟨hG.congr he.symm, ?_⟩
  have hv := he.eq_of_nhds
  simp only [rf2_extend, dite_eq_left z.property] at hv
  rw [hv]
  exact hn

end HodgeLean.Foundations.Program
