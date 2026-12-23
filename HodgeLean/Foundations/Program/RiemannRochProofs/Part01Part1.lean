module

public import HodgeLean.Foundations.Program.RiemannRochDefs
public import HodgeLean.Foundations.DolbeaultCurve2
public import HodgeLean.Foundations.Program.CurveJacobianRestHodge
public import HodgeLean.Foundations.Program.CurveJacobianFormsFinite
public import HodgeLean.Foundations.Program.CurveJacobianFormsHol
public import HodgeLean.Foundations.Program.CurveJacobianRestChart
public import Mathlib.Geometry.Manifold.BumpFunction
public import HodgeLean.Ported.TauCeti.TauCeti.Analysis.Contour.Residue.Theorem
public import HodgeLean.Foundations.Program.CurveJacobianRestTransverse
public import HodgeLean.Ported.TauCeti.TauCeti.Analysis.Contour.Residue.Quotient
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import HodgeLean.Foundations.Program.HurwitzPrymRRBridge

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

/-- RiemannRochAna: the real differential of a holomorphic function is complex linear. -/
theorem RiemannRochAna_real_derivative_smul (u : C → ℂ)
    (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u) (x : C) (a : ℂ) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x (a • v) =
      a * (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x v) := by
  have h := (b3A_mdifferentiableAt_real (hu.mdifferentiable (by simp) x)).2
  rw [h, h]
  exact (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) u x).map_smul a v

set_option backward.isDefEq.respectTransparency false in
/-- RiemannRochAna: differentiation is additive on smooth functions. -/
theorem RiemannRochAna_dbar_add (u v : b4c_SmoothFun E C) :
    b4c_dbar E C (u + v) = b4c_dbar E C u + b4c_dbar E C v := by
  funext p
  have hu := u.property.mdifferentiable (by simp) p.1
  have hv := v.property.mdifferentiable (by simp) p.1
  let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (u : C → ℂ) p.1
  let dv : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (v : C → ℂ) p.1
  have hd : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ((u : C → ℂ) + (v : C → ℂ)) p.1 : E →L[ℝ] ℂ) =
      du + dv := mfderiv_add hu hv
  change b4c_dbar E C ((u : C → ℂ) + (v : C → ℂ)) p = _
  unfold b4c_dbar
  rw [hd]
  change ((du + dv) (show E from p.2) + Complex.I * (du + dv) (Complex.I • (show E from p.2))) / 2 =
    (du (show E from p.2) + Complex.I * du (Complex.I • (show E from p.2))) / 2 +
    (dv (show E from p.2) + Complex.I * dv (Complex.I • (show E from p.2))) / 2
  dsimp only [TangentSpace] at *
  simp only [ContinuousLinearMap.add_apply]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- RiemannRochAna: differentiation commutes with constant complex scalars. -/
theorem RiemannRochAna_dbar_smul (a : ℂ) (u : b4c_SmoothFun E C) :
    b4c_dbar E C (a • u) = a • b4c_dbar E C u := by
  funext p
  have hu := u.property.mdifferentiable (by simp) p.1
  have hd := ((hasMFDerivAt_const (I := 𝓘(ℝ, E)) a p.1).mul hu.hasMFDerivAt).mfderiv
  let du : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (u : C → ℂ) p.1
  have hd' : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (a • (u : C → ℂ)) p.1 : E →L[ℝ] ℂ) =
      a • du := by
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ((fun _ ↦ a) * (u : C → ℂ)) p.1 :
      E →L[ℝ] ℂ) = a • du + (u : C → ℂ) p.1 • (0 : E →L[ℝ] ℂ) at hd
    have he : a • (u : C → ℂ) = (fun _ ↦ a) * (u : C → ℂ) := by
      ext x
      exact smul_eq_mul a ((u : C → ℂ) x)
    rw [he]
    have hz : (u : C → ℂ) p.1 • (0 : E →L[ℝ] ℂ) = 0 := by
      ext v
      simp
    rw [hz, add_zero] at hd
    exact hd
  change b4c_dbar E C (a • (u : C → ℂ)) p = _
  unfold b4c_dbar
  rw [hd']
  change ((a • du) (show E from p.2) + Complex.I * (a • du) (Complex.I • (show E from p.2))) / 2 =
    a * ((du (show E from p.2) + Complex.I * du (Complex.I • (show E from p.2))) / 2)
  dsimp only [TangentSpace] at *
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- RiemannRochAna: the complex linear differential operator on smooth functions. -/
def RiemannRochAna_dbarLinear : b4c_SmoothFun E C →ₗ[ℂ]
    (TangentBundle 𝓘(ℂ, E) C → ℂ) where
  toFun u := b4c_dbar E C u
  map_add' := RiemannRochAna_dbar_add
  map_smul' := RiemannRochAna_dbar_smul

section RiemannRochAna

attribute [local instance] b3Forms_isManifold_real

/-- RiemannRochAna: the real tangent atlas agrees smoothly with the complex tangent atlas. -/
theorem RiemannRochAna_realTangent :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun p : TangentBundle 𝓘(ℂ, E) C ↦
        (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) C)) := by
  let : ChartedSpace (E × E) (TangentBundle 𝓘(ℂ, E) C) :=
    inferInstanceAs (ChartedSpace (ModelProd E E) (TangentBundle 𝓘(ℂ, E) C))
  intro p
  have hc := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent ω
      (id : TangentBundle 𝓘(ℂ, E) C → TangentBundle 𝓘(ℂ, E) C) p))
  rw [Bundle.contMDiffAt_totalSpace]
  simp only [ModelWithCorners.tangent, ← modelWithCornersSelf_prod] at hc ⊢
  refine ⟨(b3A_contMDiffWithinAt_real hc.1).of_le (by simp), ?_⟩
  have h := (b3A_contMDiffWithinAt_real hc.2).of_le (show (∞ : WithTop ℕ∞) ≤ ω by simp)
  refine ContMDiffAt.congr_of_eventuallyEq h ?_
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E))).continuousAt.preimage_mem_nhds
    ((chartAt E p.1).open_source.mem_nhds (mem_chart_source E p.1))] with q hq
  simp only [TangentBundle.trivializationAt_apply, id_eq,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    fderivWithin_univ, Function.id_comp, Function.comp_id]
  exact congrArg (fun L : E →L[ℝ] E ↦ L q.2)
    (b3Forms_fderiv_tr_real (x := q.1) (y := p.1)
      (u := chartAt E q.1 q.1) (by
        exact ⟨mem_chart_target E q.1, by simpa using hq⟩))
/-- RiemannRochAna: the conjugate-linear projection of a real differential. -/
theorem RiemannRochAna_antilinear (L : E →L[ℝ] ℂ) (a : ℂ) (v w : E) :
    (L (a • v + w) + Complex.I * L (Complex.I • (a • v + w))) / 2 =
      star a * ((L v + Complex.I * L (Complex.I • v)) / 2) +
        (L w + Complex.I * L (Complex.I • w)) / 2 := by
  have ha (t : E) : L (a • t) = (a.re : ℂ) * L t + (a.im : ℂ) * L (Complex.I • t) := by
    have he : a • t = (a.re : ℂ) • t + (a.im : ℂ) • (Complex.I • t) := by
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    rw [he, map_add, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul,
      Complex.real_smul, Complex.real_smul]
  rw [map_add, smul_add, map_add, smul_comm Complex.I a v, ha, ha,
    smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have hc : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc]
  ring_nf
  simp only [Complex.I_sq]
  ring


/-- RiemannRochAna: multiplication by `i` in tangent fibres is holomorphic. -/
theorem RiemannRochAna_tangentI :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent ω
      (fun p : TangentBundle 𝓘(ℂ, E) C ↦
        (⟨p.1, Complex.I • p.2⟩ : TangentBundle 𝓘(ℂ, E) C)) := by
  intro p
  have hc := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent ω
      (id : TangentBundle 𝓘(ℂ, E) C → TangentBundle 𝓘(ℂ, E) C) p))
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hc.1, ?_⟩
  have hm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun v : E ↦ Complex.I • v) :=
    (Complex.I • ContinuousLinearMap.id ℂ E).contMDiff
  convert hm.contMDiffAt.comp p hc.2 using 1
  funext q
  simp only [TangentBundle.trivializationAt_apply, id_eq]
  exact map_smul _ Complex.I q.2

/-- RiemannRochAna: evaluation of a real smooth differential on complex tangent vectors. -/
theorem RiemannRochAna_smooth_differential (u : b4c_SmoothFun E C) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle 𝓘(ℂ, E) C ↦
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (u : C → ℂ) p.1 : E →L[ℝ] ℂ) p.2) := by
  exact ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp
    (u.property.contMDiff_tangentMap (by simp))).comp RiemannRochAna_realTangent

/-- RiemannRochAna: smoothness of the conjugate-linear differential. -/
theorem RiemannRochAna_dbar_smooth (u : b4c_SmoothFun E C) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℂ) ∞ (b4c_dbar E C u) := by
  let : ChartedSpace (E × E) (TangentBundle 𝓘(ℂ, E) C) :=
    inferInstanceAs (ChartedSpace (ModelProd E E) (TangentBundle 𝓘(ℂ, E) C))
  have hd := RiemannRochAna_smooth_differential u
  have hi : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun p : TangentBundle 𝓘(ℂ, E) C ↦
        (⟨p.1, Complex.I • p.2⟩ : TangentBundle 𝓘(ℂ, E) C)) := by
    have hc := RiemannRochAna_tangentI (E := E) (C := C)
    simp only [ModelWithCorners.tangent, ← modelWithCornersSelf_prod] at hc ⊢
    exact fun p ↦ (b3A_contMDiffWithinAt_real (hc p)).of_le (by simp)
  have hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ Complex.I * z) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.I * z)).contMDiff
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ z / 2) :=
    (contDiff_id.div_const (2 : ℂ) : ContDiff ℝ ∞ (fun z : ℂ ↦ z / 2)).contMDiff
  exact hs.comp (hd.add (hm.comp (hd.comp hi)))

end RiemannRochAna

/-- RiemannRochAna: the plane Dolbeault operator is the Wirtinger derivative. -/
theorem RiemannRochAna_plane_dbar (u : ℂ → ℂ) (z v : ℂ) :
    b4c_dbar ℂ ℂ u ⟨z, v⟩ = star v * wirtingerDbar u z := by
  have h := RiemannRochAna_antilinear (E := ℂ) (fderiv ℝ u z) v 1 0
  simp only [smul_eq_mul, mul_one, add_zero, map_zero, mul_zero, zero_div] at h
  simp only [b4c_dbar, mfderiv_eq_fderiv]
  change ((fderiv ℝ u z) v + Complex.I * (fderiv ℝ u z) (Complex.I * v)) / 2 =
    star v * wirtingerDbar u z
  simpa only [wirtingerDbar, antiLinearPart_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul, mul_one,
    div_eq_mul_inv, mul_comm (2⁻¹ : ℂ)] using h

/-- RiemannRochAna: the Cauchy transform solves the compactly supported plane equation. -/
theorem RiemannRochAna_cauchy_solution {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    cauchyTransform g ∈ b4c_SmoothFun ℂ ℂ ∧
      ∀ z v : ℂ, b4c_dbar ℂ ℂ (cauchyTransform g) ⟨z, v⟩ = star v * g z := by
  refine ⟨(spec_contDiff_cauchyTransform (n := ⊤) hg hc).contMDiff, ?_⟩
  intro z v
  rw [RiemannRochAna_plane_dbar,
    spec_wirtingerDbar_cauchyTransform (hg.of_le (by simp)) hc]

/-- RiemannRochAna: local smooth data on a plane open set have a smooth local
solution of the conjugate-linear differential equation. -/
theorem RiemannRochAna_plane_local_solution {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U) :
    ∃ u : b4c_SmoothFun ℂ ℂ, ∀ᶠ w in 𝓝 z, ∀ v : ℂ,
      b4c_dbar ℂ ℂ u ⟨w, v⟩ = star v * g w := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hz)
  let χ : ContDiffBump z := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let G : ℂ → ℂ := fun w ↦ (χ w : ℂ) * g w
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ Metric.ball z ε
    · exact ((Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt).mul
        (hg.contDiffAt (hU.mem_nhds (hεU hw)))
    · have hout : w ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro h
        exact hw (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith) h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hout] with y hy
      change (χ y : ℂ) * g y = 0
      rw [show χ y = 0 from hy]
      simp only [Complex.ofReal_zero, zero_mul]
  have hGc : HasCompactSupport G :=
    χ.hasCompactSupport.mono fun w hw ↦
      Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul (Function.mem_support.1 hw))
  obtain ⟨hu, heq⟩ := RiemannRochAna_cauchy_solution hG hGc
  refine ⟨⟨cauchyTransform G, hu⟩, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with w hw
  intro v
  rw [heq]
  change star v * ((χ w : ℂ) * g w) = star v * g w
  rw [show χ w = 1 from hw]
  simp only [Complex.ofReal_one, one_mul]

/-- RiemannRochAna: the centred coefficient of a holomorphic form is analytic. -/
theorem RiemannRochAna_hol_loc_analytic (hE : Module.finrank ℂ E = 1)
    (θ : b3_HolForm E C) (x : C) : AnalyticAt ℂ (HurwitzPrymRR_loc (Y := C) hE θ x) 0 := by
  unfold HurwitzPrymRR_loc
  apply AnalyticAt.comp (g := b4cov_coef (M := C) θ.1 x (b4cov_lineEquiv hE 1))
  · simp only [(b4cov_lineEquiv hE).map_zero, add_zero]
    exact b4cov_coef_analyticAt (M := C) θ.1 θ.2.1 x _ _ (mem_extChartAt_target x)
  · exact analyticAt_const.add ((b4cov_lineEquiv hE).toContinuousLinearMap.analyticAt 0)

/-- RiemannRochAna: holomorphic forms are meromorphic forms. -/
theorem RiemannRochAna_hol_isMeroForm (hE : Module.finrank ℂ E = 1)
    (θ : b3_HolForm E C) : b4c_IsMeroForm (C := C) hE θ.1 :=
  ⟨θ.2.2, fun x ↦ (RiemannRochAna_hol_loc_analytic hE θ x).meromorphicAt⟩

/-- RiemannRochAna: the centred coefficient evaluates on the chosen tangent basis. -/
theorem RiemannRochAna_loc_zero (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (x : C) :
    HurwitzPrymRR_loc (Y := C) hE θ x 0 = θ ⟨x, b4cov_lineEquiv hE 1⟩ := by
  unfold HurwitzPrymRR_loc
  rw [(b4cov_lineEquiv hE).map_zero, add_zero]
  unfold b4cov_coef
  rw [(extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x), b4cov_vec_self]

/-- RiemannRochAna: a nonzero holomorphic form has a coefficient of order zero somewhere. -/
theorem RiemannRochAna_hol_nonzero_germ (hE : Module.finrank ℂ E = 1)
    (θ : b3_HolForm E C) (hθ : θ ≠ 0) :
    ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc (Y := C) hE θ x) 0 = 0 := by
  have hx : ∃ x, θ.1 ⟨x, b4cov_lineEquiv hE 1⟩ ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hθ
    apply Subtype.ext
    funext p
    obtain ⟨x, v⟩ := p
    change E at v
    let L := b4cov_lineEquiv hE
    have hv : v = (L.symm v) • L 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact (L.apply_symm_apply v).symm
    change θ.1 ⟨x, v⟩ = 0
    rw [hv]
    have hlin : HurwitzPrymRR_IsLinear (E' := E) (Y := C) θ.1 := θ.2.2
    exact (hlin.smul x _ _).trans (by rw [hn x, mul_zero])
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, ?_⟩
  have ha := RiemannRochAna_hol_loc_analytic hE θ x
  rw [ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_zero.mpr (by rwa [RiemannRochAna_loc_zero])]
  rfl

/-- RiemannRochAna: positive holomorphic dimension supplies a meromorphic form with a
nonzero germ. -/
theorem RiemannRochAna_exists_meroForm_of_pos [T2Space C] [CompactSpace C]
    [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (hg : 0 < Module.finrank ℂ (b3_HolForm E C)) :
    ∃ w : b4c_MeroForm E C hE,
      (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 ∧
      ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤ := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have := b3Forms_holForm_finiteDimensional (C := C) hE
  obtain ⟨θ, hθ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hg
  refine ⟨⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩, ?_, ?_⟩
  · exact fun hz ↦ hθ (Subtype.ext hz)
  · obtain ⟨x, hx⟩ := RiemannRochAna_hol_nonzero_germ hE θ hθ
    exact ⟨x, hx.trans_ne (by simp)⟩

section RiemannRochAnaHilbert

attribute [local instance] b3Forms_isManifold_real

variable [FiniteDimensional ℂ E] [T2Space C] [CompactSpace C]
  [MeasurableSpace E] [BorelSpace E] [hE1 : Fact (Module.finrank ℂ E = 1)]

/-- RiemannRochAna: the real part of a holomorphic form in the Hilbert space of forms. -/
def RiemannRochAna_holRealL2 : b3_HolForm E C →ₗ[ℝ] b3Rest_L2 E C where
  toFun θ := (b3Rest_SF.mk (b3Forms_reForm θ) (b3Forms_isSmooth_reForm θ) : b3Rest_L2 E C)
  map_add' θ η := by
    rw [← UniformSpace.Completion.coe_add]
    exact congrArg (fun h : b3Rest_SF E C ↦ (h : b3Rest_L2 E C))
      (b3Rest_SF.ext (b3Forms_reForm_add θ η))
  map_smul' r θ := by
    rw [← UniformSpace.Completion.coe_smul]
    congr 1
    exact b3Rest_SF.ext (b3Forms_reForm_smul r θ)

/-- RiemannRochAna: every weakly harmonic form is the real part of a holomorphic form. -/
theorem RiemannRochAna_harmonic_le_range :
    (b3Rest_Ex E C)ᗮ ⊓ (b3Rest_Co E C)ᗮ ≤
      LinearMap.range (RiemannRochAna_holRealL2 (E := E) (C := C)) := by
  intro a ha
  obtain ⟨h, hd, hsd, hh⟩ := b3Rest_weakHarmonic_eq a ha.1 ha.2
  refine ⟨b3Forms_harmonicHol hE1.out ⟨h.isSmooth, hd, hsd⟩, ?_⟩
  rw [hh]
  apply congrArg (fun h : b3Rest_SF E C ↦ (h : b3Rest_L2 E C))
  exact b3Rest_SF.ext (b3Forms_reForm_harmonicHol hE1.out _)

/-- RiemannRochAna: real parts of holomorphic forms are orthogonal to exact and
coexact limits. -/
theorem RiemannRochAna_range_le_harmonic :
    LinearMap.range (RiemannRochAna_holRealL2 (E := E) (C := C)) ≤
      (b3Rest_Ex E C)ᗮ ⊓ (b3Rest_Co E C)ᗮ := by
  rintro a ⟨θ, rfl⟩
  let h : b3Rest_SF E C := b3Rest_SF.mk (b3Forms_reForm θ) (b3Forms_isSmooth_reForm θ)
  have hh := b3Forms_isHarmonic_reForm hE1.out θ
  constructor
  · change (h : b3Rest_L2 E C) ∈ (b3Rest_Ex E C)ᗮ
    rw [Submodule.mem_orthogonal']
    intro e he
    rw [real_inner_comm]
    refine b3Rest_inner_closure_eq_zero ?_ he
    rintro _ ⟨g, rfl⟩
    change inner ℝ ((b3Rest_dSF g.2 : b3Rest_SF E C) : b3Rest_L2 E C)
      (h : b3Rest_L2 E C) = 0
    rw [UniformSpace.Completion.inner_coe, b3Rest_SF.inner_def, b3Rest_inner]
    exact b3Forms_integral_wedge_d_eq_zero (b3Rest_b hE1.out)
      (b3Forms_oriented_complex (C := C)) g.2 hh.1.star hh.2.2
  · change (h : b3Rest_L2 E C) ∈ (b3Rest_Co E C)ᗮ
    rw [Submodule.mem_orthogonal']
    intro c hc
    exact b3Rest_closed_inner_Co (α := h) hh.2.1 hc

/-- RiemannRochAna: the real-part map identifies the weakly harmonic subspace. -/
theorem RiemannRochAna_harmonic_eq_range :
    (b3Rest_Ex E C)ᗮ ⊓ (b3Rest_Co E C)ᗮ =
      LinearMap.range (RiemannRochAna_holRealL2 (E := E) (C := C)) :=
  le_antisymm RiemannRochAna_harmonic_le_range RiemannRochAna_range_le_harmonic

/-- RiemannRochAna: the real-part map into square-integrable forms is injective. -/
theorem RiemannRochAna_holRealL2_injective :
    Function.Injective (RiemannRochAna_holRealL2 (E := E) (C := C)) := by
  intro θ η heq
  have hs : b3Forms_reForm θ = b3Forms_reForm η :=
    congrArg b3Rest_SF.form (UniformSpace.Completion.coe_injective _ heq)
  apply b3Forms_reClass_injective hE1.out
  have hc : b3Forms_reClosed hE1.out θ = b3Forms_reClosed hE1.out η :=
    Subtype.ext (Subtype.ext hs)
  unfold b3Forms_reClass
  simp only [LinearMap.comp_apply]
  rw [hc]

/-- RiemannRochAna: the harmonic subspace has real dimension twice the holomorphic dimension. -/
theorem RiemannRochAna_harmonic_finrank [ConnectedSpace C] :
    Module.finrank ℝ ((b3Rest_Ex E C)ᗮ ⊓ (b3Rest_Co E C)ᗮ :
      Submodule ℝ (b3Rest_L2 E C)) = 2 * Module.finrank ℂ (b3_HolForm E C) := by
  rw [RiemannRochAna_harmonic_eq_range,
    LinearMap.finrank_range_of_inj RiemannRochAna_holRealL2_injective]
  simpa using (Module.finrank_mul_finrank ℝ ℂ (b3_HolForm E C)).symm

/-- RiemannRochAna: the weakly harmonic subspace is finite dimensional. -/
theorem RiemannRochAna_harmonic_finite [ConnectedSpace C] :
    Module.Finite ℝ ((b3Rest_Ex E C)ᗮ ⊓ (b3Rest_Co E C)ᗮ :
      Submodule ℝ (b3Rest_L2 E C)) := by
  letI := b3Forms_holForm_finiteDimensional_real (C := C) hE1.out
  exact Submodule.finiteDimensional_of_le RiemannRochAna_harmonic_le_range

/-- RiemannRochAna: arbitrary square-integrable forms split into exact and coexact
limits and a smooth harmonic form. -/
theorem RiemannRochAna_hilbert_decomposition (a : b3Rest_L2 E C) :
    ∃ e ∈ b3Rest_Ex E C, ∃ c ∈ b3Rest_Co E C, ∃ h : b3Rest_SF E C,
      b3Forms_d h.form = 0 ∧ b3Forms_d (b3Forms_star h.form) = 0 ∧
      a = e + c + (h : b3Rest_L2 E C) := by
  letI : CompleteSpace (b3Rest_Co E C) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e := (b3Rest_Ex E C).starProjection a
  let c := (b3Rest_Co E C).starProjection (a - e)
  have he : e ∈ b3Rest_Ex E C := Submodule.starProjection_apply_mem _ _
  have hc : c ∈ b3Rest_Co E C := Submodule.starProjection_apply_mem _ _
  have he' : a - e ∈ (b3Rest_Ex E C)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have hc' : c ∈ (b3Rest_Ex E C)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    rw [real_inner_comm]
    exact b3Rest_Ex_inner_Co hx hc
  have hhEx : a - e - c ∈ (b3Rest_Ex E C)ᗮ :=
    (b3Rest_Ex E C)ᗮ.sub_mem he' hc'
  have hhCo : a - e - c ∈ (b3Rest_Co E C)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  obtain ⟨h, hd, hsd, hh⟩ := b3Rest_weakHarmonic_eq (a - e - c) hhEx hhCo
  refine ⟨e, he, c, hc, h, hd, hsd, ?_⟩
  rw [← hh]
  abel

/-- RiemannRochAna: holomorphic real parts represent every Hilbert quotient class. -/
theorem RiemannRochAna_hilbert_quotient_surjective :
    Function.Surjective
      (((b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ).comp
        (RiemannRochAna_holRealL2 (E := E) (C := C))) := by
  intro q
  obtain ⟨a, rfl⟩ := (b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ_surjective q
  obtain ⟨e, he, c, hc, h, hd, hsd, ha⟩ :=
    RiemannRochAna_hilbert_decomposition a
  let θ := b3Forms_harmonicHol hE1.out ⟨h.isSmooth, hd, hsd⟩
  have hθ : RiemannRochAna_holRealL2 θ = (h : b3Rest_L2 E C) := by
    apply congrArg (fun t : b3Rest_SF E C ↦ (t : b3Rest_L2 E C))
    exact b3Rest_SF.ext (b3Forms_reForm_harmonicHol hE1.out _)
  refine ⟨θ, ?_⟩
  simp only [LinearMap.comp_apply, hθ]
  have hec : e + c ∈ b3Rest_Ex E C ⊔ b3Rest_Co E C :=
    Submodule.add_mem _ (Submodule.mem_sup_left he) (Submodule.mem_sup_right hc)
  have hzero : (b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ (e + c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hec
  rw [ha, map_add, hzero, zero_add]

/-- RiemannRochAna: distinct holomorphic forms give distinct Hilbert quotient classes. -/
theorem RiemannRochAna_hilbert_quotient_injective :
    Function.Injective
      (((b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ).comp
        (RiemannRochAna_holRealL2 (E := E) (C := C))) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro θ hθ
  let a := RiemannRochAna_holRealL2 θ
  have ha : a ∈ b3Rest_Ex E C ⊔ b3Rest_Co E C :=
    (Submodule.Quotient.mk_eq_zero _).mp hθ
  obtain ⟨e, he, c, hc, hec⟩ := Submodule.mem_sup.mp ha
  have hh := RiemannRochAna_range_le_harmonic (show a ∈
      LinearMap.range (RiemannRochAna_holRealL2 (E := E) (C := C)) from ⟨θ, rfl⟩)
  have hea : inner ℝ e a = 0 := hh.1 e he
  have hca : inner ℝ c a = 0 := hh.2 c hc
  have haa : inner ℝ a a = 0 := by
    calc inner ℝ a a = inner ℝ (e + c) a := congrArg (fun t ↦ inner ℝ t a) hec.symm
         _ = 0 := by rw [inner_add_left, hea, hca, add_zero]
  apply RiemannRochAna_holRealL2_injective
  rw [map_zero]
  exact inner_self_eq_zero.mp haa

/-- RiemannRochAna: the Hilbert quotient has real dimension twice the holomorphic dimension. -/
theorem RiemannRochAna_hilbert_quotient_finite [ConnectedSpace C] :
    Module.Finite ℝ (b3Rest_L2 E C ⧸ (b3Rest_Ex E C ⊔ b3Rest_Co E C)) ∧
      Module.finrank ℝ (b3Rest_L2 E C ⧸ (b3Rest_Ex E C ⊔ b3Rest_Co E C)) =
        2 * Module.finrank ℂ (b3_HolForm E C) := by
  let e := LinearEquiv.ofBijective
    (((b3Rest_Ex E C ⊔ b3Rest_Co E C).mkQ).comp
      (RiemannRochAna_holRealL2 (E := E) (C := C)))
    ⟨RiemannRochAna_hilbert_quotient_injective, RiemannRochAna_hilbert_quotient_surjective⟩
  letI := b3Forms_holForm_finiteDimensional_real (C := C) hE1.out
  refine ⟨e.finiteDimensional, ?_⟩
  rw [← e.finrank_eq]
  simpa using (Module.finrank_mul_finrank ℝ ℂ (b3_HolForm E C)).symm

end RiemannRochAnaHilbert

theorem b4c_formRatio_germ_order (hE : Module.finrank ℂ E = 1)
    (w₁ w₂ : b4c_MeroForm E C hE) (x : C) :
    meromorphicOrderAt
        (fun z ↦ HurwitzPrymRR_loc hE w₁ x z / HurwitzPrymRR_loc hE w₂ x z) 0 =
      meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 -
        meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 := by
  exact meromorphicOrderAt_div (w₁.2.2 x) (w₂.2.2 x)

theorem b4c_inverse_coe_contMDiff :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : ℂ ↦ b4cov_sphInv (z : OnePoint ℂ)) := by
  have ht : b4cov_chartInf.target = Set.univ := by
    ext z
    simp only [b4cov_chartInf, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Set.preimage_univ, Set.inter_univ,
      b4cov_chart0_target, Set.mem_univ]
  have h := contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)
    (x := (OnePoint.infty : OnePoint ℂ))
  rw [b4cov_chartAt_infty, ht] at h
  have he : (fun z : ℂ ↦ b4cov_sphInv (z : OnePoint ℂ)) = b4cov_chartInf.symm :=
    funext fun z ↦ (b4cov_chartInf_symm z).symm
  rw [he]
  exact contMDiffOn_univ.mp h

theorem b4c_meromorphic_germ_sphere_extension {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) :
    ∃ F : ℂ → OnePoint ℂ, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F x ∧
      ∀ᶠ z in nhdsWithin x {x}ᶜ, F z = ((f z : ℂ) : OnePoint ℂ) := by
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
      b4c_inverse_coe_contMDiff.contMDiffAt.comp x hg.contDiffAt.contMDiffAt, ?_⟩
    have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp hneg.ne_top
    filter_upwards [hfg, hne] with z hz hzf
    have hgz : g z = (f z)⁻¹ := hz.symm
    rw [hgz, b4cov_sphInv_coe (inv_ne_zero hzf), inv_inv]

def b4c_meromorphicValue (f : ℂ → ℂ) (x : ℂ) : OnePoint ℂ :=
  if meromorphicOrderAt f x < 0 then OnePoint.infty
  else if meromorphicOrderAt f x = 0 then
    ((meromorphicTrailingCoeffAt f x : ℂ) : OnePoint ℂ)
  else (0 : ℂ)

theorem b4c_meromorphic_germ_sphere_extension_spec {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) :
    ∃ F : ℂ → OnePoint ℂ, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F x ∧
      F =ᶠ[nhdsWithin x {x}ᶜ] (fun z ↦ ((f z : ℂ) : OnePoint ℂ)) ∧
      F x = b4c_meromorphicValue f x := by
  by_cases ho : 0 ≤ meromorphicOrderAt f x
  · obtain ⟨g, hg, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp ho
    have hord : meromorphicOrderAt f x = meromorphicOrderAt g x :=
      meromorphicOrderAt_congr hfg
    refine ⟨fun z ↦ (g z : OnePoint ℂ),
      b4cov_coe_contMDiff.contMDiffAt.comp x hg.contDiffAt.contMDiffAt, ?_, ?_⟩
    · filter_upwards [hfg] with z hz
      rw [hz]
    · have hnlt : ¬meromorphicOrderAt f x < 0 := not_lt.mpr ho
      by_cases hz : meromorphicOrderAt f x = 0
      · have hg0 : g x ≠ 0 := by
          apply hg.analyticOrderAt_eq_zero.mp
          have hm : meromorphicOrderAt g x = 0 := hord.symm.trans hz
          rw [hg.meromorphicOrderAt_eq] at hm
          simpa using hm
        have htrail : meromorphicTrailingCoeffAt f x = g x := by
          rw [meromorphicTrailingCoeffAt_congr_nhdsNE hfg,
            hg.meromorphicTrailingCoeffAt_of_ne_zero hg0]
        simp [b4c_meromorphicValue, hnlt, hz, htrail]
      · have hg0 : g x = 0 := by
          by_contra hg0
          have : meromorphicOrderAt g x = 0 := by
            rw [hg.meromorphicOrderAt_eq, hg.analyticOrderAt_eq_zero.mpr hg0]
            rfl
          exact hz (hord.trans this)
        simp [b4c_meromorphicValue, hnlt, hz, hg0]
  · have hneg : meromorphicOrderAt f x < 0 := lt_of_not_ge ho
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
    have hnneg : n < 0 := by exact_mod_cast (hn ▸ hneg)
    have hinv : 0 ≤ meromorphicOrderAt f⁻¹ x := by
      rw [meromorphicOrderAt_inv, ← hn]
      exact_mod_cast neg_nonneg.mpr hnneg.le
    obtain ⟨g, hg, hfg⟩ := hf.inv.meromorphicOrderAt_nonneg_iff.mp hinv
    have hgord : meromorphicOrderAt g x = meromorphicOrderAt f⁻¹ x :=
      (meromorphicOrderAt_congr hfg).symm
    have hg0 : g x = 0 := by
      by_contra hg0
      have hz : meromorphicOrderAt g x = 0 := by
        rw [hg.meromorphicOrderAt_eq, hg.analyticOrderAt_eq_zero.mpr hg0]
        rfl
      rw [hz, meromorphicOrderAt_inv, ← hn] at hgord
      simp at hgord
      omega
    refine ⟨fun z ↦ b4cov_sphInv (g z : OnePoint ℂ),
      b4c_inverse_coe_contMDiff.contMDiffAt.comp x hg.contDiffAt.contMDiffAt, ?_, ?_⟩
    · have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp hneg.ne_top
      filter_upwards [hfg, hne] with z hz hzf
      have hgz : g z = (f z)⁻¹ := hz.symm
      rw [hgz, b4cov_sphInv_coe (inv_ne_zero hzf), inv_inv]
    · simp [b4c_meromorphicValue, hneg, hg0]

theorem b4c_punctured_nhds_neBot (hE : Module.finrank ℂ E = 1) (x : C) :
    (nhdsWithin x {x}ᶜ).NeBot := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hc : Tendsto e.symm (nhds (e x)) (nhds x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have hn : ∀ᶠ z in nhdsWithin (e x) {e x}ᶜ, e.symm z ≠ x := by
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hx)),
      self_mem_nhdsWithin] with z hz hzx
    intro he
    apply hzx
    rw [← e.right_inv hz, he]
    rfl
  have ht : Tendsto e.symm (nhdsWithin (e x) {e x}ᶜ) (nhdsWithin x {x}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, hn⟩
  exact ht.neBot

theorem b4c_glue_punctured_germs [T1Space C]
    [∀ x : C, (nhdsWithin x {x}ᶜ).NeBot] (f : C → OnePoint ℂ)
    (F : C → C → OnePoint ℂ)
    (hF : ∀ x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (F x) x)
    (hfg : ∀ x, F x =ᶠ[nhdsWithin x {x}ᶜ] f) :
    ∀ x, (fun y ↦ F y y) =ᶠ[nhds x] F x := by
  intro x
  have he : ∀ᶠ z in nhds x, z ≠ x → F x z = f z := by
    simpa only [Filter.EventuallyEq, eventually_nhdsWithin_iff, mem_compl_iff,
      mem_singleton_iff] using hfg x
  have ha := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hF x)
  filter_upwards [he.eventually_nhds, ha] with y hy hya
  by_cases hyx : y = x
  · subst y
    rfl
  have hxy : F x =ᶠ[nhds y] f := by
    filter_upwards [hy, eventually_ne_nhds hyx] with z hz hzx
    exact hz hzx
  have hsame : F y =ᶠ[nhdsWithin y {y}ᶜ] F x :=
    (hfg y).trans (hxy.filter_mono nhdsWithin_le_nhds).symm
  exact ((hF y).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hya.continuousAt).mp hsame |>.self_of_nhds

theorem b4c_contMDiff_of_punctured_extensions [T1Space C]
    [∀ x : C, (nhdsWithin x {x}ᶜ).NeBot] (f : C → OnePoint ℂ)
    (h : ∀ x, ∃ F : C → OnePoint ℂ,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F x ∧
        F =ᶠ[nhdsWithin x {x}ᶜ] f) :
    ∃ F : C → OnePoint ℂ, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F ∧
      ∀ x, F =ᶠ[nhdsWithin x {x}ᶜ] f := by
  choose F hF hg using h
  have he := b4c_glue_punctured_germs f F hF hg
  refine ⟨fun x ↦ F x x, fun x ↦ (hF x).congr_of_eventuallyEq (he x), ?_⟩
  intro x
  exact ((he x).filter_mono nhdsWithin_le_nhds).trans (hg x)

def b4c_centeredCoordinate (hE : Module.finrank ℂ E = 1) (x y : C) : ℂ :=
  (b4cov_lineEquiv hE).symm
    (extChartAt 𝓘(ℂ, E) x y - extChartAt 𝓘(ℂ, E) x x)

theorem b4c_centeredCoordinate_self (hE : Module.finrank ℂ E = 1) (x : C) :
    b4c_centeredCoordinate hE x x = 0 := by
  simp [b4c_centeredCoordinate]

theorem b4c_centeredCoordinate_ne (hE : Module.finrank ℂ E = 1) (x y : C)
    (hy : y ∈ (extChartAt 𝓘(ℂ, E) x).source) (hne : y ≠ x) :
    b4c_centeredCoordinate hE x y ≠ 0 := by
  intro hz
  have hh : extChartAt 𝓘(ℂ, E) x y = extChartAt 𝓘(ℂ, E) x x := by
    apply sub_eq_zero.mp
    exact (b4cov_lineEquiv hE).symm.injective (hz.trans (map_zero _).symm)
  exact hne ((extChartAt 𝓘(ℂ, E) x).injOn hy (mem_extChartAt_source x) hh)

theorem b4c_centeredCoordinate_contMDiffAt (hE : Module.finrank ℂ E = 1)
    (x y : C) (hy : y ∈ (extChartAt 𝓘(ℂ, E) x).source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (b4c_centeredCoordinate hE x) y := by
  exact (b4cov_lineEquiv hE).symm.contDiff.contMDiff.contMDiffAt.comp y
    ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hy)).sub
      contMDiffAt_const)

theorem b4c_meromorphicOrder_ne_top_eventually {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) (hx : meromorphicOrderAt f x ≠ ⊤) :
    ∀ᶠ y in nhds x, meromorphicOrderAt f y ≠ ⊤ := by
  have ha := hf.eventually_analyticAt
  have hn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp hx
  have hp : ∀ᶠ y in nhdsWithin x {x}ᶜ, meromorphicOrderAt f y ≠ ⊤ := by
    filter_upwards [ha, hn] with y hay hny
    rw [hay.meromorphicOrderAt_eq, hay.analyticOrderAt_eq_zero.mpr hny]
    simp
  have hp' := eventually_nhdsWithin_iff.mp hp
  filter_upwards [hp'] with y hy
  by_cases hyx : y = x
  · simpa only [hyx] using hx
  · exact hy (by simpa only [mem_compl_iff, mem_singleton_iff])

theorem b4c_meromorphicOrder_eq_top_eventually {f : ℂ → ℂ} {x : ℂ}
    (hx : meromorphicOrderAt f x = ⊤) :
    ∀ᶠ y in nhds x, meromorphicOrderAt f y = ⊤ := by
  have hzero : f =ᶠ[nhdsWithin x {x}ᶜ] 0 := meromorphicOrderAt_eq_top_iff.mp hx
  have hspread : ∀ᶠ y in nhds x, ∀ᶠ z in nhdsWithin y {x}ᶜ, f z = 0 :=
    eventually_nhds_nhdsWithin.mpr hzero
  filter_upwards [hspread] with y hy
  by_cases hyx : y = x
  · simpa only [hyx] using hx
  · rw [meromorphicOrderAt_eq_top_iff]
    have hy' := eventually_nhdsWithin_iff.mp hy
    have hz : ∀ᶠ z in nhds y, f z = 0 := by
      filter_upwards [hy', eventually_ne_nhds hyx] with z hz hzx
      exact hz (by simpa only [mem_compl_iff, mem_singleton_iff])
    exact hz.filter_mono nhdsWithin_le_nhds

theorem b4c_meroForm_finiteOrder_isOpen (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) :
    IsOpen {x : C | meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let z := b4c_centeredCoordinate hE x
  have hz0 : z x = 0 := b4c_centeredCoordinate_self hE x
  have hzs : ∀ᶠ y in nhds x, y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
    (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have hzt : Tendsto z (nhds x) (nhds 0) := by
    rw [← hz0]
    exact (b4c_centeredCoordinate_contMDiffAt hE x x
      (mem_extChartAt_source x)).continuousAt
  have hp := b4c_meromorphicOrder_ne_top_eventually (w.2.2 x) hx
  filter_upwards [hzs, hzt hp] with y hys hy
  rw [HurwitzPrymRR_ord_chart hE w w.2.1 x y hys]
  exact hy

theorem b4c_meroForm_infiniteOrder_isOpen (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) :
    IsOpen {x : C | meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 = ⊤} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let z := b4c_centeredCoordinate hE x
  have hz0 : z x = 0 := b4c_centeredCoordinate_self hE x
  have hzs : ∀ᶠ y in nhds x, y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
    (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have hzt : Tendsto z (nhds x) (nhds 0) := by
    rw [← hz0]
    exact (b4c_centeredCoordinate_contMDiffAt hE x x
      (mem_extChartAt_source x)).continuousAt
  have hp := b4c_meromorphicOrder_eq_top_eventually hx
  filter_upwards [hzs, hzt hp] with y hys hy
  rw [HurwitzPrymRR_ord_chart hE w w.2.1 x y hys]
  exact hy

theorem b4c_meroForm_order_ne_top [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hg : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤ := by
  let A : Set C := {x | meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤}
  have hAo : IsOpen A := b4c_meroForm_finiteOrder_isOpen hE w
  have hAc : IsClosed A := by
    have htop := b4c_meroForm_infiniteOrder_isOpen hE w
    have heq : A = {x : C |
        meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 = ⊤}ᶜ := by
      ext x
      simp [A]
    rw [heq]
    exact htop.isClosed_compl
  rcases isClopen_iff.mp ⟨hAc, hAo⟩ with hA | hA
  · obtain ⟨x, hx⟩ := hg
    have : x ∈ A := hx
    rw [hA] at this
    exact this.elim
  · intro x
    have : x ∈ A := by rw [hA]; trivial
    exact this

theorem b4c_formRatio_chart_regular (hE : Module.finrank ℂ E = 1)
    (w₁ w₂ : b4c_MeroForm E C hE) (x y : C)
    (hy : y ∈ (extChartAt 𝓘(ℂ, E) x).source)
    (ha₁ : AnalyticAt ℂ (HurwitzPrymRR_loc hE w₁ x) (b4c_centeredCoordinate hE x y))
    (ha₂ : AnalyticAt ℂ (HurwitzPrymRR_loc hE w₂ x) (b4c_centeredCoordinate hE x y))
    (hn₁ : HurwitzPrymRR_loc hE w₁ x (b4c_centeredCoordinate hE x y) ≠ 0)
    (hn₂ : HurwitzPrymRR_loc hE w₂ x (b4c_centeredCoordinate hE x y) ≠ 0) :
    b4c_formRatio (hE := hE) w₁ w₂ y =
      (((HurwitzPrymRR_loc hE w₁ x (b4c_centeredCoordinate hE x y) /
        HurwitzPrymRR_loc hE w₂ x (b4c_centeredCoordinate hE x y) : ℂ)) : OnePoint ℂ) := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  have hid : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (id : C → C) := contMDiff_id
  set G := b4cov_expr E E (id : C → C) y x
  set T := b4cov_transport hE hE G (extChartAt 𝓘(ℂ, E) y y)
  set σ := b4c_centeredCoordinate hE x y
  change AnalyticAt ℂ (HurwitzPrymRR_loc hE w₁ x) σ at ha₁
  change AnalyticAt ℂ (HurwitzPrymRR_loc hE w₂ x) σ at ha₂
  have hys : y ∈ (extChartAt 𝓘(ℂ, E) y).source := mem_extChartAt_source y
  have hGan : AnalyticAt ℂ G (extChartAt 𝓘(ℂ, E) y y) :=
    b4cov_analyticAt_chart id hid y x _ ((extChartAt 𝓘(ℂ, E) y).map_source hys)
      (by rw [(extChartAt 𝓘(ℂ, E) y).left_inv hys]; exact hy)
  have hTan : AnalyticAt ℂ T 0 := b4cov_transport_analyticAt hE hE hGan
  have hG' : fderiv ℂ G (extChartAt 𝓘(ℂ, E) y y) ≠ 0 := by
    refine (b4cov_mfderiv_ne_zero_iff_expr id hid y x y hys hy).1 ?_
    rw [mfderiv_id]
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (congrArg (fun L : E →L[ℂ] E ↦ L v) h0)
  have hT' : deriv T 0 ≠ 0 := by
    rw [b4cov_transport_deriv hE hE 0 (by simpa using hGan.differentiableAt)]
    simp only [map_zero, add_zero]
    intro h0
    apply hG'
    ext v
    have h1 : fderiv ℂ G (extChartAt 𝓘(ℂ, E) y y) (b4cov_lineEquiv hE 1) = 0 := by
      simpa using congrArg (b4cov_lineEquiv hE) h0
    have hv : v = (b4cov_lineEquiv hE).symm v • b4cov_lineEquiv hE 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.apply_symm_apply]
    rw [hv, map_smul, h1, smul_zero]
    rfl
  have hloc₁ := HurwitzPrymRR_loc_pullback hE hE id hid y x hy w₁ w₁.2.1
  have hloc₂ := HurwitzPrymRR_loc_pullback hE hE id hid y x hy w₂ w₂.2.1
  rw [HurwitzPrymRR_pullback_id] at hloc₁ hloc₂
  change HurwitzPrymRR_loc hE w₁ y =ᶠ[nhds 0]
    (fun t ↦ HurwitzPrymRR_loc hE w₁ x (σ + T t) * deriv T t) at hloc₁
  change HurwitzPrymRR_loc hE w₂ y =ᶠ[nhds 0]
    (fun t ↦ HurwitzPrymRR_loc hE w₂ x (σ + T t) * deriv T t) at hloc₂
  have hT0 : T 0 = 0 := b4cov_transport_zero hE hE _ _
  have hc : AnalyticAt ℂ (fun t ↦ σ + T t) 0 := analyticAt_const.add hTan
  have han₁ : AnalyticAt ℂ (HurwitzPrymRR_loc hE w₁ y) 0 :=
    (analyticAt_congr hloc₁).mpr
      ((ha₁.comp_of_eq hc (by rw [hT0, add_zero])).mul hTan.deriv)
  have han₂ : AnalyticAt ℂ (HurwitzPrymRR_loc hE w₂ y) 0 :=
    (analyticAt_congr hloc₂).mpr
      ((ha₂.comp_of_eq hc (by rw [hT0, add_zero])).mul hTan.deriv)
  have hv₁ : HurwitzPrymRR_loc hE w₁ y 0 =
      HurwitzPrymRR_loc hE w₁ x σ * deriv T 0 := by
    simpa [hT0] using hloc₁.self_of_nhds
  have hv₂ : HurwitzPrymRR_loc hE w₂ y 0 =
      HurwitzPrymRR_loc hE w₂ x σ * deriv T 0 := by
    simpa [hT0] using hloc₂.self_of_nhds
  have hv₂ne : HurwitzPrymRR_loc hE w₂ y 0 ≠ 0 := by
    rw [hv₂]
    exact mul_ne_zero hn₂ hT'
  let q := fun z ↦ HurwitzPrymRR_loc hE w₁ y z / HurwitzPrymRR_loc hE w₂ y z
  have hqa : AnalyticAt ℂ q 0 := han₁.div han₂ hv₂ne
  have hq0 : q 0 ≠ 0 := by
    dsimp only [q]
    rw [hv₁, hv₂]
    exact div_ne_zero (mul_ne_zero hn₁ hT') (mul_ne_zero hn₂ hT')
  have hqo : meromorphicOrderAt q 0 = 0 := by
    rw [hqa.meromorphicOrderAt_eq, hqa.analyticOrderAt_eq_zero.mpr hq0]
    rfl
  have hqt : meromorphicTrailingCoeffAt q 0 = q 0 :=
    hqa.meromorphicTrailingCoeffAt_of_ne_zero hq0
  unfold b4c_formRatio
  change (if meromorphicOrderAt q 0 < 0 then OnePoint.infty
    else if meromorphicOrderAt q 0 = 0 then
      ((meromorphicTrailingCoeffAt q 0 : ℂ) : OnePoint ℂ) else (0 : ℂ)) = _
  rw [hqo, hqt]
  simp only [lt_self_iff_false, ite_false, ↓reduceIte, q, hv₁, hv₂]
  field_simp

theorem b4c_formRatio_isMeroFun_aux [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (w₁ w₂ : b4c_MeroForm E C hE)
    (hw₁ : (w₁ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hw₂ : (w₂ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hg₁ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 ≠ ⊤)
    (hg₂ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 ≠ ⊤) :
    b4c_IsMeroFun E (b4c_formRatio (hE := hE) w₁ w₂) := by
  have htop₁ := b4c_meroForm_order_ne_top hE w₁ hg₁
  have htop₂ := b4c_meroForm_order_ne_top hE w₂ hg₂
  have hregular : ∀ x, ∀ᶠ y in nhdsWithin x {x}ᶜ,
      y ∈ (extChartAt 𝓘(ℂ, E) x).source ∧
      AnalyticAt ℂ (HurwitzPrymRR_loc hE w₁ x) (b4c_centeredCoordinate hE x y) ∧
      AnalyticAt ℂ (HurwitzPrymRR_loc hE w₂ x) (b4c_centeredCoordinate hE x y) ∧
      HurwitzPrymRR_loc hE w₁ x (b4c_centeredCoordinate hE x y) ≠ 0 ∧
      HurwitzPrymRR_loc hE w₂ x (b4c_centeredCoordinate hE x y) ≠ 0 := by
    intro x
    have hs : ∀ᶠ y in nhds x, y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
      (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    have hz : Tendsto (b4c_centeredCoordinate hE x) (nhdsWithin x {x}ᶜ)
        (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [b4c_centeredCoordinate_self hE x] using
          (b4c_centeredCoordinate_contMDiffAt hE x x
            (mem_extChartAt_source x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hys hyx
        exact b4c_centeredCoordinate_ne hE x y hys hyx
    have ha₁ := hz.eventually (w₁.2.2 x).eventually_analyticAt
    have ha₂ := hz.eventually (w₂.2.2 x).eventually_analyticAt
    have hn₁ := hz.eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w₁.2.2 x)).mp (htop₁ x))
    have hn₂ := hz.eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w₂.2.2 x)).mp (htop₂ x))
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds, ha₁, ha₂, hn₁, hn₂,
      self_mem_nhdsWithin] with y hys hya₁ hya₂ hyn₁ hyn₂ hyx
    exact ⟨hys, hya₁, hya₂, hyn₁, hyn₂⟩
  refine ⟨?_, ?_⟩
  · intro x
    let q := fun z ↦ HurwitzPrymRR_loc hE w₁ x z / HurwitzPrymRR_loc hE w₂ x z
    have hq : MeromorphicAt q 0 := (w₁.2.2 x).div (w₂.2.2 x)
    obtain ⟨F, hFa, hFpunct, hF0⟩ := b4c_meromorphic_germ_sphere_extension_spec hq
    let z := b4c_centeredCoordinate hE x
    have hz0 : z x = 0 := b4c_centeredCoordinate_self hE x
    have hza : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω z x :=
      b4c_centeredCoordinate_contMDiffAt hE x x (mem_extChartAt_source x)
    have hcomp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (F ∘ z) x := by
      have hFa' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F (z x) := by
        simpa only [hz0] using hFa
      exact hFa'.comp x hza
    apply hcomp.congr_of_eventuallyEq
    have hcenter : F (z x) = b4c_formRatio (hE := hE) w₁ w₂ x := by
      rw [hz0, hF0]
      rfl
    have hFp : ∀ᶠ y in nhdsWithin x {x}ᶜ,
        F (z y) = ((q (z y) : ℂ) : OnePoint ℂ) := by
      have hzt : Tendsto z (nhdsWithin x {x}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
        have hs0 : ∀ᶠ y in nhds x, y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
          (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
        have hs' : ∀ᶠ y in nhdsWithin x {x}ᶜ,
            y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
          hs0.filter_mono nhdsWithin_le_nhds
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa only [hz0] using hza.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [hs', self_mem_nhdsWithin] with y hys hyx
          exact b4c_centeredCoordinate_ne hE x y hys hyx
      exact hzt.eventually hFpunct
    have hp : ∀ᶠ y in nhdsWithin x {x}ᶜ,
        F (z y) = b4c_formRatio (hE := hE) w₁ w₂ y := by
      filter_upwards [hFp, hregular x] with y hFy hy
      rw [hFy, b4c_formRatio_chart_regular hE w₁ w₂ x y hy.1 hy.2.1 hy.2.2.1
        hy.2.2.2.1 hy.2.2.2.2]
    have hp' := eventually_nhdsWithin_iff.mp hp
    filter_upwards [hp'] with y hy
    by_cases hyx : y = x
    · simpa only [hyx, Function.comp_apply] using hcenter.symm
    · exact (hy (by simpa only [mem_compl_iff, mem_singleton_iff])).symm
  · obtain ⟨x, _⟩ := hg₁
    letI : (nhdsWithin x {x}ᶜ).NeBot := b4c_punctured_nhds_neBot hE x
    obtain ⟨y, hy⟩ := (hregular x).exists
    refine ⟨y, ?_⟩
    rw [b4c_formRatio_chart_regular hE w₁ w₂ x y hy.1 hy.2.1 hy.2.2.1
      hy.2.2.2.1 hy.2.2.2.2]
    simp

def b4c_targetLocal (hE : Module.finrank ℂ E = 1)
    (F : C → OnePoint ℂ) (x : C) : ℂ → ℂ :=
  fun t ↦ b4cov_expr E ℂ F x (F x)
    (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)

theorem b4c_targetLocal_order [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : C → OnePoint ℂ)
    (hF : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω F) (hnc : ∃ x y, F x ≠ F y) (x : C)
    (hzero : b4c_targetLocal hE F x 0 = 0) :
    meromorphicOrderAt (b4c_targetLocal hE F x) 0 =
      ((b4_ramIndex E ℂ F x : ℤ) : WithTop ℤ) := by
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
    simpa only [b4c_targetLocal, map_zero, add_zero] using hzero
  have hL (t : ℂ) : L t = L 1 * t := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul t 1
  have hA : b4c_targetLocal hE F x = (fun _ : ℂ ↦ L 1) * T := by
    funext t
    change G (z + b4cov_lineEquiv hE t) = L 1 * T t
    rw [← hL]
    simp only [T, b4cov_transport, hG0, map_zero, sub_zero]
    exact (L.apply_symm_apply _).symm
  have hc : L 1 ≠ 0 := L.map_ne_zero_iff.mpr one_ne_zero
  rw [hA, meromorphicOrderAt_mul (MeromorphicAt.const (L 1) 0) hT.meromorphicAt,
    meromorphicOrderAt_const, if_neg hc, zero_add, hT.meromorphicOrderAt_eq, hTo]
  simp only [ENat.map_natCast]

theorem b4c_inverse_centeredCoordinate_punctured
    (hE : Module.finrank ℂ E = 1) (x : C) :
    Tendsto (fun t : ℂ ↦ (extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin x {x}ᶜ) := by
  let φ := extChartAt 𝓘(ℂ, E) x
  let L := b4cov_lineEquiv hE
  have hx : x ∈ φ.source := mem_extChartAt_source x
  have ha : Continuous (fun t : ℂ ↦ φ x + L t) := continuous_const.add L.continuous
  have ht : ∀ᶠ t : ℂ in nhds 0, φ x + L t ∈ φ.target :=
    ha.continuousAt.preimage_mem_nhds (by
      have hh : φ.target ∈ nhds (φ x) :=
        (isOpen_extChartAt_target x).mem_nhds (φ.map_source hx)
      simpa only [map_zero, add_zero] using hh)
  have hc : Tendsto φ.symm (nhds (φ x)) (nhds x) := by
    have hh := ((continuousOn_extChartAt_symm x).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hx))).tendsto
    change Tendsto φ.symm (nhds (φ x)) (nhds (φ.symm (φ x))) at hh
    rwa [φ.left_inv hx] at hh
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply hc.comp
    simpa only [map_zero, add_zero] using
      (ha.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
    change φ.symm (φ x + L t) ≠ x
    intro he
    have hh := congrArg φ he
    rw [φ.right_inv ht] at hh
    have hz : L t = 0 := add_left_cancel (hh.trans (add_zero (φ x)).symm)
    exact hne (L.map_eq_zero_iff.mp hz)

theorem b4c_centeredCoordinate_inverse_eventuallyEq
    (hE : Module.finrank ℂ E = 1) (x : C) :
    (fun t : ℂ ↦ b4c_centeredCoordinate hE x
      ((extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) =ᶠ[nhds 0]
      id := by
  let φ := extChartAt 𝓘(ℂ, E) x
  let L := b4cov_lineEquiv hE
  have hx : x ∈ φ.source := mem_extChartAt_source x
  have ha : Continuous (fun t : ℂ ↦ φ x + L t) := continuous_const.add L.continuous
  have ht : ∀ᶠ t : ℂ in nhds 0, φ x + L t ∈ φ.target :=
    ha.continuousAt.preimage_mem_nhds (by
      have hh : φ.target ∈ nhds (φ x) :=
        (isOpen_extChartAt_target x).mem_nhds (φ.map_source hx)
      simpa only [map_zero, add_zero] using hh)
  filter_upwards [ht] with t ht
  simp only [b4c_centeredCoordinate, φ.right_inv ht, add_sub_cancel_left,
    ContinuousLinearEquiv.symm_apply_apply, id_eq, φ, L]

theorem b4c_formRatio_punctured_chart (hE : Module.finrank ℂ E = 1)
    (w₁ w₂ : b4c_MeroForm E C hE)
    (htop₁ : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 ≠ ⊤)
    (htop₂ : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 ≠ ⊤)
    (x : C) :
    ∀ᶠ y in nhdsWithin x {x}ᶜ, b4c_formRatio (hE := hE) w₁ w₂ y =
      (((HurwitzPrymRR_loc hE w₁ x (b4c_centeredCoordinate hE x y) /
        HurwitzPrymRR_loc hE w₂ x (b4c_centeredCoordinate hE x y) : ℂ)) : OnePoint ℂ) := by
  have hs : ∀ᶠ y in nhds x, y ∈ (extChartAt 𝓘(ℂ, E) x).source :=
    (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have hz : Tendsto (b4c_centeredCoordinate hE x) (nhdsWithin x {x}ᶜ)
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [b4c_centeredCoordinate_self hE x] using
        (b4c_centeredCoordinate_contMDiffAt hE x x
          (mem_extChartAt_source x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hs.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hys hyx
      exact b4c_centeredCoordinate_ne hE x y hys hyx
  have ha₁ := hz.eventually (w₁.2.2 x).eventually_analyticAt
  have ha₂ := hz.eventually (w₂.2.2 x).eventually_analyticAt
  have hn₁ := hz.eventually
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w₁.2.2 x)).mp (htop₁ x))
  have hn₂ := hz.eventually
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w₂.2.2 x)).mp (htop₂ x))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, ha₁, ha₂, hn₁, hn₂] with y hys hya₁ hya₂ hyn₁ hyn₂
  exact b4c_formRatio_chart_regular hE w₁ w₂ x y hys hya₁ hya₂ hyn₁ hyn₂
theorem b4c_pullback_isMeroForm_aux
    (hE : Module.finrank ℂ E = 1) {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y]
    (hE' : Module.finrank ℂ E' = 1) (f : C → Y)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) (hnc : ∃ x x', f x ≠ f x')
    (w : b4c_MeroForm E' Y hE') :
    b4c_IsMeroForm hE (b4c_pullback (hE := hE) (hE' := hE') f w) := by
  refine ⟨?_, ?_⟩
  · intro x a v v'
    change w ⟨f x, _⟩ = a * w ⟨f x, _⟩ + w ⟨f x, _⟩
    rw [map_add, map_smul, w.2.1]
  · intro x
    have hloc := HurwitzPrymRR_loc_pullback hE hE' f hf x (f x)
      (mem_extChartAt_source _) w w.2.1
    set T := b4cov_transport hE hE' (b4cov_expr E E' f x (f x))
      (extChartAt (modelWithCornersSelf ℂ E) x x)
    have hx : x ∈ (extChartAt (modelWithCornersSelf ℂ E) x).source := mem_extChartAt_source x
    have hG : AnalyticAt ℂ (b4cov_expr E E' f x (f x))
        (extChartAt (modelWithCornersSelf ℂ E) x x) :=
      b4cov_analyticAt_chart f hf x (f x) _
        ((extChartAt (modelWithCornersSelf ℂ E) x).map_source hx)
        (by rw [(extChartAt (modelWithCornersSelf ℂ E) x).left_inv hx]
            exact mem_extChartAt_source _)
    have hT : AnalyticAt ℂ T 0 := b4cov_transport_analyticAt hE hE' hG
    have hT0 : T 0 = 0 := b4cov_transport_zero hE hE' _ _
    have hmcomp : MeromorphicAt (HurwitzPrymRR_loc hE' w (f x) ∘ T) 0 := by
      have hm0 : MeromorphicAt (HurwitzPrymRR_loc hE' w (f x)) (T 0) := by
        simpa only [hT0] using w.2.2 (f x)
      exact hm0.comp_analyticAt hT
    have hprod : MeromorphicAt
        (fun t ↦ HurwitzPrymRR_loc hE' w (f x) (T t) * deriv T t) 0 := by
      exact hmcomp.mul hT.deriv.meromorphicAt
    apply hprod.congr
    simpa only [b4c_pullback, sub_self, map_zero, zero_add, T] using
      (hloc.filter_mono nhdsWithin_le_nhds).symm
/-- A meromorphic form has zero residue away from the support of its order divisor.
Tag: RiemannRochRes. -/
theorem b4c_res_eq_zero_of_ordForm_eq_zero (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (x : C) (hx : b4c_ordForm (hE := hE) w x = 0) :
    b4c_res (hE := hE) w x = 0 := by
  apply residue_eq_zero_of_meromorphicOrderAt_nonneg
  rw [b4c_ordForm, WithTop.untop₀_eq_zero] at hx
  rcases hx with hx | hx
  · rw [hx]
  · rw [hx]
    exact le_top

/-- A fibrewise linear form is determined by its value on the chosen line basis.
Tag: RiemannRochRes. -/
theorem b4c_residue_linear_value (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (x : C) (v : TangentSpace 𝓘(ℂ, E) x) :
    θ ⟨x, v⟩ = θ ⟨x, b4cov_lineEquiv hE 1⟩ * (b4cov_lineEquiv hE).symm v := by
  have hv : (v : E) = (b4cov_lineEquiv hE).symm v • b4cov_lineEquiv hE 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact ((b4cov_lineEquiv hE).apply_symm_apply v).symm
  exact (congrArg (fun u : E ↦ θ ⟨x, u⟩) hv).trans
    ((hθ.smul x ((b4cov_lineEquiv hE).symm v) (b4cov_lineEquiv hE 1)).trans (mul_comm _ _))

/-- Normalizing the coefficient at the centre defines a fibrewise linear form.
Source: Mathlib `toMeromorphicNFAt`; the centred coefficient `HurwitzPrymRR_loc`.
Tag: RiemannRochRes. -/
def b4c_residue_normalizedForm (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) : TangentBundle 𝓘(ℂ, E) C → ℂ :=
  fun v ↦ toMeromorphicNFAt (HurwitzPrymRR_loc hE w v.proj) 0 0 *
    (b4cov_lineEquiv hE).symm v.2

/-- The normalized form is linear in every fibre.
Tag: RiemannRochRes. -/
theorem b4c_residue_normalizedForm_linear (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) :
    HurwitzPrymRR_IsLinear (b4c_residue_normalizedForm hE w) := by
  intro x a v v'
  change _ * (b4cov_lineEquiv hE).symm (a • (v : E) + (v' : E)) =
    a * (_ * (b4cov_lineEquiv hE).symm v) + _ * (b4cov_lineEquiv hE).symm v'
  erw [(b4cov_lineEquiv hE).symm.map_add, (b4cov_lineEquiv hE).symm.map_smul]
  simp only [smul_eq_mul]
  ring

/-- At a point with analytic centred coefficient, normalization preserves the form.
Tag: RiemannRochRes. -/
theorem b4c_residue_normalizedForm_eq (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (x : C)
    (hx : AnalyticAt ℂ (HurwitzPrymRR_loc hE w x) 0)
    (v : TangentSpace 𝓘(ℂ, E) x) :
    b4c_residue_normalizedForm hE w ⟨x, v⟩ = w ⟨x, v⟩ := by
  rw [b4c_residue_normalizedForm, toMeromorphicNFAt_eq_self.mpr hx.meromorphicNFAt]
  rw [b4c_residue_linear_value hE w w.2.1 x v]
  congr 1
  dsimp only [HurwitzPrymRR_loc, b4cov_coef]
  erw [(b4cov_lineEquiv hE).map_zero, add_zero,
    (extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x), b4cov_vec_self]


/-- Analyticity of a coefficient in one chart gives analyticity in a chart centred at a
nearby point.
Tag: RiemannRochRes. -/
theorem b4c_residue_analytic_chart (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (x y : C) (hy : y ∈ (extChartAt 𝓘(ℂ, E) x).source)
    (hcoef : AnalyticAt ℂ (HurwitzPrymRR_loc hE θ x)
      ((b4cov_lineEquiv hE).symm (extChartAt 𝓘(ℂ, E) x y - extChartAt 𝓘(ℂ, E) x x))) :
    AnalyticAt ℂ (HurwitzPrymRR_loc hE θ y) 0 := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have := FiniteDimensional.complete ℂ E
  have hid : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (id : C → C) := contMDiff_id
  have h := HurwitzPrymRR_loc_pullback hE hE id hid y x hy θ hθ
  rw [HurwitzPrymRR_pullback_id] at h
  set G := b4cov_expr E E (id : C → C) y x
  set T := b4cov_transport hE hE G (extChartAt 𝓘(ℂ, E) y y)
  set σ := (b4cov_lineEquiv hE).symm
    (extChartAt 𝓘(ℂ, E) x y - extChartAt 𝓘(ℂ, E) x x)
  have hys := mem_extChartAt_source (I := 𝓘(ℂ, E)) y
  have hGan : AnalyticAt ℂ G (extChartAt 𝓘(ℂ, E) y y) :=
    b4cov_analyticAt_chart id hid y x _ ((extChartAt 𝓘(ℂ, E) y).map_source hys)
      (by rw [(extChartAt 𝓘(ℂ, E) y).left_inv hys]; exact hy)
  have hTan : AnalyticAt ℂ T 0 := b4cov_transport_analyticAt hE hE hGan
  have hcomp : AnalyticAt ℂ (fun τ ↦ HurwitzPrymRR_loc hE θ x (σ + T τ)) 0 := by
    have hc0 : AnalyticAt ℂ (HurwitzPrymRR_loc hE θ x) (σ + T 0) := by
      simpa only [T, b4cov_transport_zero, add_zero, σ] using hcoef
    have hsum : AnalyticAt ℂ (fun τ ↦ σ + T τ) 0 := analyticAt_const.add hTan
    exact hc0.comp (f := fun τ ↦ σ + T τ) hsum
  exact (hcomp.mul hTan.deriv).congr h.symm

/-- The global normalized form has the normalized coefficient in each centred chart.
Tag: RiemannRochRes. -/
theorem b4c_residue_normalizedForm_loc (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (x : C) :
    HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x =ᶠ[𝓝 0]
      toMeromorphicNFAt (HurwitzPrymRR_loc hE w x) 0 := by
  let L := b4cov_lineEquiv hE
  let e := extChartAt 𝓘(ℂ, E) x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have ht : ∀ᶠ τ : ℂ in 𝓝 0, e x + L τ ∈ e.target := by
    have hc : ContinuousAt (fun τ : ℂ ↦ e x + L τ) 0 :=
      continuousAt_const.add L.continuous.continuousAt
    apply hc.preimage_mem_nhds
    simpa only [map_zero, add_zero] using (isOpen_extChartAt_target x).mem_nhds (e.map_source hx)
  have hA : ∀ᶠ τ in 𝓝 (0 : ℂ), τ ≠ 0 → AnalyticAt ℂ (HurwitzPrymRR_loc hE w x) τ := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_singleton_iff] using
      (w.2.2 x).eventually_analyticAt
  filter_upwards [ht, hA] with τ hτ hAτ
  by_cases hzero : τ = 0
  · subst τ
    dsimp only [HurwitzPrymRR_loc, b4cov_coef]
    erw [(b4cov_lineEquiv hE).map_zero, add_zero,
      (extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x), b4cov_vec_self]
    change _ * (b4cov_lineEquiv hE).symm (b4cov_lineEquiv hE 1) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, mul_one]
  · let y := e.symm (e x + L τ)
    have hy : y ∈ e.source := e.map_target hτ
    have hcoord : L.symm (e y - e x) = τ := by
      rw [e.right_inv hτ, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
    have hlocal : AnalyticAt ℂ (HurwitzPrymRR_loc hE w y) 0 :=
      b4c_residue_analytic_chart hE w w.2.1 x y hy (by
        change AnalyticAt ℂ (HurwitzPrymRR_loc hE w x) (L.symm (e y - e x))
        rw [hcoord]
        exact hAτ hzero)
    change b4c_residue_normalizedForm hE w ⟨y, b4cov_vec x y (L 1)⟩ = _
    rw [b4c_residue_normalizedForm_eq hE w y hlocal]
    exact (w.2.2 x).eqOn_compl_singleton_toMeromorphicNFAt
      (show τ ∈ ({0} : Set ℂ)ᶜ from hzero)

/-- The normalized representative is a meromorphic form.
Tag: RiemannRochRes. -/
theorem b4c_residue_normalizedForm_mem (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) :
    b4c_IsMeroForm hE (b4c_residue_normalizedForm hE w) := by
  refine ⟨b4c_residue_normalizedForm_linear hE w, fun x ↦ ?_⟩
  exact meromorphicNFAt_toMeromorphicNFAt.meromorphicAt.congr
    ((b4c_residue_normalizedForm_loc hE w x).symm.filter_mono nhdsWithin_le_nhds)

/-- Normalizing a form preserves every residue.
Tag: RiemannRochRes. -/
theorem b4c_residue_normalizedForm_res (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (x : C) :
    b4c_res (hE := hE) (b4c_residue_normalizedForm hE w) x = b4c_res (hE := hE) w x := by
  apply residue_congr_nhdsNE
  exact ((b4c_residue_normalizedForm_loc hE w x).filter_mono nhdsWithin_le_nhds).trans
    (w.2.2 x).eq_nhdsNE_toMeromorphicNFAt.symm

/-- The normalized coefficient is analytic at every point of nonnegative order.
Tag: RiemannRochRes. -/
theorem b4c_residue_normalizedForm_analytic (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (x : C)
    (hx : 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) :
    AnalyticAt ℂ (HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x) 0 := by
  exact ((w.2.2 x).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hx).congr
    (b4c_residue_normalizedForm_loc hE w x).symm

end HodgeLean.Foundations.Program
