module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part06Part1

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

section RiemannRochAnaRegularity

open MeasureTheory Metric

/-- RiemannRochAna: integration by parts for the plane conjugate derivative. -/
theorem RiemannRochAna_integral_dbar_parts {u ψ : ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ z, u z * b3Rest_dbar ψ z) = -∫ z, b3Rest_dbar u z * ψ z := by
  have hu' := hu.continuous_fderiv (by simp)
  have hψ' := hψ.continuous_fderiv (by simp)
  have hi₁ (v : ℂ) : Integrable (fun z ↦ u z * fderiv ℝ ψ z v) :=
    (hu.continuous.mul (hψ'.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply (𝕜 := ℝ) v).mul_left)
  have hi₂ (v : ℂ) : Integrable (fun z ↦ fderiv ℝ u z v * ψ z) :=
    ((hu'.clm_apply continuous_const).mul hψ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have hp (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := v) (hi₂ v) (hi₁ v)
    ((hu.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun z _ ↦ hu.differentiable (by simp) z)
    (fun z _ ↦ hψ.differentiable (by simp) z)
  have he₁ (z : ℂ) : u z * b3Rest_dbar ψ z =
      u z * fderiv ℝ ψ z 1 + Complex.I * (u z * fderiv ℝ ψ z Complex.I) := by
    unfold b3Rest_dbar
    ring
  have he₂ (z : ℂ) : b3Rest_dbar u z * ψ z =
      fderiv ℝ u z 1 * ψ z + Complex.I * (fderiv ℝ u z Complex.I * ψ z) := by
    unfold b3Rest_dbar
    ring
  simp_rw [he₁, he₂]
  rw [integral_add (hi₁ 1) ((hi₁ Complex.I).const_mul _),
    integral_add (hi₂ 1) ((hi₂ Complex.I).const_mul _),
    integral_const_mul, integral_const_mul, hp 1, hp Complex.I]
  ring

/-- RiemannRochAna: a local integrable coefficient pairs integrably with test derivatives. -/
theorem RiemannRochAna_integrable_mul_dbar {c : ℂ} {R : ℝ} {u ψ : ℂ → ℂ}
    (hu : IntegrableOn u (ball c R)) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball c R) :
    Integrable (fun z ↦ u z * b3Rest_dbar ψ z) := by
  have hd : Continuous (b3Rest_dbar ψ) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (continuous_const.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp
    ((hu.mono_set hs).mul_continuousOn hd.continuousOn hc)
  intro z hz
  by_contra hn
  have he := b3Rest_fderiv_eq_zero_of_notMem hn
  exact hz (by simp [b3Rest_dbar, he])

/-- RiemannRochAna: subtracting a smooth weak solution gives a smooth representative on a smaller disc. -/
theorem RiemannRochAna_weyl_sub_smooth {c : ℂ} {R : ℝ} (hR : 0 < R)
    {u v : ℂ → ℂ} (hu : IntegrableOn u (ball c R)) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball c R →
      (∫ z, u z * b3Rest_dbar ψ z) = ∫ z, v z * b3Rest_dbar ψ z) :
    ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F (ball c (R / 2)) ∧
      ∀ᵐ z, z ∈ ball c (R / 2) → u z = F z := by
  have hvi : IntegrableOn v (ball c R) :=
    (hv.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  obtain ⟨G, hG, he⟩ := b3Rest_weyl hR (hu.sub hvi) (fun ψ hψ hc hs ↦ by
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (RiemannRochAna_integrable_mul_dbar hu hψ hc hs)
      (RiemannRochAna_integrable_mul_dbar hvi hψ hc hs), hw ψ hψ hc hs, sub_self])
  refine ⟨fun z ↦ G z + v z, ?_, ?_⟩
  · exact ((hG.contDiffOn isOpen_ball).restrict_scalars ℝ).add hv.contDiffOn
  · filter_upwards [he] with z hz hzr
    have hez := hz hzr
    change u z - v z = G z at hez
    exact sub_eq_iff_eq_add.mp hez

/-- RiemannRochAna: the two plane derivative normalizations differ by a factor of two. -/
theorem RiemannRochAna_dbar_normalization (v : ℂ → ℂ) (z : ℂ) :
    b3Rest_dbar v z = 2 * b4c_dbar ℂ ℂ v ⟨z, (1 : ℂ)⟩ := by
  rw [RiemannRochAna_plane_dbar]
  simp only [star_one, one_mul, wirtingerDbar, antiLinearPart_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul, mul_one, b3Rest_dbar]
  ring

/-- RiemannRochAna: weak solutions with smooth right-hand side have local smooth representatives. -/
theorem RiemannRochAna_weyl_inhomogeneous {c : ℂ} {R : ℝ} (hR : 0 < R)
    {u g : ℂ → ℂ} (hu : IntegrableOn u (ball c R))
    (hg : ContDiffOn ℝ ∞ g (ball c R))
    (hw : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball c R →
      (∫ z, u z * b3Rest_dbar ψ z) = -∫ z, (2 * g z) * ψ z) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F (ball c r) ∧
      ∀ᵐ z, z ∈ ball c r → u z = F z := by
  obtain ⟨v, hv⟩ := RiemannRochAna_plane_local_solution isOpen_ball hg
    (mem_ball_self hR)
  have hvsm : ContDiff ℝ ∞ (v : ℂ → ℂ) := v.property.contDiff
  have he : ∀ᶠ z in 𝓝 c, z ∈ ball c R ∧ b3Rest_dbar v z = 2 * g z := by
    filter_upwards [hv, isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz hzr
    refine ⟨hzr, ?_⟩
    rw [RiemannRochAna_dbar_normalization, hz 1]
    simp
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp he
  have hs : ball c ε ⊆ ball c R := fun z hz ↦ (hεs hz).1
  obtain ⟨F, hF, hFe⟩ := RiemannRochAna_weyl_sub_smooth hε (hu.mono_set hs) hvsm
    (fun ψ hψ hc hψs ↦ by
      rw [hw ψ hψ hc (hψs.trans hs), RiemannRochAna_integral_dbar_parts hvsm hψ hc]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by
        change (2 * g z) * ψ z = b3Rest_dbar v z * ψ z
        by_cases hz : z ∈ ball c ε
        · rw [(hεs hz).2]
        · have hzψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport
            (fun h ↦ hz (hψs h))
          rw [hzψ, mul_zero, mul_zero])
  exact ⟨ε / 2, by positivity, F, hF, hFe⟩

end RiemannRochAnaRegularity

section RiemannRochAnaGlue

open ContinuousAlternatingMap MeasureTheory
attribute [local instance] b3Forms_isManifold_real
variable [FiniteDimensional ℂ E] [T2Space C] [CompactSpace C]
  [MeasurableSpace E] [BorelSpace E] [hE1 : Fact (Module.finrank ℂ E = 1)]

/-- RiemannRochAna: local smooth representatives of a Hilbert form glue to a global smooth representative. -/
theorem RiemannRochAna_smooth_of_local (h : b3Rest_L2 E C)
    (hlocal : ∀ p : C, ∃ β : b3Rest_SF E C, ∃ U : Set C,
      IsOpen U ∧ p ∈ U ∧ ∀ φ : b3Rest_SF E C, tsupport φ.form ⊆ U →
        inner ℝ h (φ : b3Rest_L2 E C) = inner ℝ (β : b3Rest_L2 E C) φ) :
    ∃ α : b3Rest_SF E C, h = (α : b3Rest_L2 E C) := by
  choose β U hUo hpU hpair using hlocal
  have hcons : ∀ p q, ∀ x ∈ U p ∩ U q, (β p).form x = (β q).form x := by
    intro p q
    refine b3Rest_eq_of_inner_eq ((hUo p).inter (hUo q)) fun φ hφ ↦ ?_
    rw [← UniformSpace.Completion.inner_coe (β p) φ, ← hpair p φ (hφ.trans inter_subset_left),
      hpair q φ (hφ.trans inter_subset_right), UniformSpace.Completion.inner_coe]
  set α₀ : C → E [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦ (β p).form p
  have hloc : ∀ p, ∀ p' ∈ U p, α₀ p' = (β p).form p' := fun p p' hp' ↦
    hcons p' p p' ⟨hpU p', hp'⟩
  have hsm : b3Forms_IsSmooth α₀ := by
    intro x
    refine contDiffOn_of_locally_contDiffOn fun u hu ↦ ?_
    set p := (chartAt E x).symm u
    refine ⟨(chartAt E x).target ∩ (chartAt E x).symm ⁻¹' U p,
      (chartAt E x).continuousOn_symm.isOpen_inter_preimage (chartAt E x).open_target (hUo p),
      ⟨hu, hpU p⟩, ?_⟩
    refine ((β p).isSmooth x).mono inter_subset_left |>.congr fun u' hu' ↦ ?_
    simp only [b3Forms_loc, hloc p _ hu'.2.2]
  let α : b3Rest_SF E C := b3Rest_SF.mk α₀ hsm
  refine ⟨α, ?_⟩
  -- the pairings agree, by a partition of unity
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ U hUo
    (fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩)
  set S := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset
  have hρ0 : ∀ i ∉ S, ∀ z, ρ i z = 0 := by
    intro i hi z
    by_contra hz
    exact hi ((Set.Finite.mem_toFinset _).2 ⟨z, hz⟩)
  have hsum : ∀ z, ∑ i ∈ S, ρ i z = 1 := by
    intro z
    rw [← ρ.sum_eq_one (mem_univ z)]
    refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
    by_contra h'
    exact hi (hρ0 i h' z)
  have hall : ∀ φ : b3Rest_SF E C, inner ℝ h (φ : b3Rest_L2 E C) = inner ℝ (α : b3Rest_L2 E C) φ := by
    intro φ
    let piece : C → b3Rest_SF E C := fun i ↦
      b3Rest_SF.mk (b3Forms_smulFun (ρ i) φ.form) (φ.isSmooth.smulFun (ρ i).contMDiff)
    have hφsum : φ = ∑ i ∈ S, piece i := by
      refine b3Rest_SF.ext ?_
      rw [b3Rest_SF.form_sum]
      funext z
      simp only [piece, b3Rest_SF.form_mk, Finset.sum_apply, b3Forms_smulFun, ← Finset.sum_smul,
        hsum, one_smul]
    have hcoe : ((φ : b3Rest_SF E C) : b3Rest_L2 E C) = ∑ i ∈ S, ((piece i : b3Rest_SF E C) : b3Rest_L2 E C) := by
      conv_lhs => rw [hφsum]
      exact map_sum (UniformSpace.Completion.toCompl (α := b3Rest_SF E C)) _ _
    rw [hcoe, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsupp : tsupport (piece i).form ⊆ U i :=
      (b3Forms_tsupport_smulFun_subset_left _ _).trans (hρ i)
    rw [hpair i (piece i) hsupp, UniformSpace.Completion.inner_coe,
      UniformSpace.Completion.inner_coe, b3Rest_SF.inner_def, b3Rest_SF.inner_def, b3Rest_inner,
      b3Rest_inner]
    congr 1
    funext z
    by_cases hz : z ∈ U i
    · have hα : α.form z = (β i).form z := hloc i z hz
      simp only [b3Forms_wedgeForm, hα]
    · have hz0 : (piece i).form z = 0 := by
        have : z ∉ tsupport (ρ i) := fun h' ↦ hz (hρ i h')
        simp [piece, b3Forms_smulFun, image_eq_zero_of_notMem_tsupport this]
      rw [b3Rest_wedge_star_eq_zero hz0, b3Rest_wedge_star_eq_zero hz0]
  -- density
  set v := h - (α : b3Rest_L2 E C)
  have hv : ∀ w : b3Rest_L2 E C, inner ℝ v w = 0 := by
    intro w
    induction w using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    | ih φ => rw [inner_sub_left, hall φ, sub_self]
  have := hv v
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this

open Metric
open scoped ComplexConjugate

/-- RiemannRochAna: local almost-everywhere coefficients determine pairings on any smaller disc. -/
theorem RiemannRochAna_inner_eq_coefficient (D : b3Rest_Disc (E := E) C)
    (h : b3Rest_L2 E C) {r : ℝ} (hr : r ≤ D.r') {G : ℂ → ℂ}
    (hG : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) r → (D.restrL2 h : ℂ → ℂ) z = G z)
    (φ : b3Rest_SF E C) (hφ : tsupport φ.form ⊆ b3Rest_reg hE1.out D.q r) :
    inner ℝ h (φ : b3Rest_L2 E C) =
      ∫ z in Metric.ball 0 r, (G z * conj (b3Rest_coef hE1.out φ.form D.q z)).re := by
  have hsub : ball (0 : ℂ) r ⊆ ball 0 D.r' := ball_subset_ball hr
  have hreg : b3Rest_reg hE1.out D.q r ⊆ b3Rest_reg hE1.out D.q D.r' := by
    rintro p ⟨hp, w, hw, hw'⟩
    exact ⟨hp, w, hsub hw, hw'⟩
  rw [D.inner_eq_restrL2 h φ (hφ.trans hreg), D.re_inner_Lp]
  have hae : (fun z ↦ ((D.restrL2 h : ℂ → ℂ) z * conj ((D.restr φ : ℂ → ℂ) z)).re) =ᵐ[D.μ]
      fun z ↦ ((D.restrL2 h : ℂ → ℂ) z * conj (b3Rest_coef hE1.out φ.form D.q z)).re := by
    filter_upwards [D.restr_ae φ] with z hz
    rw [hz]
  rw [integral_congr_ae hae]
  have hzero : ∀ z ∈ ball (0 : ℂ) D.r' \ ball 0 r,
      ((D.restrL2 h : ℂ → ℂ) z * conj (b3Rest_coef hE1.out φ.form D.q z)).re = 0 := by
    rintro z ⟨hz, hz'⟩
    rw [D.coef_eq_zero_of_notMem (fun hmem ↦ ?_), _root_.map_zero, mul_zero, Complex.zero_re]
    obtain ⟨-, w, hw, hw'⟩ := hφ hmem
    rw [(chartAt E D.q).right_inv (D.mem' (mem_ball_zero_iff.1 hz))] at hw'
    exact hz' (b3Rest_ζ_injective hE1.out D.q hw' ▸ hw)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub hzero]
  refine setIntegral_congr_ae measurableSet_ball ?_
  filter_upwards [hG] with z hz hzb
  rw [hz hzb]


/-- RiemannRochAna: a smooth local coefficient supplies a smooth form with the same local pairings. -/
theorem RiemannRochAna_local_of_coefficient (D : b3Rest_Disc (E := E) C)
    (h : b3Rest_L2 E C) {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ D.r')
    {G : ℂ → ℂ} (hGd : ContDiffOn ℝ ∞ G (ball 0 ρ))
    (hGae : ∀ᵐ z, z ∈ ball (0 : ℂ) ρ → (D.restrL2 h : ℂ → ℂ) z = G z) :
    ∃ β : b3Rest_SF E C, ∃ U : Set C, IsOpen U ∧ D.q ∈ U ∧
      ∀ φ : b3Rest_SF E C, tsupport φ.form ⊆ U →
        inner ℝ h (φ : b3Rest_L2 E C) = inner ℝ (β : b3Rest_L2 E C) φ := by
  have hE := hE1.out
  set p₀ := D.q
  set R := D.r
  have hρR : ρ < R := hρle.trans_lt D.lt
  have hR : ∀ z : ℂ, ‖z‖ < R → b3Rest_ζ hE p₀ z ∈ (chartAt E p₀).target := D.mem
  obtain ⟨g, hg, hgc, hgs, hg01, hg1⟩ := b3Rest_exists_bump (r₁ := ρ / 2) (r₂ := 3 * ρ / 4)
    (by positivity) (by linarith)
  have hgs' : tsupport g ⊆ ball 0 ρ := hgs.trans (ball_subset_ball (by linarith))
  set W : ℂ → ℂ := fun z ↦ (g z : ℂ) * G z
  have hW : ContDiff ℝ ∞ W := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) ρ
    · exact (Complex.ofRealCLM.contDiff.comp hg).contDiffAt.mul
        (hGd.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hz' : z ∉ tsupport g := fun h ↦ hz (hgs' h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
      simp only [W, hw, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
  set c := chartAt E p₀ p₀
  set ψ : E → ℂ := fun u ↦ (b3Rest_L hE).symm (u - c)
  have hψ : ContDiff ℝ ∞ ψ := (b3Rest_L hE).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  set A : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun u ↦ b3Rest_ell hE (W (ψ u))
  have hA : ContDiff ℝ ∞ A := (b3Rest_ell hE).contDiff.comp (hW.comp hψ)
  have hR' : ∀ z : ℂ, ‖z‖ < R → b3Rest_ζ hE p₀ z ∈ (chartAt E p₀).target := hR
  have hψζ : ∀ z, ψ (b3Rest_ζ hE p₀ z) = z := b3Rest_L_symm_ζ hE p₀
  have hζψ : ∀ u, b3Rest_ζ hE p₀ (ψ u) = u := fun u ↦ by
    show c + ψ u • b3Rest_e hE = u
    rw [← b3Rest_L_apply, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  have hζc : Continuous (b3Rest_ζ hE p₀) := by
    show Continuous fun z : ℂ ↦ c + z • b3Rest_e hE
    fun_prop
  -- support of `A`
  have hAsupp : tsupport A ⊆ b3Rest_ζ hE p₀ '' tsupport g := by
    refine closure_minimal (fun u hu ↦ ?_) (hgc.isCompact.image hζc).isClosed
    have hgu : g (ψ u) ≠ 0 := by
      intro h0
      apply hu
      simp [A, W, h0]
    exact ⟨ψ u, subset_closure hgu, hζψ u⟩
  have hAc : HasCompactSupport A :=
    (hgc.isCompact.image hζc).of_isClosed_subset (isClosed_tsupport _) hAsupp
  have hAt : tsupport A ⊆ (chartAt E p₀).target := by
    refine hAsupp.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hR z (by have := mem_ball_zero_iff.1 (hgs' hz); linarith)
  let β : b3Rest_SF E C := b3Rest_SF.mk (b3Rest_ofLoc p₀ A) (b3Rest_isSmooth_ofLoc p₀ hA hAc hAt)
  have hlocβ : ∀ u ∈ (chartAt E p₀).target, b3Forms_loc β.form p₀ u = A u := fun u hu ↦
    b3Rest_loc_ofLoc_self p₀ A hu
  have hcoefβ : ∀ z : ℂ, ‖z‖ < R → b3Rest_coef hE β.form p₀ z = W z := by
    intro z hz
    rw [b3Rest_coef, hlocβ (b3Rest_ζ hE p₀ z) (hR z hz)]
    simp only [A, hψζ]
    exact b3Rest_ell_coef hE (W z)
  -- the open set `U`
  have hregeq : ∀ r, b3Rest_reg hE p₀ r = (chartAt E p₀).source ∩ chartAt E p₀ ⁻¹' (ψ ⁻¹' ball 0 r) := by
    intro r
    ext p
    simp only [b3Rest_reg, mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hp, z, hz, hzp⟩
      exact ⟨hp, by rw [← hzp, hψζ]; exact hz⟩
    · rintro ⟨hp, hpz⟩
      exact ⟨hp, ψ (chartAt E p₀ p), hpz, hζψ _⟩
  refine ⟨β, b3Rest_reg hE p₀ (ρ / 2), ?_, ?_, ?_⟩
  · rw [hregeq]
    exact (chartAt E p₀).continuousOn.isOpen_inter_preimage (chartAt E p₀).open_source
      (isOpen_ball.preimage hψ.continuous)
  · rw [hregeq]
    refine ⟨mem_chart_source E p₀, ?_⟩
    simp [ψ, c, hρ0]
  · intro φ hφ
    have hsub : b3Rest_reg hE p₀ (ρ / 2) ⊆ b3Rest_reg hE p₀ ρ := by
      rintro p ⟨hp, w, hw, hw'⟩
      exact ⟨hp, w, ball_subset_ball (by linarith) hw, hw'⟩
    have h1 := RiemannRochAna_inner_eq_coefficient D h hρle hGae φ (hφ.trans hsub)
    rw [h1, UniformSpace.Completion.inner_coe, b3Rest_SF.inner_def,
      b3Rest_inner_eq_disc hE β.isSmooth φ.isSmooth p₀
        (fun z hz ↦ hR z (by linarith)) (hφ.trans hsub)]
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [hcoefβ z (by have := mem_ball_zero_iff.1 hz; linarith)]
    by_cases hz2 : z ∈ ball (0 : ℂ) (ρ / 2)
    · simp only [W, hg1 z (ball_subset_closedBall hz2), Complex.ofReal_one, one_mul]
      rfl
    · rw [D.coef_eq_zero_of_notMem (z := z) (φ := φ.form) (fun hmem ↦ ?_)]
      · simp
      obtain ⟨-, w, hw, hw'⟩ := hφ hmem
      have hw2 : b3Rest_ζ hE p₀ w = chartAt E p₀ ((chartAt E p₀).symm (b3Rest_ζ hE p₀ z)) := hw'
      rw [(chartAt E p₀).right_inv (hR' z (by have := mem_ball_zero_iff.1 hz; linarith))] at hw2
      exact hz2 (b3Rest_ζ_injective hE p₀ hw2 ▸ hw)

/-- RiemannRochAna: smooth weak chart equations give a smooth global Hilbert representative. -/
theorem RiemannRochAna_smooth_of_weak_chart_equations (h : b3Rest_L2 E C)
    (hw : ∀ p : C, ∃ D : b3Rest_Disc (E := E) C, D.q = p ∧ ∃ g : ℂ → ℂ,
      ContDiffOn ℝ ∞ g (ball 0 D.r') ∧
      ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball 0 D.r' →
        (∫ z, (D.restrL2 h : ℂ → ℂ) z * b3Rest_dbar ψ z) =
          -∫ z, (2 * g z) * ψ z) :
    ∃ α : b3Rest_SF E C, h = (α : b3Rest_L2 E C) := by
  apply RiemannRochAna_smooth_of_local h
  intro p
  obtain ⟨D, hDp, g, hg, hwg⟩ := hw p
  have hu : IntegrableOn (D.restrL2 h : ℂ → ℂ) (ball 0 D.r') :=
    (Lp.memLp (D.restrL2 h)).integrable one_le_two
  obtain ⟨r, hr, F, hF, he⟩ := RiemannRochAna_weyl_inhomogeneous D.pos hu hg hwg
  have hr' : 0 < min r D.r' := lt_min hr D.pos
  have hF' : ContDiffOn ℝ ∞ F (ball 0 (min r D.r')) :=
    hF.mono (ball_subset_ball (min_le_left _ _))
  have he' : ∀ᵐ z, z ∈ ball (0 : ℂ) (min r D.r') → (D.restrL2 h : ℂ → ℂ) z = F z := by
    filter_upwards [he] with z hz hzr
    exact hz (ball_subset_ball (min_le_left _ _) hzr)
  obtain ⟨β, U, hU, hDU, hpair⟩ :=
    RiemannRochAna_local_of_coefficient D h hr' (min_le_right _ _) hF' he'
  exact ⟨β, U, hU, hDp ▸ hDU, hpair⟩

/-- RiemannRochAna: real test derivatives recover the exact and coexact Hilbert pairings. -/
theorem RiemannRochAna_weak_pairings (D : b3Rest_Disc (E := E) C)
    (h : b3Rest_L2 E C) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ ball 0 D.r') :
    ∃ hFs : b3Rest_SmoothFun (E := E) (b3Rest_cfun hE1.out D.q g),
      (∫ z in ball 0 D.r', (D.restrL2 h : ℂ → ℂ) z *
        b3Rest_dbar (fun w ↦ (g w : ℂ)) z).re =
          inner ℝ h ((b3Rest_dSF hFs : b3Rest_SF E C) : b3Rest_L2 E C) ∧
      (∫ z in ball 0 D.r', (D.restrL2 h : ℂ → ℂ) z *
        b3Rest_dbar (fun w ↦ (g w : ℂ)) z).im =
          -inner ℝ h ((b3Rest_sdSF hFs : b3Rest_SF E C) : b3Rest_L2 E C) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hr' : ∀ z : ℂ, ‖z‖ < D.r' → b3Rest_ζ hE1.out D.q z ∈ (chartAt E D.q).target :=
    fun z hz ↦ D.mem' hz
  have hFs : b3Rest_SmoothFun (E := E) (b3Rest_cfun hE1.out D.q g) :=
    b3Rest_smoothFun_cfun hE1.out D.q hg hgc fun z hz ↦ hr' z (mem_ball_zero_iff.1 (hgs hz))
  have hFreg : tsupport (b3Rest_cfun hE1.out D.q g) ⊆ b3Rest_reg hE1.out D.q D.r' :=
    b3Rest_tsupport_cfun_reg hE1.out D.q hgc hgs hr'
  have hdreg : tsupport (b3Rest_dSF hFs).form ⊆ b3Rest_reg hE1.out D.q D.r' :=
    (b3Forms_tsupport_d_subset _).trans ((b3Rest_Disc.tsupport_fun_subset _).trans hFreg)
  have hsdreg : tsupport (b3Rest_sdSF hFs).form ⊆ b3Rest_reg hE1.out D.q D.r' :=
    (b3Rest_Disc.tsupport_star_subset _).trans hdreg
  have h1 := D.inner_eq_restrL2 h (b3Rest_dSF hFs) hdreg
  have h2 := D.inner_eq_restrL2 h (b3Rest_sdSF hFs) hsdreg
  rw [D.re_inner_Lp] at h1 h2
  set u := (D.restrL2 h : ℂ → ℂ)
  have hcd : ∀ z ∈ ball (0 : ℂ) D.r', b3Rest_coef hE1.out (b3Rest_dSF hFs).form D.q z =
      conj (b3Rest_dbar (fun w ↦ (g w : ℂ)) z) := by
    intro z hz
    rw [b3Rest_Disc.dbar_ofReal hgd]
    simp only [b3Rest_dSF, b3Rest_SF.form_mk]
    rw [b3Rest_coef_d_cfun hE1.out D.q hgd hFs (hr' z (mem_ball_zero_iff.1 hz))]
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hcsd : ∀ z ∈ ball (0 : ℂ) D.r', b3Rest_coef hE1.out (b3Rest_sdSF hFs).form D.q z =
      -Complex.I * conj (b3Rest_dbar (fun w ↦ (g w : ℂ)) z) := by
    intro z hz
    simp only [b3Rest_sdSF, b3Rest_SF.form_mk]
    rw [b3Rest_coef_star hE1.out _ D.q (hr' z (mem_ball_zero_iff.1 hz)), ← hcd z hz]
    rfl
  have hint := D.integrable_mul_dbar h hg hgc
  set W := ∫ z in ball 0 D.r', u z * b3Rest_dbar (fun w ↦ (g w : ℂ)) z
  refine ⟨hFs, ?_, ?_⟩
  · rw [h1]
    have hir := integral_re hint
    simp only [RCLike.re_to_complex] at hir
    change W.re = _
    rw [show W = ∫ z, u z * b3Rest_dbar (fun w ↦ (g w : ℂ)) z ∂D.μ from rfl, ← hir]
    refine integral_congr_ae ?_
    filter_upwards [D.restr_ae (b3Rest_dSF hFs), ae_restrict_mem measurableSet_ball] with z hz hzb
    rw [hz, hcd z hzb, Complex.conj_conj]
  · rw [h2, ← integral_neg]
    have hii := integral_im hint
    simp only [RCLike.im_to_complex] at hii
    change W.im = _
    rw [show W = ∫ z, u z * b3Rest_dbar (fun w ↦ (g w : ℂ)) z ∂D.μ from rfl, ← hii]
    refine integral_congr_ae ?_
    filter_upwards [D.restr_ae (b3Rest_sdSF hFs), ae_restrict_mem measurableSet_ball] with z hz hzb
    rw [hz, hcsd z hzb]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_conj, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring

/-- RiemannRochAna: the exact projection has the real weak derivative of the original smooth form. -/
theorem RiemannRochAna_exact_weak_real (D : b3Rest_Disc (E := E) C)
    (a : b3Rest_SF E C) (e : b3Rest_L2 E C) (he : e ∈ b3Rest_Ex E C)
    (hae : (a : b3Rest_L2 E C) - e ∈ (b3Rest_Ex E C)ᗮ)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ ball 0 D.r') :
    (∫ z in ball 0 D.r', (D.restrL2 e : ℂ → ℂ) z * b3Rest_dbar (fun w ↦ (g w : ℂ)) z) =
      ((∫ z in ball 0 D.r', (D.restrL2 (a : b3Rest_L2 E C) : ℂ → ℂ) z *
        b3Rest_dbar (fun w ↦ (g w : ℂ)) z).re : ℂ) := by
  obtain ⟨hFs, her, hei⟩ := RiemannRochAna_weak_pairings D e hg hgc hgs
  obtain ⟨hFs', har, hai⟩ := RiemannRochAna_weak_pairings D (a : b3Rest_L2 E C) hg hgc hgs
  have hd : ((b3Rest_dSF hFs : b3Rest_SF E C) : b3Rest_L2 E C) ∈ b3Rest_Ex E C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hFs⟩, rfl⟩)
  have hsd : ((b3Rest_sdSF hFs : b3Rest_SF E C) : b3Rest_L2 E C) ∈ b3Rest_Co E C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hFs⟩, rfl⟩)
  have hsame := (Submodule.mem_orthogonal' _ _).1 hae _ hd
  rw [inner_sub_left, sub_eq_zero] at hsame
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    exact her.trans (hsame.symm.trans har.symm)
  · simp only [Complex.ofReal_im]
    rw [hei, b3Rest_Ex_inner_Co he hsd, neg_zero]

/-- RiemannRochAna: the plane derivative splits into its real and imaginary test functions. -/
theorem RiemannRochAna_dbar_split {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (z : ℂ) :
    b3Rest_dbar ψ z = b3Rest_dbar (fun w ↦ ((ψ w).re : ℂ)) z +
      Complex.I * b3Rest_dbar (fun w ↦ ((ψ w).im : ℂ)) z := by
  have h1s : ContDiff ℝ ∞ (fun z ↦ (ψ z).re) := Complex.reCLM.contDiff.comp hψ
  have h2s : ContDiff ℝ ∞ (fun z ↦ (ψ z).im) := Complex.imCLM.contDiff.comp hψ
  have hψe : ψ = (fun w ↦ ((ψ w).re : ℂ)) +
      Complex.I • (fun w ↦ ((ψ w).im : ℂ)) := by
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have hd1 : DifferentiableAt ℝ (fun w ↦ ((ψ w).re : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z ((h1s.differentiable (by simp)) z)
  have hd2 : DifferentiableAt ℝ (fun w ↦ ((ψ w).im : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z ((h2s.differentiable (by simp)) z)
  have hf : fderiv ℝ ψ z = fderiv ℝ (fun w ↦ ((ψ w).re : ℂ)) z +
      Complex.I • fderiv ℝ (fun w ↦ ((ψ w).im : ℂ)) z := by
    conv_lhs => rw [hψe]
    rw [fderiv_add hd1 (hd2.const_smul Complex.I), fderiv_const_smul hd2]
  simp only [b3Rest_dbar, hf, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- RiemannRochAna: exact projections pair with complex test derivatives through two real pairings. -/
theorem RiemannRochAna_exact_weak_complex (D : b3Rest_Disc (E := E) C)
    (a : b3Rest_SF E C) (e : b3Rest_L2 E C) (he : e ∈ b3Rest_Ex E C)
    (hae : (a : b3Rest_L2 E C) - e ∈ (b3Rest_Ex E C)ᗮ)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ ball 0 D.r') :
    (∫ z, (D.restrL2 e : ℂ → ℂ) z * b3Rest_dbar ψ z) =
      ((∫ z in ball 0 D.r', (D.restrL2 (a : b3Rest_L2 E C) : ℂ → ℂ) z *
        b3Rest_dbar (fun w ↦ ((ψ w).re : ℂ)) z).re : ℂ) +
      Complex.I * ((∫ z in ball 0 D.r', (D.restrL2 (a : b3Rest_L2 E C) : ℂ → ℂ) z *
        b3Rest_dbar (fun w ↦ ((ψ w).im : ℂ)) z).re : ℂ) := by
  have h1s : ContDiff ℝ ∞ (fun z ↦ (ψ z).re) := Complex.reCLM.contDiff.comp hψ
  have h2s : ContDiff ℝ ∞ (fun z ↦ (ψ z).im) := Complex.imCLM.contDiff.comp hψ
  have hts1 : tsupport (fun z ↦ (ψ z).re) ⊆ tsupport ψ :=
    tsupport_comp_subset (g := Complex.re) rfl ψ
  have hts2 : tsupport (fun z ↦ (ψ z).im) ⊆ tsupport ψ :=
    tsupport_comp_subset (g := Complex.im) rfl ψ
  have hc1 := hc.mono' ((subset_tsupport _).trans hts1)
  have hc2 := hc.mono' ((subset_tsupport _).trans hts2)
  have hzero : ∀ z ∉ ball (0 : ℂ) D.r',
      (D.restrL2 e : ℂ → ℂ) z * b3Rest_dbar ψ z = 0 := by
    intro z hz
    have hn : z ∉ tsupport ψ := fun h ↦ hz (hs h)
    simp [b3Rest_dbar, b3Rest_fderiv_eq_zero_of_notMem hn]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp only [RiemannRochAna_dbar_split hψ, mul_add]
  have i1 := D.integrable_mul_dbar e h1s hc1
  have i2 := D.integrable_mul_dbar e h2s hc2
  rw [integral_add i1 (by simpa only [mul_left_comm] using i2.const_mul Complex.I)]
  simp only [mul_left_comm ((D.restrL2 e : ℂ → ℂ) _) Complex.I]
  rw [integral_const_mul, RiemannRochAna_exact_weak_real D a e he hae h1s hc1 (hts1.trans hs),
    RiemannRochAna_exact_weak_real D a e he hae h2s hc2 (hts2.trans hs)]

/-- RiemannRochAna: smooth real forms have smooth complex chart coefficients. -/
theorem RiemannRochAna_coefficient_smooth (D : b3Rest_Disc (E := E) C)
    (a : b3Rest_SF E C) : ContDiffOn ℝ ∞ (b3Rest_coef hE1.out a.form D.q) (ball 0 D.r) := by
  have hζ : ContDiff ℝ ∞ (b3Rest_ζ hE1.out D.q) := by
    show ContDiff ℝ ∞ (fun z : ℂ ↦ chartAt E D.q D.q + z • b3Rest_e hE1.out)
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hl := (a.isSmooth D.q).comp hζ.contDiffOn
    (fun z hz ↦ D.mem z (mem_ball_zero_iff.mp hz))
  have hev (v : Fin 1 → E) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ v).contDiff.comp_contDiffOn hl
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hev _)).sub
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hev _)))

/-- RiemannRochAna: a chart coefficient extends smoothly from the smaller chart disc. -/
theorem RiemannRochAna_coefficient_extension (D : b3Rest_Disc (E := E) C)
    (a : b3Rest_SF E C) : ∃ A : ℂ → ℂ, ContDiff ℝ ∞ A ∧
      ∀ z ∈ ball (0 : ℂ) D.r', A z = b3Rest_coef hE1.out a.form D.q z := by
  obtain ⟨g, hg, hgc, hgs, hg01, hg1⟩ := b3Rest_exists_bump
    (r₁ := D.r') (r₂ := (D.r' + D.r) / 2) D.pos (by linarith [D.lt])
  have hgs' : tsupport g ⊆ ball (0 : ℂ) D.r :=
    hgs.trans (ball_subset_ball (by linarith [D.lt]))
  have hG := RiemannRochAna_coefficient_smooth D a
  refine ⟨fun z ↦ (g z : ℂ) * b3Rest_coef hE1.out a.form D.q z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) D.r
    · exact (Complex.ofRealCLM.contDiff.comp hg).contDiffAt.mul
        (hG.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hz' : z ∉ tsupport g := fun h ↦ hz (hgs' h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
      simp [hw]
  · intro z hz
    dsimp only
    rw [hg1 z (ball_subset_closedBall hz), Complex.ofReal_one, one_mul]

/-- RiemannRochAna: smooth Hilbert coefficients have the classical integral pairing. -/
theorem RiemannRochAna_smooth_coefficient_pairing (D : b3Rest_Disc (E := E) C)
    (a : b3Rest_SF E C) {A : ℂ → ℂ}
    (hA : ∀ z ∈ ball (0 : ℂ) D.r', A z = b3Rest_coef hE1.out a.form D.q z)
    {ψ : ℂ → ℂ} (hs : tsupport ψ ⊆ ball 0 D.r') :
    (∫ z in ball 0 D.r', (D.restrL2 (a : b3Rest_L2 E C) : ℂ → ℂ) z * b3Rest_dbar ψ z) =
      ∫ z, A z * b3Rest_dbar ψ z := by
  have hae : (D.restrL2 (a : b3Rest_L2 E C) : ℂ → ℂ) =ᵐ[D.μ] A := by
    have he : D.restrL2 (a : b3Rest_L2 E C) = D.restr a := D.restrL2_coe a
    rw [he]
    filter_upwards [D.restr_ae a, ae_restrict_mem measurableSet_ball] with z hz hzb
    exact hz.trans (hA z hzb).symm
  rw [integral_congr_ae (hae.mono fun z hz ↦ congrArg (fun w ↦ w * b3Rest_dbar ψ z) hz)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hn : z ∉ tsupport ψ := fun h ↦ hz (hs h)
  simp [b3Rest_dbar, b3Rest_fderiv_eq_zero_of_notMem hn]

/-- RiemannRochAna: the real pairing of a smooth coefficient is its real divergence against the test function. -/
theorem RiemannRochAna_real_parts {A : ℂ → ℂ} (hA : ContDiff ℝ ∞ A)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (((∫ z, A z * b3Rest_dbar (fun w ↦ (g w : ℂ)) z).re : ℝ) : ℂ) =
      -∫ z, ((b3Rest_dbar A z).re : ℂ) * (g z : ℂ) := by
  have hgc : HasCompactSupport (fun w ↦ (g w : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) rfl
  have hgs : ContDiff ℝ ∞ (fun w ↦ (g w : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  rw [RiemannRochAna_integral_dbar_parts hA hgs hgc, Complex.neg_re, Complex.ofReal_neg]
  congr 1
  have hd : Continuous (b3Rest_dbar A) :=
    ((hA.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (continuous_const.mul ((hA.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hi : Integrable (fun z ↦ b3Rest_dbar A z * (g z : ℂ)) :=
    (hd.mul hgs.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hr := integral_re hi
  simp only [RCLike.re_to_complex] at hr
  rw [← hr]
  calc
    _ = ∫ z, ((b3Rest_dbar A z * (g z : ℂ)).re : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (μ := volume)
        (f := fun z ↦ (b3Rest_dbar A z * (g z : ℂ)).re)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by simp [Complex.mul_re]

/-- RiemannRochAna: the exact projection satisfies a smooth inhomogeneous chart equation. -/
theorem RiemannRochAna_exact_chart_equation (D : b3Rest_Disc (E := E) C)
    (a : b3Rest_SF E C) (e : b3Rest_L2 E C) (he : e ∈ b3Rest_Ex E C)
    (hae : (a : b3Rest_L2 E C) - e ∈ (b3Rest_Ex E C)ᗮ) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
      ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball 0 D.r' →
        (∫ z, (D.restrL2 e : ℂ → ℂ) z * b3Rest_dbar ψ z) =
          -∫ z, (2 * g z) * ψ z := by
  obtain ⟨A, hA, hAe⟩ := RiemannRochAna_coefficient_extension D a
  have hd : ContDiff ℝ ∞ (b3Rest_dbar A) :=
    ((hA.fderiv_right le_rfl).clm_apply contDiff_const).add
      (contDiff_const.mul ((hA.fderiv_right le_rfl).clm_apply contDiff_const))
  let G : ℂ → ℂ := fun z ↦ ((b3Rest_dbar A z).re : ℂ)
  have hG : ContDiff ℝ ∞ G :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hd)
  refine ⟨fun z ↦ G z / 2, hG.div_const _, ?_⟩
  intro ψ hψ hc hs
  have h1s : ContDiff ℝ ∞ (fun z ↦ (ψ z).re) := Complex.reCLM.contDiff.comp hψ
  have h2s : ContDiff ℝ ∞ (fun z ↦ (ψ z).im) := Complex.imCLM.contDiff.comp hψ
  have hts1 : tsupport (fun z ↦ (ψ z).re) ⊆ tsupport ψ :=
    tsupport_comp_subset (g := Complex.re) rfl ψ
  have hts2 : tsupport (fun z ↦ (ψ z).im) ⊆ tsupport ψ :=
    tsupport_comp_subset (g := Complex.im) rfl ψ
  have hc1 := hc.mono' ((subset_tsupport _).trans hts1)
  have hc2 := hc.mono' ((subset_tsupport _).trans hts2)
  have hs1 : tsupport (fun z ↦ ((ψ z).re : ℂ)) ⊆ ball 0 D.r' :=
    (tsupport_comp_subset (g := Complex.ofReal) rfl _).trans (hts1.trans hs)
  have hs2 : tsupport (fun z ↦ ((ψ z).im : ℂ)) ⊆ ball 0 D.r' :=
    (tsupport_comp_subset (g := Complex.ofReal) rfl _).trans (hts2.trans hs)
  rw [RiemannRochAna_exact_weak_complex D a e he hae hψ hc hs,
    RiemannRochAna_smooth_coefficient_pairing D a hAe hs1,
    RiemannRochAna_smooth_coefficient_pairing D a hAe hs2,
    RiemannRochAna_real_parts hA h1s hc1, RiemannRochAna_real_parts hA h2s hc2]
  have hi1 : Integrable (fun z ↦ G z * ((ψ z).re : ℂ)) :=
    (hG.continuous.mul (Complex.ofRealCLM.continuous.comp h1s.continuous)).integrable_of_hasCompactSupport
      (hc1.comp_left rfl).mul_left
  have hi2 : Integrable (fun z ↦ G z * ((ψ z).im : ℂ)) :=
    (hG.continuous.mul (Complex.ofRealCLM.continuous.comp h2s.continuous)).integrable_of_hasCompactSupport
      (hc2.comp_left rfl).mul_left
  change -(∫ z, G z * ((ψ z).re : ℂ)) + Complex.I * -(∫ z, G z * ((ψ z).im : ℂ)) = _
  rw [mul_neg, ← neg_add, ← integral_const_mul, ← integral_add hi1 (hi2.const_mul _)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    have hψz := Complex.re_add_im (ψ z)
    dsimp only
    rw [show 2 * (G z / 2) = G z by ring]
    calc
      _ = G z * (((ψ z).re : ℂ) + ((ψ z).im : ℂ) * Complex.I) := by ring
      _ = G z * ψ z := congrArg (fun w ↦ G z * w) hψz

/-- RiemannRochAna: an exact Hilbert projection of a smooth form has a smooth representative. -/
theorem RiemannRochAna_exact_projection_smooth
    (a : b3Rest_SF E C) (e : b3Rest_L2 E C) (he : e ∈ b3Rest_Ex E C)
    (hae : (a : b3Rest_L2 E C) - e ∈ (b3Rest_Ex E C)ᗮ) :
    ∃ α : b3Rest_SF E C, e = (α : b3Rest_L2 E C) := by
  apply RiemannRochAna_smooth_of_weak_chart_equations e
  intro p
  obtain ⟨R, hR0, hR⟩ := b3A_chart_radius (b3Rest_e hE1.out) (b3Rest_e_ne_zero hE1.out) p
  let D : b3Rest_Disc (E := E) C := ⟨p, R, R / 2, by positivity, by linarith, hR⟩
  obtain ⟨g, hg, hw⟩ := RiemannRochAna_exact_chart_equation D a e he hae
  exact ⟨D, rfl, g, hg.contDiffOn, hw⟩

/-- RiemannRochAna: a smooth member of the exact Hilbert subspace has zero exterior derivative. -/
theorem RiemannRochAna_exact_d_eq_zero (a : b3Rest_SF E C)
    (ha : (a : b3Rest_L2 E C) ∈ b3Rest_Ex E C) : b3Forms_d a.form = 0 := by
  apply b3Rest2_d_eq_zero_of_wedge_d hE1.out a.isSmooth
  intro g hg
  have hc : ((b3Rest_sdSF hg : b3Rest_SF E C) : b3Rest_L2 E C) ∈ b3Rest_Co E C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hg⟩, rfl⟩)
  have hi := b3Rest_Ex_inner_Co ha hc
  rw [UniformSpace.Completion.inner_coe, b3Rest_SF.inner_def, b3Rest_inner] at hi
  change b3Forms_integral (b3Rest_b hE1.out)
    (b3Forms_wedgeForm a.form (b3Forms_star (b3Forms_star (b3Forms_d (b3Forms_fun g))))) = 0 at hi
  rw [b3Forms_star_star] at hi
  have he : b3Forms_wedgeForm a.form (-b3Forms_d (b3Forms_fun (E := E) g)) =
      b3Forms_wedgeForm (b3Forms_d (b3Forms_fun (E := E) g)) a.form := by
    funext z
    simp only [b3Forms_wedgeForm, Pi.neg_apply]
    rw [show -b3Forms_d (b3Forms_fun (E := E) g) z = (-1 : ℝ) • b3Forms_d (b3Forms_fun g) z by
      exact (neg_one_smul ℝ _).symm, b3Forms_wedge_smul_right, b3Forms_wedge_comm]
    change (-1 : ℝ) • (-b3Forms_wedge (b3Forms_d (b3Forms_fun g) z) (a.form z)) = _
    simp only [smul_neg, neg_smul, one_smul, neg_neg]
  rwa [he] at hi

/-- RiemannRochAna: a smooth member of the coexact Hilbert subspace has zero exterior derivative after star. -/
theorem RiemannRochAna_coexact_star_d_eq_zero (a : b3Rest_SF E C)
    (ha : (a : b3Rest_L2 E C) ∈ b3Rest_Co E C) :
    b3Forms_d (b3Forms_star a.form) = 0 := by
  apply b3Rest2_d_eq_zero_of_wedge_d hE1.out a.isSmooth.star
  intro g hg
  have he : ((b3Rest_dSF hg : b3Rest_SF E C) : b3Rest_L2 E C) ∈ b3Rest_Ex E C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hg⟩, rfl⟩)
  have hi := b3Rest_Ex_inner_Co he ha
  rw [UniformSpace.Completion.inner_coe, b3Rest_SF.inner_def, b3Rest_inner] at hi
  exact hi

/-- RiemannRochAna: an exact Hilbert projection of a smooth form has a smooth potential. -/
theorem RiemannRochAna_exact_projection_potential [ConnectedSpace C]
    (a : b3Rest_SF E C) (e : b3Rest_L2 E C) (he : e ∈ b3Rest_Ex E C)
    (hae : (a : b3Rest_L2 E C) - e ∈ (b3Rest_Ex E C)ᗮ) :
    ∃ g : C → ℝ, ∃ hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g,
      e = ((b3Rest_dSF (b3Forms_isSmooth_fun hg) : b3Rest_SF E C) : b3Rest_L2 E C) := by
  obtain ⟨α, hα⟩ := RiemannRochAna_exact_projection_smooth a e he hae
  have hαe : (α : b3Rest_L2 E C) ∈ b3Rest_Ex E C := hα ▸ he
  obtain ⟨g, hg, hge⟩ := RiemannRochAna_primitive_of_exact α
    (RiemannRochAna_exact_d_eq_zero α hαe) hαe
  refine ⟨g, hg, hα.trans ?_⟩
  apply congrArg (fun β : b3Rest_SF E C ↦ (β : b3Rest_L2 E C))
  exact b3Rest_SF.ext hge.symm

/-- RiemannRochAna: star is a real linear operator on smooth real forms. -/
def RiemannRochAna_starSF : b3Rest_SF E C →ₗ[ℝ] b3Rest_SF E C where
  toFun a := b3Rest_SF.mk (b3Forms_star a.form) a.isSmooth.star
  map_add' a b := by
    apply b3Rest_SF.ext
    funext x
    exact (b3Forms_starL (E := E)).map_add (a.form x) (b.form x)
  map_smul' r a := by
    apply b3Rest_SF.ext
    funext x
    exact (b3Forms_starL (E := E)).map_smul r (a.form x)

/-- RiemannRochAna: applying star twice negates a smooth real form. -/
theorem RiemannRochAna_starSF_sq (a : b3Rest_SF E C) :
    RiemannRochAna_starSF (RiemannRochAna_starSF a) = -a :=
  b3Rest_SF.ext (b3Forms_star_star a.form)

/-- RiemannRochAna: a smooth coexact form has a smooth primitive after applying star. -/
theorem RiemannRochAna_coexact_primitive [ConnectedSpace C] (a : b3Rest_SF E C)
    (ha : (a : b3Rest_L2 E C) ∈ b3Rest_Co E C) :
    ∃ g : C → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g ∧
      b3Forms_d (b3Forms_fun (E := E) g) = b3Forms_star a.form := by
  obtain ⟨θ, g, hg, he⟩ := b3Rest_hodge a.isSmooth.star
    (RiemannRochAna_coexact_star_d_eq_zero a ha)
  let h : b3Rest_SF E C := b3Rest_SF.mk (b3Forms_reForm θ) (b3Forms_isSmooth_reForm θ)
  have he' : RiemannRochAna_starSF a = h + b3Rest_dSF hg := b3Rest_SF.ext he
  have hes := congrArg RiemannRochAna_starSF he'
  rw [RiemannRochAna_starSF_sq, map_add] at hes
  have hstar : (RiemannRochAna_starSF h : b3Rest_L2 E C) =
      RiemannRochAna_holRealL2 ((-Complex.I) • θ) := by
    apply congrArg (fun β : b3Rest_SF E C ↦ (β : b3Rest_L2 E C))
    apply b3Rest_SF.ext
    exact (b3Forms_star_reForm θ).trans (b3Forms_imForm_eq θ)
  have hsd : ((b3Rest_sdSF hg : b3Rest_SF E C) : b3Rest_L2 E C) ∈ b3Rest_Co E C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨_, hg⟩, rfl⟩)
  have hh : RiemannRochAna_holRealL2 ((-Complex.I) • θ) ∈ b3Rest_Co E C := by
    rw [← hstar]
    have hh' : RiemannRochAna_starSF h = -a - b3Rest_sdSF hg := by
      change -a = RiemannRochAna_starSF h + b3Rest_sdSF hg at hes
      exact eq_sub_of_add_eq hes.symm
    rw [hh', UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_neg]
    exact (b3Rest_Co E C).sub_mem ((b3Rest_Co E C).neg_mem ha) hsd
  have hθ : (-Complex.I) • θ = 0 := by
    apply RiemannRochAna_hilbert_quotient_injective
    rw [_root_.map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right hh)
  have hθ0 : θ = 0 := (smul_eq_zero.mp hθ).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  refine ⟨g, RiemannRochAna_contMDiff_of_smooth_fun hg, ?_⟩
  rw [hθ0, show b3Forms_reForm (0 : b3_HolForm E C) = 0 from rfl, zero_add] at he
  exact he.symm

/-- RiemannRochAna: every smooth real form is harmonic plus exact and coexact smooth differentials. -/
theorem RiemannRochAna_smooth_decomposition [ConnectedSpace C] (a : b3Rest_SF E C) :
    ∃ θ : b3_HolForm E C, ∃ u v : C → ℝ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v ∧
      a.form = b3Forms_reForm θ + b3Forms_d (b3Forms_fun (E := E) u) -
        b3Forms_star (b3Forms_d (b3Forms_fun (E := E) v)) := by
  obtain ⟨e, he, c, hc, h, hd, hsd, hae⟩ := RiemannRochAna_hilbert_decomposition (a : b3Rest_L2 E C)
  let θ := b3Forms_harmonicHol hE1.out ⟨h.isSmooth, hd, hsd⟩
  have hθ : RiemannRochAna_holRealL2 θ = (h : b3Rest_L2 E C) := by
    apply congrArg (fun t : b3Rest_SF E C ↦ (t : b3Rest_L2 E C))
    exact b3Rest_SF.ext (b3Forms_reForm_harmonicHol hE1.out _)
  have hhEx : (h : b3Rest_L2 E C) ∈ (b3Rest_Ex E C)ᗮ := by
    rw [← hθ]
    exact (RiemannRochAna_range_le_harmonic ⟨θ, rfl⟩).1
  have hcEx : c ∈ (b3Rest_Ex E C)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    rw [real_inner_comm]
    exact b3Rest_Ex_inner_Co hx hc
  have heperp : (a : b3Rest_L2 E C) - e ∈ (b3Rest_Ex E C)ᗮ := by
    have heq : (a : b3Rest_L2 E C) - e = c + h := by rw [hae]; abel
    rw [heq]
    exact (b3Rest_Ex E C)ᗮ.add_mem hcEx hhEx
  obtain ⟨α, hα⟩ := RiemannRochAna_exact_projection_smooth a e he heperp
  have hαe : (α : b3Rest_L2 E C) ∈ b3Rest_Ex E C := hα ▸ he
  obtain ⟨u, hu, hue⟩ := RiemannRochAna_primitive_of_exact α
    (RiemannRochAna_exact_d_eq_zero α hαe) hαe
  let γ : b3Rest_SF E C := a - α - h
  have hγ : (γ : b3Rest_L2 E C) = c := by
    simp only [γ, UniformSpace.Completion.coe_sub, ← hα]
    rw [hae]
    abel
  obtain ⟨v, hv, hve⟩ := RiemannRochAna_coexact_primitive γ (hγ.symm ▸ hc)
  have hγform : b3Forms_star (b3Forms_d (b3Forms_fun (E := E) v)) = -γ.form := by
    rw [hve, b3Forms_star_star]
  refine ⟨θ, u, v, hu, hv, ?_⟩
  have hr : b3Forms_reForm θ = h.form :=
    b3Forms_reForm_harmonicHol hE1.out ⟨h.isSmooth, hd, hsd⟩
  rw [hr, hue, hγform]
  change a.form = h.form + α.form - -(a.form - α.form - h.form)
  abel

/-- RiemannRochAna: the imaginary part of the Dolbeault differential of a real function is minus half its starred differential. -/
theorem RiemannRochAna_dbar_ofReal_im [ConnectedSpace C] (g : C → ℝ)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g) (x : C) (v : E) :
    (b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, v⟩).im =
      -(1 / 2 : ℝ) * b3Forms_star (b3Forms_d (b3Forms_fun (E := E) g)) x (fun _ ↦ v) := by
  let u : b4c_SmoothFun E C := ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg⟩
  let β : b4c_Smooth01 E C := ⟨b4c_dbar E C u, b4c_dbar_mem_aux u⟩
  have hi := RiemannRochAna_re01_I β x v
  change (b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, Complex.I • v⟩).re =
    (b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, v⟩).im at hi
  rw [← hi, RiemannRochAna_dbar_ofReal_re g hg, b3Forms_star, b3Forms_starPt_apply]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- RiemannRochAna: every smooth Dolbeault form is a conjugate holomorphic form plus a smooth Dolbeault differential. -/
theorem RiemannRochAna_dolbeault_decomposition [ConnectedSpace C] (β : b4c_Smooth01 E C) :
    ∃ θ : b3_HolForm E C, ∃ u : b4c_SmoothFun E C,
      β.1 = (fun p ↦ star (θ.1 p)) + b4c_dbar E C u := by
  let a : b3Rest_SF E C := b3Rest_SF.mk (RiemannRochAna_re01 β) (RiemannRochAna_re01_smooth β)
  obtain ⟨θ, f, g, hf, hg, he⟩ := RiemannRochAna_smooth_decomposition a
  let uf : b4c_SmoothFun E C := ⟨fun x ↦ (f x : ℂ), Complex.ofRealCLM.contMDiff.comp hf⟩
  let ug : b4c_SmoothFun E C := ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg⟩
  let u : b4c_SmoothFun E C := (2 : ℂ) • uf + (-2 * Complex.I) • ug
  refine ⟨θ, u, ?_⟩
  have hβ : β = RiemannRochAna_conjHol θ +
      (⟨b4c_dbar E C u, b4c_dbar_mem_aux u⟩ : b4c_Smooth01 E C) := by
    apply RiemannRochAna_re01_injective
    ext x v
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv]
    have hx := congrArg (fun α : C → E [⋀^Fin 1]→L[ℝ] ℝ ↦ α x (fun _ ↦ v 0)) he
    change (β.1 ⟨x, v 0⟩).re = (star (θ.1 ⟨x, v 0⟩) + b4c_dbar E C u ⟨x, v 0⟩).re
    rw [Complex.add_re]
    change (β.1 ⟨x, v 0⟩).re = (θ.1 ⟨x, v 0⟩).re + _
    dsimp only [u]
    simp only [Submodule.coe_add, Submodule.coe_smul]
    erw [RiemannRochAna_dbar_add ((2 : ℂ) • uf) ((-2 * Complex.I) • ug),
      RiemannRochAna_dbar_smul (2 : ℂ) uf, RiemannRochAna_dbar_smul (-2 * Complex.I) ug]
    change (β.1 ⟨x, v 0⟩).re = (θ.1 ⟨x, v 0⟩).re +
      ((2 : ℂ) * b4c_dbar E C (fun x ↦ (f x : ℂ)) ⟨x, v 0⟩ +
        (-2 * Complex.I) * b4c_dbar E C (fun x ↦ (g x : ℂ)) ⟨x, v 0⟩).re
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, zero_sub, neg_zero, mul_one, neg_mul, neg_neg]
    rw [RiemannRochAna_dbar_ofReal_re f hf, RiemannRochAna_dbar_ofReal_im g hg]
    change (β.1 ⟨x, v 0⟩).re = (θ.1 ⟨x, v 0⟩).re +
      b3Forms_d (b3Forms_fun (E := E) f) x (fun _ ↦ v 0) -
      b3Forms_star (b3Forms_d (b3Forms_fun (E := E) g)) x (fun _ ↦ v 0) at hx
    linarith
  exact congrArg Subtype.val hβ

/-- RiemannRochAna: conjugate holomorphic forms represent every smooth Dolbeault class. -/
theorem RiemannRochAna_holDolbeault_surjective [ConnectedSpace C] :
    Function.Surjective (RiemannRochAna_holDolbeault (E := E) (C := C)) := by
  intro q
  let P := (Submodule.span ℂ (b4c_dbar E C '' (b4c_SmoothFun E C : Set (C → ℂ)))).comap
    (b4c_Smooth01 E C).subtype
  obtain ⟨β, rfl⟩ := P.mkQ_surjective q
  obtain ⟨θ, u, he⟩ := RiemannRochAna_dolbeault_decomposition β
  refine ⟨θ, ?_⟩
  have hβ : β = RiemannRochAna_conjHol θ +
      (⟨b4c_dbar E C u, b4c_dbar_mem_aux u⟩ : b4c_Smooth01 E C) := Subtype.ext he
  change P.mkQ (RiemannRochAna_conjHol θ) = P.mkQ β
  rw [hβ, map_add]
  have hzero : P.mkQ ⟨b4c_dbar E C u, b4c_dbar_mem_aux u⟩ = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.subset_span ⟨u, u.property, rfl⟩
  rw [hzero, add_zero]

end RiemannRochAnaGlue

theorem b4c_dolbeault_finite_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) : Module.Finite ℂ (b4c_Dolbeault01 E C) ∧
      Module.finrank ℂ (b4c_Dolbeault01 E C) = Module.finrank ℂ (b3_HolForm E C) := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : Fact (Module.finrank ℂ E = 1) := ⟨hE⟩
  let e := LinearEquiv.ofBijective (RiemannRochAna_holDolbeault (E := E) (C := C))
    ⟨RiemannRochAna_holDolbeault_injective hE, RiemannRochAna_holDolbeault_surjective⟩
  letI := b3Forms_holForm_finiteDimensional_real (C := C) hE
  letI : Module.Finite ℝ (b4c_Dolbeault01 E C) := e.finiteDimensional
  refine ⟨Module.Finite.of_restrictScalars_finite ℝ ℂ _, ?_⟩
  have hh := Module.finrank_mul_finrank ℝ ℂ (b3_HolForm E C)
  have hd := Module.finrank_mul_finrank ℝ ℂ (b4c_Dolbeault01 E C)
  have he := e.finrank_eq
  simp only [Complex.finrank_real_complex] at hh hd
  omega

#print axioms b4c_dolbeault_finite_aux


#print axioms RiemannRochAna_smooth_decomposition
#print axioms RiemannRochAna_dolbeault_decomposition
#print axioms RiemannRochAna_holDolbeault_surjective
#print axioms RiemannRochAna_starSF
#print axioms RiemannRochAna_starSF_sq
#print axioms RiemannRochAna_coexact_primitive
#print axioms RiemannRochAna_exact_d_eq_zero
#print axioms RiemannRochAna_coexact_star_d_eq_zero
#print axioms RiemannRochAna_exact_projection_potential
#print axioms RiemannRochAna_real_parts
#print axioms RiemannRochAna_exact_chart_equation
#print axioms RiemannRochAna_exact_projection_smooth
#print axioms RiemannRochAna_coefficient_extension
#print axioms RiemannRochAna_smooth_coefficient_pairing
#print axioms RiemannRochAna_dbar_split
#print axioms RiemannRochAna_exact_weak_complex
#print axioms RiemannRochAna_exact_weak_real
#print axioms RiemannRochAna_coefficient_smooth
#print axioms RiemannRochAna_weak_pairings
#print axioms RiemannRochAna_integral_dbar_parts
#print axioms RiemannRochAna_integrable_mul_dbar
#print axioms RiemannRochAna_weyl_sub_smooth
#print axioms RiemannRochAna_dbar_normalization
#print axioms RiemannRochAna_weyl_inhomogeneous
#print axioms RiemannRochAna_smooth_of_local
#print axioms RiemannRochAna_inner_eq_coefficient
#print axioms RiemannRochAna_local_of_coefficient
#print axioms RiemannRochAna_smooth_of_weak_chart_equations


end HodgeLean.Foundations.Program
