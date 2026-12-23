module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHorizontalCurve
public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoVHS

@[expose] public section

/-! # Coordinate curves for Griffiths transversality on the actual cover -/
noncomputable section
open Topology Manifold
open scoped UpperHalfPlane TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

/-- Complex-coordinate holomorphy of the actual exponential coordinate curve.
Source: Schmid, Invent. Math. 22 (1973), §4; the exponential is entire. -/
theorem boundary_cover_slice_complex_holomorphic {n : ℕ} (a : Fin n → ℍ) (i : Fin n) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun u : ℂ ↦ boundary_cover n (Function.update a i (UpperHalfPlane.ofComplex u)))
      {u : ℂ | 0 < u.im} := by
  intro z hz
  exact (((boundary_cover_slice_holomorphic a i).contMDiffAt).comp z
    (UpperHalfPlane.contMDiffAt_ofComplex hz)).contMDiffWithinAt

#print axioms boundary_cover_slice_complex_holomorphic

/-- The actual lifted period map is horizontal on every coordinate slice.
Source: Griffiths III, Publ. Math. IHES 38 (1970), §1; Schmid, §4. -/
theorem boundary_lifted_slice_complex_horizontal {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ a : Fin n → ℍ) (i : Fin n) :
    d1_IsHorizontalOn ℂ
      (fun u : ℂ ↦ boundary_lifted V z₀ (Function.update a i (UpperHalfPlane.ofComplex u)))
      {u : ℂ | 0 < u.im} := by
  classical
  intro W₀ hW₀o hW₀up p σ hσ hσF b hb v
  let f := fun z : ℂ ↦ boundary_cover n (Function.update a i (UpperHalfPlane.ofComplex z))
  let w := Function.update a i (UpperHalfPlane.ofComplex b)
  have hbim : 0 < b.im := hW₀up hb
  have hf := boundary_cover_slice_complex_holomorphic a i
  have hcoord : ∀ z : ℂ, 0 < z.im → (f z).val i = Function.Periodic.qParam 1 z := by
    intro z hz
    simp only [f, boundary_cover, ContinuousMap.coe_mk, Function.update_self]
    exact PeriodDomainGeometryGeo_cover_ofComplex hz
  let R := fun y : boundary_punctured n ↦ PeriodDomainGeometryGeo_logChart b (y.val i)
  let S : Set (boundary_punctured n) :=
    {y | y.val i * (Function.Periodic.qParam 1 b)⁻¹ ∈ Complex.slitPlane}
  have hSo : IsOpen S := Complex.isOpen_slitPlane.preimage (by
    change Continuous (fun y : boundary_punctured n ↦ y.val i * _)
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
  have hR : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω R S := by
    intro y hy
    have hEval : ContDiff ℂ ω (fun z : Fin n → ℂ ↦ z i) := by fun_prop
    have hVal : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (fun z : boundary_punctured n ↦ z.val) y :=
      contMDiff_subtype_val.contMDiffAt
    have hc : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
        (fun y : boundary_punctured n ↦ y.val i) y :=
      hEval.contMDiff.contMDiffAt.comp y hVal
    exact (((PeriodDomainGeometryGeo_analyticAt_logChart b hy).contDiffAt.contMDiffAt).comp y hc).contMDiffWithinAt
  have hlog : ∀ z : ℂ, 0 < z.im → ‖z - b‖ < 1 / 2 → R (f z) = z := by
    intro z hz hzb
    change PeriodDomainGeometryGeo_logChart b ((f z).val i) = z
    rw [hcoord z hz]
    exact PeriodDomainGeometryGeo_logChart_qParam hzb
  have hbS : f b ∈ S := by
    change (f b).val i * _ ∈ Complex.slitPlane
    rw [hcoord b hbim]
    exact PeriodDomainGeometryGeo_mem_slitPlane (by simp)
  obtain ⟨U, hUo, hU, hbU, -⟩ :=
    d1per_exists_simplyConnected_nhds (Fin n → ℂ) isOpen_univ (Set.mem_univ (f b))
  let b₀ : U := ⟨f b, hbU⟩
  let D₀ := (U ∩ d1_chartDomain V U hU b₀ p 1) ∩ (S ∩ R ⁻¹' W₀)
  have hD₀o : IsOpen D₀ := (hUo.inter isOpen_interior).inter
    (hR.continuousOn.isOpen_inter_preimage hSo hW₀o)
  have hbD₀ : f b ∈ D₀ := by
    refine ⟨⟨hbU, d1_mem_chartDomain V U hU hUo b₀ p 1⟩, hbS, ?_⟩
    change R (f b) ∈ W₀
    rwa [hlog b hbim (by simp)]
  have hD₀S : D₀ ⊆ S := fun _ hy ↦ hy.2.1
  have hR₀ := hR.mono hD₀S
  have hfo : IsOpen ({z : ℂ | 0 < z.im} ∩ f ⁻¹' D₀) :=
    hf.continuousOn.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im) hD₀o
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.mp (hfo.inter hW₀o) b ⟨⟨hbim, hbD₀⟩, hb⟩
  let ε := min ε₁ (1 / 2)
  have hε : 0 < ε := lt_min hε₁ (by norm_num)
  let W := Metric.ball b ε
  have hWdata : ∀ z ∈ W, (0 < z.im ∧ f z ∈ D₀) ∧ z ∈ W₀ :=
    fun _ hz ↦ hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hWlog : ∀ z ∈ W, R (f z) = z := fun z hz ↦
    hlog z (hWdata z hz).1.1
      (lt_of_lt_of_le (mem_ball_iff_norm.mp hz) (min_le_right _ _))
  let D := D₀ ∩ R ⁻¹' W
  have hDo : IsOpen D := hR₀.continuousOn.isOpen_inter_preimage hD₀o Metric.isOpen_ball
  have hfD : Set.MapsTo f W D := fun z hz ↦ ⟨(hWdata z hz).1.2, by
    change R (f z) ∈ W
    rwa [hWlog z hz]⟩
  have hRW : Set.MapsTo R D W := fun _ hy ↦ hy.2
  let A := LinearEquiv.baseChange ℚ ℂ _ _ (boundary_referenceTransport V z₀ w)
  let σ' := fun z ↦ A.symm (σ z)
  have hσ' : d1_IsHolomorphicOn ℂ σ' W :=
    (d1per_isHolomorphicOn_linear ℂ A.symm.toLinearMap hσ).mono (fun z hz ↦ (hWdata z hz).2)
  have hσ'F : ∀ z ∈ W, σ' z ∈ d1_periodMap V U hU b₀ (f z) p := by
    intro z hz
    have hJ := (convex_ball b ε).isPathConnected (Metric.nonempty_ball.mpr hε)
    let δ := (hJ.joinedIn z hz b (Metric.mem_ball_self hε)).somePath
    have hδ : ∀ t, δ t ∈ W := (hJ.joinedIn z hz b (Metric.mem_ball_self hε)).somePath_mem
    let γu : Path (UpperHalfPlane.ofComplex z) (UpperHalfPlane.ofComplex b) :=
      { toFun := fun t ↦ ⟨δ t, (hWdata _ (hδ t)).1.1⟩
        continuous_toFun := UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr δ.continuous
        source' := by
          apply UpperHalfPlane.ext
          simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (hWdata z hz).1.1] using δ.source
        target' := by
          apply UpperHalfPlane.ext
          simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos hbim] using δ.target }
    have hq : Continuous (fun u : ℍ ↦ Function.update a i u) := by
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; exact continuous_id
      · simpa only [Function.update_of_ne hj] using
          (continuous_const : Continuous (fun _ : ℍ ↦ a j))
    let γ := γu.map hq
    have hγ : ∀ t, boundary_cover n (γ t) ∈ U := by
      intro t
      have hh := (hWdata _ (hδ t)).1.2.1.1
      change boundary_cover n (Function.update a i ⟨δ t, (hWdata _ (hδ t)).1.1⟩) ∈ U
      simpa only [f, UpperHalfPlane.ofComplex_apply_of_im_pos (hWdata _ (hδ t)).1.1] using hh
    have hmem := hσF z (hWdata z hz).2
    change σ z ∈ boundary_lifted V z₀ (Function.update a i (UpperHalfPlane.ofComplex z)) p at hmem
    rw [boundary_lifted_local_factor V z₀ U hU (hWdata z hz).1.2.1.1 hbU γ hγ p] at hmem
    obtain ⟨x, hx, hAx⟩ := hmem
    change A.symm (σ z) ∈ _
    rw [← hAx]
    change A.symm (A x) ∈ d1_periodMap V U hU b₀ (f z) p
    rw [A.symm_apply_apply]
    exact hx
  have hder := boundary_periodMap_curve_derivative V U hU hUo b₀ p W Metric.isOpen_ball
    D hDo (fun _ hy ↦ hy.1.1.1) (fun _ hy ↦ hy.1.1.2) σ' hσ' f
    (hf.mono (fun z hz ↦ (hWdata z hz).1.1)) R (hR₀.mono Set.inter_subset_left)
    hfD hRW hWlog hσ'F b (Metric.mem_ball_self hε) v
  have heq := boundary_lifted_local_factor V z₀ U hU hbU hbU (Path.refl w)
    (fun _ ↦ hbU) (p - 1)
  change d1_flatDeriv ℂ σ b v ∈ boundary_lifted V z₀ w (p - 1)
  rw [heq]
  refine ⟨d1_flatDeriv ℂ σ' b v, hder, ?_⟩
  change A (d1_flatDeriv ℂ (A.symm.toLinearMap ∘ σ) b v) = d1_flatDeriv ℂ σ b v
  rw [d1per_flatDeriv_linear ℂ A.symm.toLinearMap hW₀o hσ hb v]
  exact A.apply_symm_apply _

#print axioms boundary_lifted_slice_complex_horizontal
end HodgeLean.Foundations.Program
