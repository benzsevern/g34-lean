module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHol

@[expose] public section


noncomputable section
open Module Set Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

set_option maxHeartbeats 400000 in
/-- The inverse-frame formula for oblique projections works for any complex parameter space. -/
theorem flag_graph_oblique_frame
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Φ : D → d1b_Flag V) {W : Set D} (hW : IsOpen W) {z₀ : D}
    (hz₀W : z₀ ∈ W) {r : ℤ} {K : Submodule ℂ EV}
    {m : ℕ} (s : Fin m → D → (ℂ ⊗[ℚ] V))
    (hs : ∀ i, AnalyticOnNhd ℂ (fun z ↦ d1_coord (ℂ ⊗[ℚ] V) (s i z)) W)
    (hspan : ∀ z ∈ W, LinearIndependent ℂ (fun i ↦ s i z) ∧
      Submodule.span ℂ (Set.range fun i ↦ s i z) = Φ z r)
    (hK : IsCompl ((Φ z₀ r).map (d1b_euclid V).toLinearMap) K) :
    ∃ E : D → (EV →L[ℂ] EV), (∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ E z) ∧
      (∀ᶠ z in 𝓝 z₀, ∀ h : IsCompl ((Φ z r).map (d1b_euclid V).toLinearMap) K,
        (((Φ z r).map (d1b_euclid V).toLinearMap).projection K h).toContinuousLinearMap = E z) ∧
      ∀ᶠ z in 𝓝 z₀, E z * E z = E z ∧
        LinearMap.range (E z : EV →ₗ[ℂ] EV) = (Φ z r).map (d1b_euclid V).toLinearMap := by
  set vec : D → Fin m → EV := fun z i ↦ d1b_euclid V (s i z)
  have hvecW : ∀ z ∈ W, DifferentiableAt ℂ vec z := by
    intro z hz
    refine differentiableAt_pi.mpr fun i ↦ ?_
    exact (LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ)).symm.toLinearMap)).differentiableAt.comp
      z (hs i z hz).differentiableAt
  set Fop : D → (EuclideanSpace ℂ (Fin m) →L[ℂ] EV) := fun z ↦ PeriodDomainGeometryGeo_frameOp (vec z)
  have hFopW : ∀ z ∈ W, DifferentiableAt ℂ Fop z := fun z hz ↦
    PeriodDomainGeometryGeo_frameOp.differentiableAt.comp z (hvecW z hz)
  have hFapp : ∀ z c, Fop z c = d1b_euclid V (∑ i, c i • s i z) := fun z c ↦ by
    simp [Fop, PeriodDomainGeometryGeo_frameOp_apply, vec, map_sum, map_smul]
  have hrange : ∀ z ∈ W, LinearMap.range (Fop z : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) =
      (Φ z r).map (d1b_euclid V).toLinearMap := by
    intro z hz
    have hsp := (hspan z hz).2
    rw [← hsp]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨∑ i, c i • s i z, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), (hFapp z c).symm⟩
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      change Fop z (EuclideanSpace.single i 1) = _
      rw [hFapp]
      have hsum : ∑ j, (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin m)) j • s j z =
          s i z := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp
      rw [hsum]
      rfl
  have hinj : Function.Injective (Fop z₀) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hFapp, map_eq_zero_iff _ (d1b_euclid V).injective] at hc
    have := Fintype.linearIndependent_iff.mp (hspan z₀ hz₀W).1 (fun i ↦ c i) hc
    ext i
    simpa using this i
  set U₀ := (Φ z₀ r).map (d1b_euclid V).toLinearMap
  set K' := K
  have hK' : IsCompl U₀ K' := hK
  set J := LinearEquiv.ofInjective (Fop z₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) hinj
  have hmem : ∀ v, U₀.projection K' hK' v ∈ LinearMap.range (Fop z₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) :=
    fun v ↦ by rw [hrange z₀ hz₀W]; exact Submodule.projection_apply_mem _ _
  set Λlin : EV →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun v ↦ J.symm ⟨U₀.projection K' hK' v, hmem v⟩
      map_add' := fun v w ↦ by rw [← map_add]; congr 1; ext; simp
      map_smul' := fun a v ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1; ext; simp }
  set Λ : EV →L[ℂ] EuclideanSpace ℂ (Fin m) := LinearMap.toContinuousLinearMap Λlin
  have hΛF : Λ.comp (Fop z₀) = 1 := by
    ext1 c
    show J.symm ⟨U₀.projection K' hK' (Fop z₀ c), hmem _⟩ = c
    have hc : Fop z₀ c ∈ U₀ := by
      show Fop z₀ c ∈ (Φ z₀ r).map (d1b_euclid V).toLinearMap
      rw [← hrange z₀ hz₀W]; exact LinearMap.mem_range_self _ c
    have : (⟨U₀.projection K' hK' (Fop z₀ c), hmem _⟩ :
        LinearMap.range (Fop z₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV)) = J c := by
      ext; simp [J, Submodule.projection_apply_of_mem_left hK' hc]
    rw [this, LinearEquiv.symm_apply_apply]
  have hker : LinearMap.ker (Λ : EV →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) = K' := by
    ext v
    rw [LinearMap.mem_ker]
    show J.symm ⟨U₀.projection K' hK' v, hmem v⟩ = 0 ↔ v ∈ K'
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mk_eq_zero, Submodule.projection_apply_eq_zero_iff]
  set E : D → (EV →L[ℂ] EV) := fun z ↦ (Fop z).comp ((Ring.inverse (Λ.comp (Fop z))).comp Λ)
  have hMW : ∀ z ∈ W, DifferentiableAt ℂ (fun z ↦ Λ.comp (Fop z)) z := fun z hz ↦
    (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin m)) EV (EuclideanSpace ℂ (Fin m)) Λ).differentiableAt.comp
      z (hFopW z hz)
  have hM : DifferentiableAt ℂ (fun z ↦ Λ.comp (Fop z)) z₀ := hMW z₀ hz₀W
  have hunits : ∀ᶠ z in 𝓝 z₀, IsUnit (Λ.comp (Fop z)) :=
    hM.continuousAt.eventually_mem (PeriodDomainGeometryGeo_isOpen_isUnit.mem_nhds
      (by rw [hΛF]; exact isUnit_one))
  refine ⟨E, ?_, ?_, ?_⟩
  · filter_upwards [hW.mem_nhds hz₀W, hunits] with z hz hu
    obtain ⟨u, hu⟩ := hu
    have hI : DifferentiableAt ℂ (fun z ↦ Ring.inverse (Λ.comp (Fop z))) z := by
      have h1 : AnalyticAt ℂ Ring.inverse (Λ.comp (Fop z)) := by
        rw [← hu]
        exact PeriodDomainGeometryGeo_analyticAt_inverse u
      exact h1.differentiableAt.comp z (hMW z hz)
    exact (hFopW z hz).clm_comp (hI.clm_comp (differentiableAt_const _))
  · filter_upwards [hW.mem_nhds hz₀W, hunits] with z hz hu h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change ((Φ z r).map (d1b_euclid V).toLinearMap).projection K h v = _
    rw [PeriodDomainGeometryGeo_projection_eq_frame _ (Fop z) Λ (hrange z hz) hker hu]
    rfl
  · filter_upwards [hW.mem_nhds hz₀W, hunits] with z hz hu
    obtain ⟨u, hu⟩ := hu
    have hinv : (Λ.comp (Fop z)).comp (Ring.inverse (Λ.comp (Fop z))) = 1 := by
      rw [← hu, Ring.inverse_unit]; exact u.mul_inv
    have hinv' : (Ring.inverse (Λ.comp (Fop z))).comp (Λ.comp (Fop z)) = 1 := by
      rw [← hu, Ring.inverse_unit]; exact u.inv_mul
    have hEF : (E z).comp (Fop z) = Fop z := by
      ext1 c
      have : Ring.inverse (Λ.comp (Fop z)) (Λ (Fop z c)) = c := by
        have := congrArg (fun T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) ↦ T c) hinv'
        simpa using this
      simp only [E, ContinuousLinearMap.comp_apply, this]
    refine ⟨?_, ?_⟩
    · show (E z).comp (E z) = E z
      conv_lhs => rw [show E z = (Fop z).comp ((Ring.inverse (Λ.comp (Fop z))).comp Λ) from rfl]
      rw [← ContinuousLinearMap.comp_assoc, hEF]
    · apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [← hrange z hz]
        exact ⟨_, rfl⟩
      · rw [← hrange z hz]
        rintro _ ⟨c, rfl⟩
        exact ⟨Fop z c, by
          change (E z).comp (Fop z) c = Fop z c
          rw [hEF]⟩

#print axioms flag_graph_oblique_frame
end HodgeLean.Foundations.Program
