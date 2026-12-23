module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoSpeed

@[expose] public section


/-! # Joint continuity of holomorphic subspace families -/
noncomputable section
open Topology Manifold
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {H : Type*} [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "EV" => EuclideanSpace ℂ (Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)))

/-- Holomorphic local frames of a subspace family give continuous injective
frame operators in any complex manifold dimension.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5,
Grassmannian local frames; Huybrechts, Complex Geometry, §2.2. -/
theorem boundary_holomorphic_frame_continuous_data
    (Φ : B → Submodule ℂ (ℂ ⊗[ℚ] H)) {U : Set B} {b : B}
    (hb : b ∈ U) (hfam : d1_IsHolomorphicFamilyOn E Φ U) :
    ∃ (m : ℕ) (W : Set B) (F : B → EuclideanSpace ℂ (Fin m) →L[ℂ] EV),
      IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ ContinuousOn F W ∧
      (∀ z ∈ W, Function.Injective (F z)) ∧
      ∀ z ∈ W, LinearMap.range (F z : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EV) =
        (Φ z).map (d1b_euclid H).toLinearMap := by
  obtain ⟨W, hW, hbW, hWU, m, s, hs, hspan⟩ := hfam b hb
  let vec : B → Fin m → EV := fun z i ↦ d1b_euclid H (s i z)
  have he : ∀ x, d1b_euclid H x = (WithLp.linearEquiv 2 ℂ _).symm (d1_coord (ℂ ⊗[ℚ] H) x) :=
    fun _ ↦ rfl
  have hvec : ContinuousOn vec W := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hi := hs i
    rw [d1_IsHolomorphicOn] at hi
    have h := (LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ (ℂ ⊗[ℚ] H)) → ℂ)).symm.toLinearMap)).continuous.comp_continuousOn
      hi.continuousOn
    simpa [Function.comp_def, vec, he] using h
  let F : B → EuclideanSpace ℂ (Fin m) →L[ℂ] EV :=
    fun z ↦ PeriodDomainGeometryGeo_frameOp (vec z)
  have hFapp : ∀ z c, F z c = d1b_euclid H (∑ i, c i • s i z) := fun z c ↦ by
    simp [F, PeriodDomainGeometryGeo_frameOp_apply, vec, map_sum, map_smul]
  refine ⟨m, W, F, hW, hbW, hWU,
    PeriodDomainGeometryGeo_frameOp.continuous.comp_continuousOn hvec, ?_, ?_⟩
  · intro z hz
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hFapp, map_eq_zero_iff _ (d1b_euclid H).injective] at hc
    have h := Fintype.linearIndependent_iff.mp (hspan z hz).1 (fun i ↦ c i) hc
    ext i
    simpa using h i
  · intro z hz
    rw [← (hspan z hz).2]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨∑ i, c i • s i z, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), (hFapp z c).symm⟩
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      change F z (EuclideanSpace.single i 1) = _
      rw [hFapp]
      have hsum : ∑ j, (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin m)) j • s j z = s i z := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp
      rw [hsum]
      rfl

#print axioms boundary_holomorphic_frame_continuous_data

/-- Holomorphic subspace families have continuous orthogonal projections
jointly in every base dimension, through the injective-frame Gram formula.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5;
Kato, Perturbation Theory for Linear Operators, §I.6.8. -/
theorem boundary_holomorphic_projection_continuous
    (Φ : B → Submodule ℂ (ℂ ⊗[ℚ] H)) {U : Set B}
    (hfam : d1_IsHolomorphicFamilyOn E Φ U) :
    ContinuousOn (fun z ↦ d1b_proj (Φ z)) U := by
  intro b hb
  obtain ⟨m, W, F, hW, hbW, _, hF, hinj, hrange⟩ :=
    boundary_holomorphic_frame_continuous_data Φ hb hfam
  letI : CompleteSpace (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    FiniteDimensional.complete ℂ _
  have hFc : ContinuousAt F b := (hF b hbW).continuousAt (hW.mem_nhds hbW)
  have hAdj : ContinuousAt (fun z ↦ ContinuousLinearMap.adjoint (F z)) b :=
    ContinuousLinearMap.adjoint.continuousAt.comp hFc
  have hGram : ContinuousAt (fun z ↦ (ContinuousLinearMap.adjoint (F z)).comp (F z)) b :=
    hAdj.clm_comp hFc
  obtain ⟨u, hu⟩ := PeriodDomainGeometryGeo_isUnit_gramOp (hinj b hbW)
  have hInv : ContinuousAt
      (fun z ↦ Ring.inverse ((ContinuousLinearMap.adjoint (F z)).comp (F z))) b :=
    (NormedRing.inverse_continuousAt u).comp_of_eq hGram hu.symm
  have hP : ContinuousAt (fun z ↦ (F z).comp
      ((Ring.inverse ((ContinuousLinearMap.adjoint (F z)).comp (F z))).comp
        (ContinuousLinearMap.adjoint (F z)))) b :=
    hFc.clm_comp (hInv.clm_comp hAdj)
  refine (hP.congr ?_).continuousWithinAt
  filter_upwards [hW.mem_nhds hbW] with z hz
  have hp := PeriodDomainGeometryGeo_starProjection_range_frame (hinj z hz)
  simpa only [hrange z hz, d1b_proj] using hp.symm

#print axioms boundary_holomorphic_projection_continuous

/-- A flag family with holomorphic local frames is continuous in the
original projection topology in every complex base dimension.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5. -/
theorem boundary_holomorphic_flag_continuous
    (Φ : B → d1b_Flag H) {U : Set B}
    (hfam : ∀ p, d1_IsHolomorphicFamilyOn E (fun z ↦ Φ z p) U) :
    ContinuousOn Φ U := by
  intro b hb
  apply (Topology.IsInducing.induced (d1b_flagEmbedding H)).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro p
  exact boundary_holomorphic_projection_continuous (fun z ↦ Φ z p) (hfam p) b hb

#print axioms boundary_holomorphic_flag_continuous
end HodgeLean.Foundations.Program
