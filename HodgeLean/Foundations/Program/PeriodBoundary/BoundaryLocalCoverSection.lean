module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistDescent

@[expose] public section


/-! # Local holomorphic sections of the actual product cover -/
noncomputable section
open Manifold
open scoped UpperHalfPlane ContDiff
namespace HodgeLean.Foundations.Program

/-- Every punctured-polydisc point has a jointly holomorphic local lift to
the actual product covering space in its specified complex coordinates.
Source: Ahlfors, Complex Analysis, ch. 3, §4.3; Schmid, Invent. Math. 22
(1973), §4, the product exponential cover. -/
theorem boundary_cover_local_section {n : ℕ} (u : boundary_punctured n) :
    ∃ W : Set (boundary_punctured n), IsOpen W ∧ u ∈ W ∧
      ∃ s : boundary_punctured n → boundary_upperDomain n,
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω s W ∧
        ∀ v ∈ W, boundary_cover n (fun j ↦ ⟨(s v).val j, (s v).property j⟩) = v := by
  let z := boundary_principalLift u
  let L := fun v : boundary_punctured n ↦ fun j : Fin n ↦
    PeriodDomainGeometryGeo_logChart (z j : ℂ) (v.val j)
  let S := fun j : Fin n ↦ {v : boundary_punctured n |
    v.val j * (Function.Periodic.qParam 1 (z j : ℂ))⁻¹ ∈ Complex.slitPlane}
  have hSo (j : Fin n) : IsOpen (S j) := Complex.isOpen_slitPlane.preimage
    (((continuous_apply j).comp continuous_subtype_val).mul continuous_const)
  have hLj (j : Fin n) : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
      (fun v ↦ L v j) (S j) := by
    intro v hv
    have hc : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
        (fun v : boundary_punctured n ↦ v.val j) v := by
      have hj : ContDiff ℂ ω (fun x : Fin n → ℂ ↦ x j) := by fun_prop
      exact hj.contMDiff.contMDiffAt.comp v contMDiff_subtype_val.contMDiffAt
    exact (((PeriodDomainGeometryGeo_analyticAt_logChart (z j : ℂ) hv).contDiffAt.contMDiffAt).comp v hc).contMDiffWithinAt
  let W := ⋂ j : Fin n, S j ∩ {v | 0 < (L v j).im}
  have hWo : IsOpen W := isOpen_iInter_of_finite fun j ↦
    (Complex.continuous_im.comp_continuousOn (hLj j).continuousOn).isOpen_inter_preimage
      (hSo j) isOpen_Ioi
  have hcoord (j : Fin n) : Function.Periodic.qParam 1 (z j : ℂ) = u.val j :=
    congrArg (fun v : boundary_punctured n ↦ v.val j) (boundary_cover_principalLift u)
  have hLu (j : Fin n) : L u j = (z j : ℂ) := by
    change PeriodDomainGeometryGeo_logChart (z j : ℂ) (u.val j) = _
    rw [← hcoord j]
    exact PeriodDomainGeometryGeo_logChart_qParam (by simp)
  have huW : u ∈ W := by
    refine Set.mem_iInter.mpr fun j ↦ ⟨?_, ?_⟩
    · change u.val j * _ ∈ Complex.slitPlane
      rw [← hcoord j]
      exact PeriodDomainGeometryGeo_mem_slitPlane (by simp)
    · change 0 < (L u j).im
      rw [hLu j]
      exact (z j).im_pos
  let s : boundary_punctured n → boundary_upperDomain n := fun v ↦
    ⟨fun j ↦ (UpperHalfPlane.ofComplex (L v j) : ℂ),
      fun j ↦ (UpperHalfPlane.ofComplex (L v j)).im_pos⟩
  have hL : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω L W :=
    contMDiffOn_pi_space.mpr fun j ↦ (hLj j).mono (fun _ hv ↦ (Set.mem_iInter.mp hv j).1)
  have hval : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Subtype.val ∘ s) W := by
    refine hL.congr fun v hv ↦ ?_
    funext j
    exact congrArg (fun w : ℍ ↦ (w : ℂ))
      (UpperHalfPlane.ofComplex_apply_of_im_pos (Set.mem_iInter.mp hv j).2)
  refine ⟨W, hWo, huW, s, ?_, ?_⟩
  · intro v hv
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (U := boundary_upperDomain n) s _ _).mp (hval v hv)
  · intro v hv
    apply Subtype.ext
    funext j
    change Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (L v j) : ℂ) = v.val j
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (Set.mem_iInter.mp hv j).2]
    exact PeriodDomainGeometryGeo_qParam_logChart (z j : ℂ) (norm_pos_iff.mp (v.property j).1)

#print axioms boundary_cover_local_section
end HodgeLean.Foundations.Program
