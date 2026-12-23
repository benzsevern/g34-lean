module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoCont

@[expose] public section

noncomputable section
open Set Filter Topology
namespace HodgeLean.Foundations.Program

theorem PeriodDomainGeometryAst_hasDerivWithinAt_comp
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {a : ℝ → F →L[ℂ] G} {b : ℝ → E →L[ℂ] F}
    {a' : F →L[ℂ] G} {b' : E →L[ℂ] F} {s : Set ℝ} {t : ℝ}
    (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) :
    HasDerivWithinAt (fun w ↦ (a w).comp (b w))
      (a'.comp (b t) + (a t).comp b') s t := by
  simpa only [IsBoundedBilinearMap.deriv_apply, Function.comp_def, add_comm] using
    (PeriodDomainGeometryGeo_isBoundedBilinear_comp.hasFDerivAt (a t, b t)).comp_hasDerivWithinAt
      t (ha.prodMk hb)

/-- First variation of a moving frame projection along a fixed kernel, for real curves.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Chapter 0, §5. -/
theorem PeriodDomainGeometryAst_hasDerivWithinAt_frameProj
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {F : ℝ → X →L[ℂ] E} {F' : X →L[ℂ] E} {s : Set ℝ} {t : ℝ}
    (hF : HasDerivWithinAt F F' s t) (Λ : E →L[ℂ] X) (hΛF : Λ.comp (F t) = 1) :
    HasDerivWithinAt (fun w ↦ (F w).comp ((Ring.inverse (Λ.comp (F w))).comp Λ))
      ((1 - (F t).comp Λ).comp (F'.comp Λ)) s t := by
  have hM : HasDerivWithinAt (fun w ↦ Λ.comp (F w)) (Λ.comp F') s t := by
    simpa using PeriodDomainGeometryAst_hasDerivWithinAt_comp (hasDerivWithinAt_const t s Λ) hF
  have hI : HasDerivWithinAt (fun w ↦ Ring.inverse (Λ.comp (F w))) (-(Λ.comp F')) s t := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (X →L[ℂ] X)ˣ)
    rw [Units.val_one, ← hΛF] at h1
    have h := h1.comp_hasDerivWithinAt t hM
    simpa only [inv_one, Units.val_one, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, one_mul, mul_one, Function.comp_def] using h
  have h := PeriodDomainGeometryAst_hasDerivWithinAt_comp hF
    (PeriodDomainGeometryAst_hasDerivWithinAt_comp hI (hasDerivWithinAt_const t s Λ))
  convert h using 1
  have hinv : Ring.inverse (Λ.comp (F t)) = 1 := by rw [hΛF, Ring.inverse_one]
  rw [hinv]
  ext v
  simp [sub_eq_add_neg]

open scoped Classical in
/-- The derivative of an oblique projection when its range moves under a curve of operators.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Chapter 0, §5. -/
theorem PeriodDomainGeometryAst_hasDerivWithinAt_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (U : ℝ → Submodule ℂ E) (K : Submodule ℂ E)
    {T : ℝ → E →L[ℂ] E} {T' : E →L[ℂ] E} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hT : HasDerivWithinAt T T' s t) (hT0 : T t = 1)
    (hc : IsCompl (U t) K)
    (hcomp : ∀ᶠ w in 𝓝[s] t, IsCompl (U w) K)
    (hU : ∀ᶠ w in 𝓝[s] t, U w = (U t).map (T w : E →ₗ[ℂ] E)) (v : E) :
    HasDerivWithinAt
      (fun w ↦ if h : IsCompl (U w) K then (U w).projection K h v else 0)
      (T' ((U t).projection K hc v) - (U t).projection K hc (T' ((U t).projection K hc v)))
      s t := by
  classical
  let i : U t →L[ℂ] E := (U t).subtypeL
  let Λ : E →L[ℂ] U t := LinearMap.toContinuousLinearMap ((U t).projectionOnto K hc)
  let F : ℝ → U t →L[ℂ] E := fun w ↦ (T w).comp i
  have hF : HasDerivWithinAt F (T'.comp i) s t := by
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using
      PeriodDomainGeometryAst_hasDerivWithinAt_comp hT (hasDerivWithinAt_const t s i)
  have hFt : F t = i := by
    ext x
    change T t x = x
    rw [hT0]
    rfl
  have hΛF : Λ.comp (F t) = 1 := by
    rw [hFt]
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.projectionOnto_apply_left hc x
  have hM : ContinuousWithinAt (fun w ↦ Λ.comp (F w)) s t :=
    (PeriodDomainGeometryAst_hasDerivWithinAt_comp (hasDerivWithinAt_const t s Λ) hF).continuousWithinAt
  have hu : ∀ᶠ w in 𝓝[s] t, IsUnit (Λ.comp (F w)) :=
    hM (Units.isOpen.mem_nhds (by
      change IsUnit (Λ.comp (F t))
      rw [hΛF]
      exact isUnit_one))
  have hd := PeriodDomainGeometryAst_hasDerivWithinAt_frameProj hF Λ hΛF
  let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ
  have hdv := ev.hasFDerivAt.comp_hasDerivWithinAt t hd
  have heq : (fun w ↦ if h : IsCompl (U w) K then (U w).projection K h v else 0) =ᶠ[𝓝[s] t]
      (fun w ↦ ev ((F w).comp ((Ring.inverse (Λ.comp (F w))).comp Λ))) := by
    filter_upwards [hcomp, hU, hu] with w hw hUw huw
    rw [dif_pos hw]
    apply PeriodDomainGeometryGeo_projection_eq_frame hw (F w) Λ _ _ huw v
    · change LinearMap.range ((T w : E →ₗ[ℂ] E).comp (U t).subtype) = U w
      rw [LinearMap.range_comp, Submodule.range_subtype, hUw]
    · exact Submodule.ker_projectionOnto hc
  have hdv' := hdv.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)
  convert hdv' using 1
  simp only [ev, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    hFt, i, Λ]
  rfl

theorem PeriodDomainGeometryAst_projection_map
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (e : E ≃ₗ[ℂ] F) {U K : Submodule ℂ E} (hc : IsCompl U K) (v : E) :
    (U.map e.toLinearMap).projection (K.map e.toLinearMap) (Submodule.isCompl_map e hc) (e v) =
      e (U.projection K hc v) := by
  have hv : v = U.projection K hc v + (v - U.projection K hc v) := by abel
  have hU : e (U.projection K hc v) ∈ U.map e.toLinearMap :=
    ⟨_, Submodule.projection_apply_mem hc v, rfl⟩
  have hK : e (v - U.projection K hc v) ∈ K.map e.toLinearMap :=
    ⟨_, Submodule.sub_projection_mem hc v, rfl⟩
  conv_lhs => rw [hv, map_add]
  rw [map_add, Submodule.projection_apply_of_mem_left _ hU,
    Submodule.projection_apply_of_mem_right _ hK, add_zero]

end HodgeLean.Foundations.Program
