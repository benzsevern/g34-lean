module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Proof of the pulled-back chart for an analytic vertical map -/

public noncomputable section

open TopologicalSpace

namespace HodgeLean.Foundations.Library.Families.RelativeFibreExpPullbackChart

private theorem exists_ambient_vertical_chart {m r : ℕ}
    (a : Fin m → ℂ) (Φ : (Fin m → ℂ) × (Fin r → ℂ) → (Fin r → ℂ))
    (hΦ : AnalyticAt ℂ Φ (a, 0))
    (hvertical : HasFDerivAt (fun v ↦ Φ (a, v))
      (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0) :
    ∃ e : OpenPartialHomeomorph ((Fin m → ℂ) × (Fin r → ℂ)) ((Fin m → ℂ) × (Fin r → ℂ)),
      (a, 0) ∈ e.source ∧ (⇑e) = fun z ↦ (z.1, Φ z) := by
  let D := fderiv ℂ Φ (a, 0)
  let fst := ContinuousLinearMap.fst ℂ (Fin m → ℂ) (Fin r → ℂ)
  let snd := ContinuousLinearMap.snd ℂ (Fin m → ℂ) (Fin r → ℂ)
  let inl := ContinuousLinearMap.inl ℂ (Fin m → ℂ) (Fin r → ℂ)
  let inr := ContinuousLinearMap.inr ℂ (Fin m → ℂ) (Fin r → ℂ)
  let L := D.comp inl
  have hinr : HasFDerivAt inr inr 0 := inr.hasFDerivAt
  have hslice : HasFDerivAt (fun v ↦ (a, v)) inr 0 := by
    simpa only [inr, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      hinr.const_add (a, 0)
  have hvert : D.comp inr = ContinuousLinearMap.id ℂ (Fin r → ℂ) :=
    (hΦ.hasStrictFDerivAt.hasFDerivAt.comp (0 : Fin r → ℂ) hslice).fderiv.symm.trans
      hvertical.fderiv
  have hD (z : (Fin m → ℂ) × (Fin r → ℂ)) : L z.1 + z.2 = D z := by
    have h := D.comp_inl_add_comp_inr z
    change L z.1 + (D.comp inr) z.2 = D z at h
    rwa [hvert] at h
  let E := ContinuousLinearEquiv.equivOfInverse (fst.prod D) (fst.prod (snd - L.comp fst))
    (fun z ↦ by
      change (z.1, D z - L z.1) = z
      rw [← hD z]
      exact Prod.ext rfl (add_sub_cancel_left _ _))
    (fun z ↦ by
      change (z.1, D (z.1, z.2 - L z.1)) = z
      rw [← hD (z.1, z.2 - L z.1)]
      exact Prod.ext rfl ((add_comm _ _).trans (sub_add_cancel _ _)))
  have hs : HasStrictFDerivAt (fun z ↦ (z.1, Φ z)) (E : _ →L[ℂ] _) (a, 0) := by
    change HasStrictFDerivAt (fun z ↦ (z.1, Φ z)) (fst.prod D) (a, 0)
    exact fst.hasStrictFDerivAt.prodMk hΦ.hasStrictFDerivAt
  exact ⟨hs.toOpenPartialHomeomorph _, hs.mem_toOpenPartialHomeomorph_source,
    hs.toOpenPartialHomeomorph_coe⟩

#print axioms exists_ambient_vertical_chart

theorem exists_pullback_chart_of_analytic_vertical_map_aux
    {B : Type} [TopologicalSpace B] {m r : ℕ}
    (c : B → (Fin m → ℂ)) (hc : Continuous c) (b₀ : B)
    (Φ : (Fin m → ℂ) × (Fin r → ℂ) → (Fin r → ℂ))
    (hΦ : AnalyticAt ℂ Φ (c b₀, 0))
    (hvertical : HasFDerivAt (fun v ↦ Φ (c b₀, v))
      (ContinuousLinearMap.id ℂ (Fin r → ℂ)) 0)
    (W : Set (B × (Fin r → ℂ))) (hW : IsOpen W) (h₀ : (b₀, 0) ∈ W) :
    ∃ (U : Opens B) (_ : b₀ ∈ U)
      (e : OpenPartialHomeomorph (U × (Fin r → ℂ)) (U × (Fin r → ℂ))),
      (∀ b : U, (b, 0) ∈ e.source) ∧
      (∀ z ∈ e.source, ((z.1 : B), z.2) ∈ W) ∧
      Set.EqOn (fun z : U × (Fin r → ℂ) ↦ (z.1, Φ (c z.1, z.2))) e e.source ∧
      (∀ z ∈ e.target, (e.symm z).1 = z.1) := by
  obtain ⟨ambient, ha, hambient⟩ := exists_ambient_vertical_chart (c b₀) Φ hΦ hvertical
  have hforward (z : (Fin m → ℂ) × (Fin r → ℂ)) : ambient z = (z.1, Φ z) :=
    congrFun hambient z
  have hback {z : (Fin m → ℂ) × (Fin r → ℂ)} (hz : z ∈ ambient.target) :
      (ambient.symm z).1 = z.1 := by
    change ((ambient.symm z).1, Φ (ambient.symm z)).1 = z.1
    rw [← hforward (ambient.symm z), ambient.right_inv hz]
  let U : Opens B :=
    ⟨(fun b ↦ (c b, 0)) ⁻¹' ambient.source ∩ (fun b ↦ (b, 0)) ⁻¹' W,
      (ambient.open_source.preimage (hc.prodMk continuous_const)).inter
        (hW.preimage (continuous_id.prodMk continuous_const))⟩
  let f : U × (Fin r → ℂ) → (Fin m → ℂ) × (Fin r → ℂ) := fun z ↦ (c z.1, z.2)
  have hf : Continuous f :=
    ((hc.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd
  let forward (z : U × (Fin r → ℂ)) : U × (Fin r → ℂ) := (z.1, (ambient (f z)).2)
  let back (z : U × (Fin r → ℂ)) : U × (Fin r → ℂ) := (z.1, (ambient.symm (f z)).2)
  have hcomm (z : U × (Fin r → ℂ)) : f (forward z) = ambient (f z) :=
    Prod.ext (congrArg Prod.fst (hforward (f z))).symm rfl
  have hcomm_symm {z : U × (Fin r → ℂ)} (hz : f z ∈ ambient.target) :
      f (back z) = ambient.symm (f z) := Prod.ext (hback hz).symm rfl
  let pulled : OpenPartialHomeomorph (U × (Fin r → ℂ)) (U × (Fin r → ℂ)) :=
    { toFun := forward
      invFun := back
      source := f ⁻¹' ambient.source
      target := f ⁻¹' ambient.target
      map_source' := fun z hz ↦ show f (forward z) ∈ ambient.target from
        (hcomm z).symm ▸ ambient.map_source hz
      map_target' := fun z hz ↦ show f (back z) ∈ ambient.source from
        (hcomm_symm hz).symm ▸ ambient.map_target hz
      left_inv' := by
        intro z hz
        apply Prod.ext
        · rfl
        · change (ambient.symm (f (forward z))).2 = z.2
          rw [hcomm, ambient.left_inv hz]
      right_inv' := by
        intro z hz
        apply Prod.ext
        · rfl
        · change (ambient (f (back z))).2 = z.2
          rw [hcomm_symm hz, ambient.right_inv hz]
      open_source := ambient.open_source.preimage hf
      open_target := ambient.open_target.preimage hf
      continuousOn_toFun := continuous_fst.continuousOn.prodMk
        ((ambient.continuousOn.comp hf.continuousOn (fun _ hz ↦ hz)).snd)
      continuousOn_invFun := continuous_fst.continuousOn.prodMk
        ((ambient.symm.continuousOn.comp hf.continuousOn (fun _ hz ↦ hz)).snd) }
  let window : Set (U × (Fin r → ℂ)) := (fun z ↦ ((z.1 : B), z.2)) ⁻¹' W
  have hwindow : IsOpen window :=
    hW.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine ⟨U, ⟨ha, h₀⟩, pulled.restrOpen window hwindow, fun b ↦ b.property, ?_, ?_, ?_⟩
  · exact fun _ hz ↦ hz.2
  · intro z _
    exact Prod.ext rfl (congrArg Prod.snd (hforward (f z))).symm
  · intro z _
    rfl

#print axioms exists_pullback_chart_of_analytic_vertical_map_aux

end HodgeLean.Foundations.Library.Families.RelativeFibreExpPullbackChart
