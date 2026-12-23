module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic20Proofs

import HodgeLean.Foundations.AnalyticGermRemmertStein
import HodgeLean.Foundations.AnalyticDivisorAlgebraic12

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open Filter Topology Set
open HodgeLean.Foundations.AnalyticDivisorAlgebraic4
open HodgeLean.Foundations.AnalyticDivisorAlgebraic5

theorem a3b5_continuous_root_of_discr {n d : ℕ}
    (a : Fin d → (Fin n → ℂ) → ℂ) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (a j) x) (hf : ContinuousAt f x)
    (hroot : ∀ᶠ z in 𝓝 x, monicInLast a (z, f z) = 0)
    (hdiscr : weierstrassDiscr a x ≠ 0) : AnalyticAt ℂ f x := by
  classical
  obtain ⟨φ, hφ, hfac⟩ := spec_exists_root_graphs ha hdiscr
  have hselect : ∀ᶠ z in 𝓝 x, ∃ j, f z = φ j z := by
    filter_upwards [hroot, hfac] with z hz hzφ
    rw [hzφ.1] at hz
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
    exact ⟨j, sub_eq_zero.mp hj⟩
  obtain ⟨i, hi⟩ := hselect.self_of_nhds
  have havoid : ∀ᶠ z in 𝓝 x, ∀ j, j ≠ i → f z ≠ φ j z := by
    apply eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h ↦ (h hji).elim
    · have hne : f x ≠ φ j x := by
        rw [hi]
        exact hfac.self_of_nhds.2 (Ne.symm hji)
      exact ((hf.sub (hφ j).continuousAt).eventually_ne
        (sub_ne_zero.mpr hne)).mono fun z hz _ ↦ sub_ne_zero.mp hz
  apply (hφ i).congr
  filter_upwards [hselect, havoid] with z hz hzavoid
  obtain ⟨j, hj⟩ := hz
  have hji : j = i := by_contra fun h ↦ hzavoid j h hj
  simpa only [hji] using hj.symm

#print axioms a3b5_continuous_root_of_discr

theorem a3b5_analyticAt_of_continuous_off_hypersurface {n : ℕ}
    (D f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ)
    (hD : AnalyticAt ℂ D x) (hnz : ¬ ∀ᶠ z in 𝓝 x, D z = 0)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (ha : ∀ᶠ z in 𝓝 x, D z ≠ 0 → AnalyticAt ℂ f z) : AnalyticAt ℂ f x := by
  cases n with
  | zero =>
    haveI : Subsingleton (Fin 0 → ℂ) := ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
    have hx : D x ≠ 0 := fun hx ↦
      hnz (Eventually.of_forall fun z ↦ (congrArg D (Subsingleton.elim z x)).trans hx)
    exact ha.self_of_nhds hx
  | succ n =>
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hD.eventually_analyticAt.and (hf.and (ha.and
        (hf.self_of_nhds.norm.eventually (gt_mem_nhds (lt_add_one ‖f x‖))))))
    have hDball : AnalyticOnNhd ℂ D (Metric.ball x r) := fun z hz ↦ (hball z hz).1
    have hgp : @Filter.Germ.ofFun (Fin (n + 1) → ℂ) ℂ (𝓝 x) D ≠ 0 :=
      fun h ↦ hnz (Filter.Germ.coe_eq.mp h)
    obtain ⟨F, hF, -, -, hUnique⟩ := HodgeLean.Foundations.adim8_hypersurface_extension
      n (Metric.ball x r) Metric.isOpen_ball D f hDball
      (fun z hz hzero ↦
        HodgeLean.Foundations.AnalyticDivisorAlgebraic12.spec_germ_ne_zero_of_preconnected
          D (Metric.ball x r) Metric.isOpen_ball (convex_ball x r).isPreconnected
          hDball x z (Metric.mem_ball_self hr) hz hgp (Filter.Germ.coe_eq.mpr hzero))
      (fun z hz ↦ (hball z hz.1).2.2.1 hz.2)
      (‖f x‖ + 1) (fun z hz ↦ (hball z hz.1).2.2.2.le)
    exact (hF x (Metric.mem_ball_self hr)).congr
      (mem_of_superset (Metric.ball_mem_nhds x hr) (fun z hz ↦
        (hUnique f (fun y hy ↦ (hball y hy).2.1.continuousWithinAt)
          (fun _ _ ↦ rfl) hz).symm))

#print axioms a3b5_analyticAt_of_continuous_off_hypersurface

theorem a3b5_continuous_root_of_discr_germ {n d : ℕ}
    (a : Fin d → (Fin n → ℂ) → ℂ) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (a j) x)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hroot : ∀ᶠ z in 𝓝 x, monicInLast a (z, f z) = 0)
    (hdiscr : ¬ ∀ᶠ z in 𝓝 x, weierstrassDiscr a z = 0) : AnalyticAt ℂ f x := by
  apply a3b5_analyticAt_of_continuous_off_hypersurface (weierstrassDiscr a) f x
    (spec_analyticAt_weierstrassDiscr ha) hdiscr hf
  filter_upwards [eventually_all.mpr (fun j ↦ (ha j).eventually_analyticAt), hf,
    hroot.eventually_nhds] with z hza hzf hzroot
  exact fun hzD ↦ a3b5_continuous_root_of_discr a f z hza hzf hzroot hzD

#print axioms a3b5_continuous_root_of_discr_germ
end HodgeLean.Adapters
