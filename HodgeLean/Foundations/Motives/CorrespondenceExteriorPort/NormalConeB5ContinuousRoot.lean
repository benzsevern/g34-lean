module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5AnalyticRoot
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ReducedEquation

import all HodgeLean.Foundations.AnalyticDivisorAlgebraic6Proofs

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open Filter Topology
open HodgeLean.Foundations.AnalyticDivisorAlgebraic4
open HodgeLean.Foundations.AnalyticDivisorAlgebraic5

open private monicInLast_discr_not_zero_of_squareFreeAt
  from HodgeLean.Foundations.AnalyticDivisorAlgebraic6Proofs

theorem a3b5_continuous_root_of_regular_equation {n : ℕ}
    (F : (Fin n → ℂ) × ℂ → ℂ) (f : (Fin n → ℂ) → ℂ)
    (hF : AnalyticAt ℂ F 0)
    (hreg : analyticOrderAt (fun w : ℂ ↦ F (0, w)) 0 ≠ ⊤)
    (hf : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ContinuousAt f z) (hf0 : f 0 = 0)
    (hroot : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), F (z, f z) = 0) : AnalyticAt ℂ f 0 := by
  have hv : Tendsto (fun w : ℂ ↦ ((0 : Fin n → ℂ), w)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' 0 0 (by simp)
  have hnz : ¬ ∀ᶠ z in 𝓝 0, F z = 0 := fun h ↦
    hreg (analyticOrderAt_eq_top.mpr (hv.eventually h))
  obtain ⟨G, hG, hsq, hzero⟩ := a3b5_reduced_analytic_equation F hF hnz
  have hregG : analyticOrderAt (fun w : ℂ ↦ G (0, w)) 0 ≠ ⊤ := by
    intro htop
    apply hreg
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [hv.eventually hzero, analyticOrderAt_eq_top.mp htop] with w hw hw0
    exact hw.mpr hw0
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hregG
  obtain ⟨u, hu, hu0, a, ha, hfac⟩ := spec_weierstrass_preparation hG hd.symm
  have hsqP : IsSquareFreeAt (monicInLast a) 0 :=
    laneC_isSquareFreeAt_of_comp (ContinuousLinearEquiv.refl ℂ _) hsq hu hfac
  have hdiscr := monicInLast_discr_not_zero_of_squareFreeAt
    (fun j ↦ (ha j).1) (fun j ↦ (ha j).2) hsqP
  have ht : Tendsto (fun z : Fin n → ℂ ↦ (z, f z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, id_eq, hf0, Prod.mk_zero_zero] using
      (continuousAt_id (x := (0 : Fin n → ℂ))).prodMk hf.self_of_nhds
  apply a3b5_continuous_root_of_discr_germ a f 0 (fun j ↦ (ha j).1) hf _ hdiscr
  filter_upwards [hroot, ht.eventually hzero, ht.eventually hfac,
    ht.eventually (hu.continuousAt.eventually_ne hu0)] with z hz hzG hzfac hzu
  exact (mul_eq_zero.mp (hzfac.symm.trans (hzG.mp hz))).resolve_left hzu

#print axioms a3b5_continuous_root_of_regular_equation
end HodgeLean.Adapters
