module

public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalyticPolynomial

@[expose] public section

/-! # Units of the product analytic germ ring -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6

/-- A product analytic germ is a unit exactly when its value at the centre
is nonzero, with the reciprocal represented by an actual analytic function. -/
theorem productAnalyticGerm_isUnit_iff {n : ℕ} (g : ProductAnalyticGerm n) :
    IsUnit g ↔ g.1.value ≠ 0 := by
  constructor
  · intro h
    exact (h.map ((Filter.Germ.valueRingHom :
      Filter.Germ (nhds (0 : (Fin n → ℂ) × ℂ)) ℂ →+* ℂ).comp
        (productAnalyticGermSubring n).subtype)).ne_zero
  · obtain ⟨f, hf, hfg⟩ := g.2
    intro h
    have hf0 : f 0 ≠ 0 := by
      rwa [← hfg, Filter.Germ.value_ofFun] at h
    let k : ProductAnalyticGerm n :=
      ⟨↑(fun p => (f p)⁻¹), (fun p => (f p)⁻¹), hf.inv hf0, rfl⟩
    have hk : g * k = 1 := by
      apply Subtype.ext
      change g.1 * k.1 = 1
      rw [← hfg]
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [hf.continuousAt.eventually_ne hf0] with p hp
      exact mul_inv_cancel₀ hp
    exact isUnit_iff_exists_inv.mpr ⟨k, hk⟩

#print axioms productAnalyticGerm_isUnit_iff
end HodgeLean.Foundations.LefschetzOneOne
