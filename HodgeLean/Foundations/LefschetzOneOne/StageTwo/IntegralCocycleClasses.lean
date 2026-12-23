module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralFunctionalCochains

@[expose] public section

/-! Representatives of actual integral-module cohomology classes. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The actual abstract homology class of a concrete integral-module cocycle.
Source: Hatcher, Algebraic Topology, §3.1. -/
def cocycleClass (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (φ : K.X n) (hφ : (K.sc n).g φ = 0) : K.homology n :=
  K.homologyπ n ((K.sc n).moduleCatCyclesIso.inv ⟨φ, hφ⟩)

/-- Every abstract cohomology class has an actual cocycle representative.
Source: Hatcher, Algebraic Topology, §3.1. -/
theorem exists_cocycleClass (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.homology n) : ∃ φ hφ, cocycleClass K n φ hφ = a := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance a
  let φ := (K.sc n).moduleCatCyclesIso.hom z
  refine ⟨φ.val, φ.property, ?_⟩
  change K.homologyπ n ((K.sc n).moduleCatCyclesIso.inv
    ((K.sc n).moduleCatCyclesIso.hom z)) = a
  simpa using hz

#print axioms exists_cocycleClass
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
