module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralCocycleClasses

@[expose] public section

/-! Naturality of concrete cocycle representatives. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Taking the actual class of a cocycle commutes with a cochain map.
Source: Hatcher, Algebraic Topology, §3.1. -/
theorem cocycleClass_map {K L : CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : K ⟶ L) (n : ℕ) (φ : K.X n) (hφ : (K.sc n).g φ = 0)
    (hψ : (L.sc n).g (f.f n φ) = 0) :
    HomologicalComplex.homologyMap f n (cocycleClass K n φ hφ) =
      cocycleClass L n (f.f n φ) hψ := by
  let z := (K.sc n).moduleCatCyclesIso.inv ⟨φ, hφ⟩
  let w := (L.sc n).moduleCatCyclesIso.inv ⟨f.f n φ, hψ⟩
  have hz : K.iCycles n z = φ := by
    exact congrArg (fun g => g ⟨φ, hφ⟩)
      (ShortComplex.moduleCatCyclesIso_inv_iCycles (K.sc n))
  have hw : L.iCycles n w = f.f n φ := by
    exact congrArg (fun g => g ⟨f.f n φ, hψ⟩)
      (ShortComplex.moduleCatCyclesIso_inv_iCycles (L.sc n))
  have he : HomologicalComplex.cyclesMap f n z = w := by
    apply (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance
    calc
      _ = f.f n (K.iCycles n z) :=
        congrArg (fun g => g z) (HomologicalComplex.cyclesMap_i f n)
      _ = f.f n φ := congrArg (f.f n) hz
      _ = L.iCycles n w := hw.symm
  change HomologicalComplex.homologyMap f n (K.homologyπ n z) = L.homologyπ n w
  calc
    _ = L.homologyπ n (HomologicalComplex.cyclesMap f n z) :=
      congrArg (fun g => g z) (HomologicalComplex.homologyπ_naturality f n)
    _ = _ := congrArg (L.homologyπ n) he

#print axioms cocycleClass_map
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
