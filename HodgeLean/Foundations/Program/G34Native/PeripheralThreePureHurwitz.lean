module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLocalThreePureHurwitz
public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeHurwitzCode
public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeWordReduction
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalClosureWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralTripleHurwitzInterval

@[expose] public section

/-! # Every pure Hurwitz word on three free generators as a finite interval word -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- All pure signed Hurwitz words on three free generators convert to interval
words avoiding the final sphere puncture.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, pure braid generators. -/
theorem peripheral_three_pure_hurwitz_intervals (w : List (PeripheralHurwitzLetter 3))
    (hp : peripheralHurwitzPermutation w = Equiv.refl _) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple 3)),
      (∀ s ∈ v, s.right < Fin.last 3) ∧
      ∀ x, peripheralHurwitzWord w x = peripheralActionWord v x := by
  exact peripheral_local_three_pure_hurwitz_intervals (0 : Fin 3) 1 2 rfl rfl w
    (fun s _ => peripheral_three_hurwitz_indices s) hp

end HodgeLean.Foundations.Program.G34Native
