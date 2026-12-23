module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBraidSquareFactorization

@[expose] public section

/-! # Centrality of the local three-strand full twist -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The positive three-strand full twist is the square of the half-turn word. -/
theorem peripheral_braid_full_twist_square {G : Type*} [Group G] (a b : G)
    (h : a * b * a = b * a * b) :
    a * b * a * b * a * b = (a * b * a) * (a * b * a) := by
  calc
    _ = (a * b * a) * (b * a * b) := by group
    _ = _ := by rw [← h]

/-- The local full twist commutes with either adjacent generator.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3. -/
theorem peripheral_braid_full_twist_central {G : Type*} [Group G] (a b : G)
    (h : a * b * a = b * a * b) :
    a * (a * b * a * b * a * b) * a⁻¹ = a * b * a * b * a * b ∧
      b * (a * b * a * b * a * b) * b⁻¹ = a * b * a * b * a * b := by
  let d := a * b * a
  have hda : d * a = b * d := by
    calc
      _ = (b * a * b) * a := congrArg (fun x => x * a) h
      _ = _ := by dsimp [d]; group
  have hdb : d * b = a * d := by
    change (a * b * a) * b = a * (a * b * a)
    calc
      _ = a * (b * a * b) := by group
      _ = _ := by rw [← h]
  have hza : (d * d) * a = a * (d * d) := by
    calc
      _ = d * (d * a) := by group
      _ = d * (b * d) := by rw [hda]
      _ = (d * b) * d := by group
      _ = (a * d) * d := by rw [hdb]
      _ = _ := by group
  have hzb : (d * d) * b = b * (d * d) := by
    calc
      _ = d * (d * b) := by group
      _ = d * (a * d) := by rw [hdb]
      _ = (d * a) * d := by group
      _ = (b * d) * d := by rw [hda]
      _ = _ := by group
  rw [peripheral_braid_full_twist_square a b h]
  constructor
  · change a * (d * d) * a⁻¹ = d * d
    rw [← hza]
    group
  · change b * (d * d) * b⁻¹ = d * d
    rw [← hzb]
    group

end HodgeLean.Foundations.Program.G34Native
