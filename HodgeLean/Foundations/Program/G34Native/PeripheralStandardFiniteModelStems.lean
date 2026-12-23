module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInteriorStemTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardExteriorStemTransport

@[expose] public section

/-! # Compatible finite model stems with their literal peripheral classes -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Select the three-piece interior stem or the fixed exterior stem according to the finite label. -/
def peripheralStandardFiniteModelLocalStem {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    Path (peripheralStandardExteriorBase n) (peripheralStandardSmallPoint n j) :=
  if a ≤ j ∧ j ≤ b then
    ((peripheralStandardBlockApproach a b hab).trans
      (peripheralStandardBlockRadialPath a b hab)).trans (peripheralStandardBlockInnerConnector a b hab j)
  else peripheralStandardBlockExteriorStem j

/-- The selected finite stem at the retained original base point. -/
def peripheralStandardFiniteModelStem {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    Path (peripheralStandardBase n) (peripheralStandardSmallPoint n j) :=
  (peripheralStandardExteriorBasePath n).trans (peripheralStandardFiniteModelLocalStem a b hab j)

/-- The entire selected finite stem stays in the weak upper half-plane. -/
theorem peripheral_standard_finite_model_stem_upper {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardFiniteModelStem a b hab j t) := by
  apply peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
    (peripheralStandardExteriorBasePath n) (peripheralStandardFiniteModelLocalStem a b hab j)
  · intro t
    rw [peripheral_standard_base_connector_height]
    have ht := t.property.1
    positivity
  · by_cases hj : a ≤ j ∧ j ≤ b
    · simp only [peripheralStandardFiniteModelLocalStem, if_pos hj]
      exact peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
        ((peripheralStandardBlockApproach a b hab).trans (peripheralStandardBlockRadialPath a b hab))
        (peripheralStandardBlockInnerConnector a b hab j)
        (peripheral_path_region_trans (fun z => 0 ≤ peripheralStandardHeight n z)
          (peripheralStandardBlockApproach a b hab) (peripheralStandardBlockRadialPath a b hab)
          (peripheral_standard_block_approach_upper a b hab) (peripheral_standard_block_radial_upper a b hab))
        (peripheral_standard_block_inner_connector_upper a b hab j)
    · simpa only [peripheralStandardFiniteModelLocalStem, if_neg hj] using
        peripheral_standard_block_exterior_stem_upper j

/-- The selected finite circle representatives have exactly the standard finite classes. -/
theorem peripheral_standard_finite_model_represents {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    FundamentalGroup.fromPath
      ⟦(peripheralStandardFiniteModelStem a b hab j).trans
        ((peripheralStandardSmallCircle n j).trans (peripheralStandardFiniteModelStem a b hab j).symm)⟧ =
      peripheralStandardTuple n j.castSucc :=
  peripheral_standard_small_circle_represents n j _ (peripheral_standard_finite_model_stem_upper a b hab j)

/-- Every finite mapped stem has the same common loop, with the boundary prefix
on exactly the finite labels in the selected block. -/
theorem peripheral_standard_finite_model_stem_transport {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    (((peripheralStandardFiniteModelStem a b hab j).map
      (peripheralStandardIntervalTwist n a b).punctured.continuous).cast
      (peripheralStandardIntervalTwist n a b).punctured_base.symm
      (peripheral_standard_small_point_fixed n a b j).symm).Homotopic
      ((if a ≤ j ∧ j ≤ b then
        (peripheralStandardModelOuterLoop n a b).trans (peripheralStandardTransportedModelBoundary a b hab)
        else peripheralStandardModelOuterLoop n a b).trans (peripheralStandardFiniteModelStem a b hab j)) := by
  by_cases hj : a ≤ j ∧ j ≤ b
  · simpa only [peripheralStandardFiniteModelStem, peripheralStandardFiniteModelLocalStem, if_pos hj]
      using peripheral_standard_interior_stem_transport a b j hab hj.1 hj.2
  · simpa only [peripheralStandardFiniteModelStem, peripheralStandardFiniteModelLocalStem, if_neg hj]
      using peripheral_standard_exterior_stem_transport a b j (by omega)

end HodgeLean.Foundations.Program.G34Native
