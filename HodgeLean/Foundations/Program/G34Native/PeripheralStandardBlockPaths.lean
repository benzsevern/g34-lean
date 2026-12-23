module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardSmallModelCircles
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInteriorModelStem

@[expose] public section

/-! # Retained endpoints for the actual annular portions of a model stem -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The upper point on the twist's outer boundary. -/
def peripheralStandardBlockOuterPoint {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) :=
  peripheralStandardGapTop n a b _ (peripheral_standard_model_outer_radius a b hab).1.le
    (peripheral_standard_model_outer_radius a b hab).2.1
    (peripheral_standard_model_outer_radius a b hab).2.2

/-- The upper point on the twist's inner boundary. -/
def peripheralStandardBlockInnerPoint {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) :=
  peripheralStandardGapTop n a b _ (peripheral_standard_model_inner_radius a b hab).1.le
    (peripheral_standard_model_inner_radius a b hab).2.1
    (peripheral_standard_model_inner_radius a b hab).2.2

/-- The common approach to the actual outer boundary point. -/
def peripheralStandardBlockApproach {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) :
    Path (peripheralStandardExteriorBase n) (peripheralStandardBlockOuterPoint a b hab) :=
  peripheralStandardModelApproach n a b _ (peripheral_standard_model_outer_radius a b hab).1
    (peripheral_standard_model_outer_radius a b hab).2.1
    (peripheral_standard_model_outer_radius a b hab).2.2

/-- The actual radial crossing from outer to inner boundary. -/
def peripheralStandardBlockRadialPath {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) :
    Path (peripheralStandardBlockOuterPoint a b hab) (peripheralStandardBlockInnerPoint a b hab) :=
  peripheralStandardModelRadialPath n a b _ _
    (peripheral_standard_model_outer_radius a b hab).1.le
    (peripheral_standard_model_inner_radius a b hab).1.le
    (peripheral_standard_model_outer_radius a b hab).2.1
    (peripheral_standard_model_outer_radius a b hab).2.2
    (peripheral_standard_model_inner_radius a b hab).2.1
    (peripheral_standard_model_inner_radius a b hab).2.2

/-- The positive circle at the inner radial endpoint. -/
def peripheralStandardBlockInnerCircle {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b) :
    Path (peripheralStandardBlockInnerPoint a b hab) (peripheralStandardBlockInnerPoint a b hab) :=
  peripheralStandardGapCircle n a b _ (peripheral_standard_model_inner_radius a b hab).1.le
    (peripheral_standard_model_inner_radius a b hab).2.1
    (peripheral_standard_model_inner_radius a b hab).2.2

/-- The fixed inner portion with the singleton small-circle endpoint retained. -/
def peripheralStandardBlockInnerConnector {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    Path (peripheralStandardBlockInnerPoint a b hab) (peripheralStandardSmallPoint n j) :=
  (peripheralStandardModelInnerConnector a b hab j).cast rfl (peripheral_standard_small_point_eq n j)

/-- The exterior finite stem with the same singleton small-circle endpoint. -/
def peripheralStandardBlockExteriorStem {n : ℕ} (j : Fin (n + 1)) :
    Path (peripheralStandardExteriorBase n) (peripheralStandardSmallPoint n j) :=
  (peripheralStandardExteriorModelStem n j (1 / 8) (by norm_num)).cast rfl
    (peripheral_standard_small_point_eq n j)

end HodgeLean.Foundations.Program.G34Native
