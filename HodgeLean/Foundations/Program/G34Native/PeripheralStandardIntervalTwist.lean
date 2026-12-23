module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalAnnulus

@[expose] public section

/-! # An actual based sphere twist for every finite standard interval -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Twist the explicit annulus separating the finite endpoint block, retaining
all labelled punctures and the actual base point.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular Dehn twists. -/
def peripheralStandardIntervalTwist (n : ℕ) (a b : Fin (n + 1)) :
    PeripheralBasedHomeomorph (peripheralStandardBranch n) (peripheralStandardBase n) :=
  peripheralAnnulusBased (peripheralStandardBranch n) (peripheralStandardBase n)
    (peripheralStandardIntervalCoordinate n a b)
    (peripheralIntervalInner (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b))
    (peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b))
    (peripheral_interval_radii _ _).2.1
    (peripheral_standard_interval_annulus_marks n a b)
    (peripheral_standard_interval_annulus_base n a b)

/-- In the retained endpoint-centered coordinate this sphere map is the literal
radial full-turn twist, with both selected radii retained. -/
theorem peripheral_standard_interval_twist_coordinate (n : ℕ) (a b : Fin (n + 1))
    (z : OnePoint ℂ) :
    peripheralStandardIntervalCoordinate n a b ((peripheralStandardIntervalTwist n a b).sphere z) =
      peripheralRadialSphere
        (peripheralAnnulusAngle
          (peripheralIntervalInner (peripheralStandardIntervalRadius a b)
            (peripheralStandardIntervalBaseRadius n a b))
          (peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
            (peripheralStandardIntervalBaseRadius n a b)))
        (peripheral_annulus_angle_continuous _ _)
        (peripheralStandardIntervalCoordinate n a b z) :=
  peripheral_annulus_based_coordinate _ _ _ _ _ _ _ _ z

end HodgeLean.Foundations.Program.G34Native
