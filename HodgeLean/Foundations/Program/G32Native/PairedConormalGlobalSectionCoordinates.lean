module

public import HodgeLean.Foundations.Program.G32Native.PairedConormalTwistLinearUnique
public import HodgeLean.Foundations.Program.G32Native.PairedConormalNativeHyperplaneRatios
public import HodgeLean.Foundations.Program.G32Native.PairedConormalTensorPowerOne
public import HodgeLean.Foundations.Program.G32Native.PairedConormalFreeCoordinateProjection
public import HodgeLean.Foundations.Program.G32Native.PairedConormalLinearCoordinateCocycle

@[expose] public section

/-! # Actual global sections retain the original homogeneous coefficient expansion -/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Program.G32Native

/-- The original affine-cover restrictions detect an actual global section. -/
theorem pairedCechRestriction_injective {R : Type} [CommRing R]
    {X : Scheme} (π : X ⟶ Spec (.of R)) (M : X.Modules)
    (K : X.OrderedAffineCover) :
    Function.Injective (pairedCechRestriction (toOModulePresheaf π M) K) := by
  intro s t h
  apply (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible M
    (fun s : K.Idx 0 => K.inter s) ⊤ (fun _ => le_top)
      (by rw [paired_cech_vertex_cover K])).1
  intro i
  exact congrFun h i

end HodgeLean.Foundations.Program.G32Native
