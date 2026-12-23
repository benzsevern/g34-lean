module

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrameDefs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

@[expose] public section

noncomputable section
open Filter Topology HodgeLean.Papers
open scoped BigOperators Matrix UpperHalfPlane
namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)

variable {W : TopologicalSpace.Opens Base}
  {s : marked_smoothing_domain W → PrintedCoverIndex}
  (D : MarkedDiagonalIntegralData W s)

local notation "zRef" => (fun _ : Fin 17 ↦ D.reference)
local notation "bRef" => (boundary_cover 17 zRef)
local notation "Ref" => (D.variation.L.cFiber bRef)
local notation "A" => (marked_diagonal_operator D : Module.End ℂ Ref)
local notation "root" => (hp_embed QuadraticAlgebra.omega)

/-- Intersect the lifted diagonal plane with the marked left eigenspace, then untwist.
Source: G34 v1.5, §8.2 (checked against source); `boundary_untwisted_inf_eigenspace_of_flat`. -/
def markedDiagonalPatchLifted (z : ℍ) : Submodule ℂ Ref :=
  (boundary_lifted D.variation zRef (fun _ ↦ z) 1 ⊓ Module.End.eigenspace A root).map
    (e1_expNil (∑ j : Fin 17, (z : ℂ) • LinearMap.baseChange ℂ
      (e1_monodromyLog (boundary_monodromy D.variation zRef j).toLinearMap)))

example (z : ℍ) : 0 ∈ markedDiagonalPatchLifted D z :=
  (markedDiagonalPatchLifted D z).zero_mem

/-- Evaluate a signed graph at the scaled diagonal parameter in the prescribed marking.
Source: `marked_diagonal_parameter` and `MarkedFullSlitFrame.embed`. -/
def markedDiagonalPatchGraph (b : Bool) (Γ : Base → Fin (4 ^ 2) → ℂ)
    (z : ℍ) : Submodule ℂ Ref :=
  ((Matrix.toLin' (wtr_toMat 4 (Γ (marked_diagonal_parameter D z)))).graph).map
    (MarkedFullSlitFrame.embed D b)

example (b : Bool) (Γ : Base → Fin (4 ^ 2) → ℂ) (z : ℍ) :
    0 ∈ markedDiagonalPatchGraph D b Γ z :=
  (markedDiagonalPatchGraph D b Γ z).zero_mem

#print axioms markedDiagonalPatchLifted
#print axioms markedDiagonalPatchGraph

end HodgeLean.Foundations.Program.G34Native
