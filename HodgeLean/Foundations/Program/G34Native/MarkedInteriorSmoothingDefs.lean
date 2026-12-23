module

public import HodgeLean.Foundations.Program.UniversalFamilyCoverDefs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.BoundaryRecordOnPositiveSlit

@[expose] public section

noncomputable section
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs
namespace HodgeLean.Foundations.Program.G34Native

/-- The interior in base-changed smoothing coordinates, using the positive logarithm branch.
Source: G34 v1.5, Lemma 8.2 and proof of Proposition 8.5; `boundary_positiveSlit`. -/
abbrev marked_smoothing_domain (W : TopologicalSpace.Opens (Fin 17 → ℂ)) :
    TopologicalSpace.Opens (Fin 17 → ℂ) :=
  W ⊓ HodgeLean.Foundations.Program.boundary_positiveSlit 17

example (W : TopologicalSpace.Opens (Fin 17 → ℂ)) :
    IsOpen (marked_smoothing_domain W : Set (Fin 17 → ℂ)) :=
  (marked_smoothing_domain W).isOpen

/-- Pull back the actual fibre's Hodge plane along a marking of one complex eigenspace.
Source: G34 v1.5, §2.1 and Theorem 6.2; `b60c_F`. -/
def marked_smoothing_plane (s : PrintedCoverIndex) (eigenvalue : ℂ)
    (mark : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.J.baseChange ℂ) eigenvalue)) :
    Submodule ℂ ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
  let P := markedPrintedGeometricPrymFamily.toPrymFamily.fiber s
  (b60c_F P).comap ((Module.End.eigenspace (P.W.J.baseChange ℂ) eigenvalue).subtype ∘ₗ mark.toLinearMap)

example (s : PrintedCoverIndex) (eigenvalue : ℂ)
    (mark : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.J.baseChange ℂ) eigenvalue)) :
    0 ∈ marked_smoothing_plane s eigenvalue mark :=
  Submodule.zero_mem _

end HodgeLean.Foundations.Program.G34Native
