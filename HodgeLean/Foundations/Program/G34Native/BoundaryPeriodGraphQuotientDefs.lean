module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

/-! Explicit cover coordinates for the normalized marked period family. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers
open scoped BigOperators TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "Index" => Fin 4 ⊕ Fin 4
local notation "Cover" => Index → ℂ
local notation "Ambient" => ℂ ⊗[ℤ] weil_period_Lattice Index
local notation "r₀" => weil_period_normalization 3 1

/-- Subtract the graph contribution from the two trailing spectral blocks.
Source: `weil_period_spectral_frame_left` and `weil_period_spectral_frame_right`. -/
def graphQuotientCoordinates (τ : PeriodBase) : Ambient →ₗ[ℂ] Cover :=
  let normalizedSpectral (s : ℂ) (i : Index) : Ambient →ₗ[ℂ] ℂ :=
    (2 * (r₀ i : ℂ))⁻¹ • weil_period_spectral s i
  LinearMap.pi (Sum.elim
    (fun j : Fin 4 ↦ normalizedSpectral 1 (Sum.inl j) -
      ∑ i : Fin 4, wtr_toMat 4 τ i j • normalizedSpectral 1 (Sum.inr i))
    (fun j : Fin 4 ↦ normalizedSpectral (-1) (Sum.inr j) -
      ∑ i : Fin 4, wtr_toMat 4 τ j i • normalizedSpectral (-1) (Sum.inl i)))

example (τ : PeriodBase) : graphQuotientCoordinates τ 0 = 0 := map_zero _

/-- Lift the coordinates along the fixed positive-left and negative-right eigenvectors.
Source: `weil_period_spectral_eigen` and the balanced graph frame `weil_period_frame`. -/
def graphQuotientLift : Cover →ₗ[ℂ] Ambient :=
  ∑ i : Index, (LinearMap.proj i : Cover →ₗ[ℂ] ℂ).smulRight
    (Sum.elim (weil_period_eigen r₀ 1 ∘ Sum.inl)
      (weil_period_eigen r₀ (-1) ∘ Sum.inr) i)

example : graphQuotientLift 0 = 0 := map_zero _

/-- Take the lifted vector modulo the graph and the retained integral lattice.
Source: `b2_fiberIncl` and the two quotients in `b2_fiberTorus`. -/
def graphTorusCover (p : PeriodBase × Cover) : TotalSpace :=
  b2_fiberIncl latticeSystem filtration p.1
    (QuotientAddGroup.mk ((filtration p.1).mkQ (graphQuotientLift p.2)))

example (p : PeriodBase × Cover) : projection (graphTorusCover p) = p.1 := rfl

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
