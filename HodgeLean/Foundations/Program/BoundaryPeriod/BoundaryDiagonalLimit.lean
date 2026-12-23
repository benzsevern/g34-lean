module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryCommonFrames

@[expose] public section

/-!
# The diagonal identifies the common boundary value

The comparison with E1 is an explicit frame equation. Its producer belongs
to unit A6; the continuous extended frame belongs to unit B1. The rational
variation is retained in full before any K-embedding summand is selected.
-/

noncomputable section
open Filter Topology
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
variable (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
variable {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
variable (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
variable {Y : Type*} [TopologicalSpace Y] {y : Y} {r : ℕ}
variable (σ : Fin r → Y → V.L.cFiber (e1_cover z₀))
variable (hσ : ∀ i, ContinuousAt (fun v ↦ d1_coord _ (σ i v)) y)
variable (hli : LinearIndependent ℂ (fun i ↦ σ i y))
variable (u : ℍ → Y) (hu : Tendsto u UpperHalfPlane.atImInfty (𝓝 y))
variable (hdiag : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V z₀ z 1 =
  Submodule.span ℂ (Set.range fun i ↦ σ i (u z)))

include hw h0 hΛ hσ hli hu hdiag

/-- B3: the E1 diagonal limit is the common value of an extending frame.
The frame equation retains E1's inverse-transport convention `exp(+zN)`.
Source: Schmid, Invent. Math. 22 (1973), (4.12); Hausdorff uniqueness of the
Grassmannian limit, `e1_subspaceTendsto_unique`. -/
theorem boundary_diagonal_limit :
    e1_limitHodge V z₀ 1 = Submodule.span ℂ (Set.range fun i ↦ σ i y) := by
  apply e1_subspaceTendsto_unique (e1_limitHodge_tendsto_weightOne V z₀ hw h0 hΛ 1)
  exact ⟨r, fun i z ↦ σ i (u z), fun i ↦ σ i y, hli, rfl,
    hdiag.mono (fun z hz ↦ hz.symm), fun i ↦ (hσ i).tendsto.comp hu⟩

/-- B4: the common boundary value is transverse to the range of the
rational diagonal logarithm after complexification. No complex eigenspace
is treated as a rational variation.
Source: Schmid, Invent. Math. 22 (1973), Theorem 6.16;
`e1_limitHodge_inf_range_weightOne`. -/
theorem boundary_diagonal_inf_range :
    Submodule.span ℂ (Set.range fun i ↦ σ i y) ⊓
      LinearMap.range ((e1_N V z₀).baseChange ℂ) = ⊥ := by
  rw [← boundary_diagonal_limit V z₀ hw h0 hΛ σ hσ hli u hu hdiag]
  exact e1_limitHodge_inf_range_weightOne V z₀ hw h0 hΛ

end HodgeLean.Foundations.Program
