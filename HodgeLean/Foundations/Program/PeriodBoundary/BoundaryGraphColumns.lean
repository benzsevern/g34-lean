module
-- shake: keep-all

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryGraphColumnsProofs

/-! Implication from local spanning columns over a polydisc chart, one column family
on the non-punctured part, and transversality of the spanned planes to the kernel of a
fixed linear chart, to a single analytic column family on the whole chart, normalized
by that chart. Paper-independent: the family `P` and the column data are parameters. -/

public section

noncomputable section
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Local analytic columns of a plane family that stays transverse to the kernel of a
fixed linear chart glue to one analytic column family, normalized to the standard basis
by the chart: on overlaps the normalized local frames are the unique chart-normalized
bases of the same plane.
Source: Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 1, §5 (the affine
chart of the Grassmannian at a fixed complement); Schmid, Invent. Math. 22 (1973), (4.12),
p. 233, for the local columns. -/
theorem boundary_graph_columns {n r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E]
    (P : (Fin n → ℍ) → Submodule ℂ E) (π : E →ₗ[ℂ] (Fin r → ℂ))
    (U U₀ : TopologicalSpace.Opens (Fin n → ℂ))
    (hboundary : ∀ u ∈ U, u ∉ boundary_punctured n → u ∈ U₀)
    (τ₀ : Fin r → (Fin n → ℂ) → E)
    (hτ₀ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord E (τ₀ i u)) U₀)
    (hτ₀π : ∀ u ∈ U₀, LinearIndependent ℂ (fun i ↦ π (τ₀ i u)))
    (hτ₀span : ∀ z, (boundary_cover n z).val ∈ U₀ →
      Submodule.span ℂ (Set.range fun i ↦ τ₀ i (boundary_cover n z).val) = P z)
    (hloc : ∀ a ∈ U, a ∈ boundary_punctured n →
      ∃ Ua : TopologicalSpace.Opens (Fin n → ℂ), a ∈ Ua ∧
        ∃ τ : Fin r → (Fin n → ℂ) → E,
          (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord E (τ i u)) Ua) ∧
          (∀ u ∈ Ua, LinearIndependent ℂ (fun i ↦ τ i u)) ∧
          (∀ z, (boundary_cover n z).val ∈ Ua →
            Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover n z).val) = P z))
    (htrans : ∀ z, (boundary_cover n z).val ∈ U → Disjoint (P z) (LinearMap.ker π)) :
    ∃ σ : Fin r → (Fin n → ℂ) → E,
      (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord E (σ i u)) U) ∧
      (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
      (∀ z, (boundary_cover n z).val ∈ U →
        Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover n z).val) = P z) ∧
      ∀ u ∈ U, ∀ i, π (σ i u) = Pi.single i 1 :=
  boundary_graph_columns_aux P π U U₀ hboundary τ₀ hτ₀ hτ₀π hτ₀span hloc htrans

example := @boundary_graph_columns

#print axioms boundary_graph_columns

end HodgeLean.Foundations.Program
