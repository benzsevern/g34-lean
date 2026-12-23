module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLimitChartNormalizationProofs

/-! The implications use an invertible retained head, finite-dimensionality
of the retained head space for the quotient chart, and a rebased plane equality
to give the quotient chart, continuity of the scalar column, and the local
coordinate identity. The marked geometric frame and its identification
with the period plane remain inputs. -/

@[expose] public section

noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

/-- Identify the plane with the head and its quotient with the centered tail.
Finite-dimensionality of the head space makes every algebraic map from
it to the tail continuous. The same chart gives the normalized scalar
column for every generator.
Source: Griffiths, Periods of integrals III, §1; G34 v1.5, Proposition 8.5. -/
theorem boundary_limit_graph_tangent_chart
    {E P Q C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (e : E ≃L[ℂ] P × Q) (b : (P →L[ℂ] Q) ≃L[ℂ] C)
    (s : P →L[ℂ] E) (hs : IsUnit (((ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap).comp s))
    (F : Submodule ℂ E) (hF : F = LinearMap.range s.toLinearMap) :
    let p := (ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap
    let X := boundary_frameGraph p q s
    ∃ chart : (F →ₗ[ℂ] E ⧸ F) ≃ₗ[ℂ] C,
      ∀ M : E →L[ℂ] E,
        chart (F.mkQ ∘ₗ M.toLinearMap ∘ₗ F.subtype) = b ((q - X.comp p).comp (M.comp (s.comp (Ring.inverse (p.comp s))))) :=
  boundary_limit_graph_tangent_chart_aux e b s hs F hF

example := @boundary_limit_graph_tangent_chart

/-- The normalized scalar column is continuous where the frame is continuous
and its head at the evaluation point is invertible.
Source: Mathlib continuity of inversion at units in a Banach algebra;
G34 v1.5, Proposition 8.5. -/
theorem boundary_normalized_scalar_column_continuous
    {E P Q C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (e : E ≃L[ℂ] P × Q) (b : (P →L[ℂ] Q) ≃L[ℂ] C)
    {T : Type*} [TopologicalSpace T] (t : T → P →L[ℂ] E) (u : T)
    (ht : ContinuousAt t u) (hs : IsUnit (((ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap).comp (t u)))
    (M : E →L[ℂ] E) :
    let p := (ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap
    ContinuousAt (fun v ↦
      let s := t v
      let X := boundary_frameGraph p q s
      b ((q - X.comp p).comp (M.comp (s.comp (Ring.inverse (p.comp s)))))) u :=
  boundary_normalized_scalar_column_continuous_aux e b t u ht hs M

example := @boundary_normalized_scalar_column_continuous

/-- Normalize a rebased plane equality under a fixed inverse transport.
The head of the acted frame stays invertible near the base point.
Source: Griffiths–Harris, Principles of Algebraic Geometry, Ch. 1, §5;
G34 v1.5, Proposition 8.5. -/
theorem boundary_rebased_period_graph_coordinates
    {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × Q)
    (b : ((Fin n → ℂ) →L[ℂ] Q) ≃L[ℂ] (Fin (n ^ 2) → ℂ))
    (H : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (s : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (τ : ℂ → Fin (n ^ 2) → ℂ) (M : (Fin n ⊕ Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (hs : ContinuousAt s 0)
    (hhead : IsUnit (((ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap).comp (s 0)))
    (hplane : ∀ᶠ z in 𝓝 (0 : ℂ),
      (LinearMap.range (boundary_standardPeriodFrame n (τ z)).toLinearMap).map
        H.symm.toLinearMap =
      (LinearMap.range (s z).toLinearMap).map (LinearMap.id + z • M.toLinearMap)) :
    let p := (ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap
    let X := fun z ↦ boundary_frameGraph p q (s z)
    (fun z ↦ boundary_inversePeriodCoordinates e b H (τ z)) =ᶠ[𝓝 0]
      (fun z ↦ boundary_splitCoordinateAction e b (X 0) M (z, b (X z))) :=
  boundary_rebased_period_graph_coordinates_aux e b H s τ M hs hhead hplane

example := @boundary_rebased_period_graph_coordinates

end HodgeLean.Foundations.Program
