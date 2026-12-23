module
-- shake: keep-all

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFlatFiltrationContinuationProofs

/-! Implication from stability on a nonempty open set to whole-base
stability under a flat endomorphism. The flat action is an input. -/

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

/-- Preservation of one holomorphic filtration step by a flat rational
operator extends from a nonempty open set of the punctured polydisc.
Source: Griffiths, Periods of Integrals III, Publ. Math. IHÉS 38 (1970),
§1, via `boundary_lifted_joint_holomorphic` and the analytic identity principle. -/
theorem boundary_flat_preserves_filtration_of_open
    {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J c (V.L.transport γ x))
    (p : ℤ) (S : Set (boundary_punctured n)) (hS : IsOpen S) (hne : S.Nonempty)
    (hpres : ∀ b ∈ S, ∀ x ∈ V.F p b, (J b).baseChange ℂ x ∈ V.F p b) :
    ∀ b, ∀ x ∈ V.F p b, (J b).baseChange ℂ x ∈ V.F p b :=
  boundary_flat_preserves_filtration_of_open_aux V J hJ p S hS hne hpres

example
    {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J c (V.L.transport γ x))
    (p : ℤ) (S : Set (boundary_punctured n)) (hS : IsOpen S) (hne : S.Nonempty)
    (hpres : ∀ b ∈ S, ∀ x ∈ V.F p b, (J b).baseChange ℂ x ∈ V.F p b) :
    ∀ b, ∀ x ∈ V.F p b, (J b).baseChange ℂ x ∈ V.F p b :=
  boundary_flat_preserves_filtration_of_open V J hJ p S hS hne hpres

end HodgeLean.Foundations.Program
