module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodHolomorphicFrameProofs

@[expose] public section

/-! # Holomorphy of the balanced period frame

The implication gives holomorphic generators of the weight-one filtration for the relative
lattice quotient from the affine complex-linear dependence of the frame on the period.
Cycle coverage is a later step.
-/

noncomputable section

open Manifold HodgeLean.Papers
open scoped ContDiff

namespace HodgeLean.Foundations.Program

/-- Each vector of the balanced graph frame depends holomorphically on the period.
Source: van Geemen, LNM 1594, §§5.7–5.10 (balanced graph coordinates). -/
theorem weil_period_frame_holomorphicOn {n : ℕ} (r : Fin n ⊕ Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    b2_IsHolomorphicOn (Fin (n ^ 2) → ℂ)
      (fun τ : wtr_Domain n ↦ weil_period_frame r (wtr_toMat n τ) i) Set.univ :=
  weil_period_frame_holomorphicOn_aux r i

example (r : Fin 4 ⊕ Fin 4 → ℝ) (i : Fin 4 ⊕ Fin 4) :
    b2_IsHolomorphicOn (Fin (4 ^ 2) → ℂ)
      (fun τ : wtr_Domain 4 ↦ weil_period_frame r (wtr_toMat 4 τ) i) Set.univ :=
  weil_period_frame_holomorphicOn r i

end HodgeLean.Foundations.Program
