module

public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingDefs
public import HodgeLean.Papers.G34BoundaryDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section
open Filter Topology
open scoped BigOperators Matrix UpperHalfPlane
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The locus with all seventeen smoothing coordinates nonzero.
Source: G34 v1.5, Lemma 8.2 and Proposition 8.5. -/
def marked_limit_punctured_polydisc (r : ℝ) : Set (Fin 17 → ℂ) :=
  Metric.ball 0 r ∩ {t | ∀ j, t j ≠ 0}

example (r : ℝ) (t : Fin 17 → ℂ) (ht : t ∈ marked_limit_punctured_polydisc r) :
    t ∈ Metric.ball 0 r :=
  Set.inter_subset_left ht

/-- The inverse logarithmic action in the printed coordinates of the marked eigensummand.
Source: G34 v1.5, Lemmas 8.1–8.2 and proof of Proposition 8.5. -/
def marked_limit_untwist (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ)
    (c : Fin 17 → ℕ) (t : Fin 17 → ℂ) : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) :=
  LinearMap.id - Matrix.toLin'
    (∑ j, (Complex.log (t j) / (2 * Real.pi * Complex.I)) • g34b_Mlog ι ε c j)

example (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ)
    (c : Fin 17 → ℕ) (t : Fin 17 → ℂ) : marked_limit_untwist ι ε c t 0 = 0 :=
  map_zero _

end HodgeLean.Foundations.Program.G34Native
