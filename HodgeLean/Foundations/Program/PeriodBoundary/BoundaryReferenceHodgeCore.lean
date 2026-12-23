module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPeriodMetricComparison
public import HodgeLean.Foundations.Program.PeriodDomainGeometryAstNorm

@[expose] public section

/-! # The actual reference Hodge inner-product core -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The native positive Hodge inner-product core of the actual lifted flag,
on its original complexified rational reference fibre.
Source: Schmid, Invent. Math. 22 (1973), (2.10)--(2.11), §2. -/
def boundary_referenceHodgeCore {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ) :
    InnerProductSpace.Core ℂ (V.L.cFiber (boundary_cover n z₀)) :=
  PeriodDomainGeometryFS_innerCore (boundary_lifted_mem_periodDomain V z₀ z)

#print axioms boundary_referenceHodgeCore

/-- The norm supplied by the pointwise core has exactly the previously
constructed actual squared Hodge norm. Its instances are local to the point.
Source: Schmid, Invent. Math. 22 (1973), (2.10)--(2.11), §2. -/
theorem boundary_referenceHodgeNormSq_eq_core_norm {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ) :
    letI c : InnerProductSpace.Core ℂ (V.L.cFiber (boundary_cover n z₀)) :=
      boundary_referenceHodgeCore V z₀ z
    letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
      (F := V.L.cFiber (boundary_cover n z₀))
    letI := InnerProductSpace.ofCore c.toCore
    ∀ x : V.L.cFiber (boundary_cover n z₀), boundary_referenceHodgeNormSq V z₀ z x = ‖x‖ ^ 2 := by
  letI c : InnerProductSpace.Core ℂ (V.L.cFiber (boundary_cover n z₀)) :=
    boundary_referenceHodgeCore V z₀ z
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := V.L.cFiber (boundary_cover n z₀))
  letI := InnerProductSpace.ofCore c.toCore
  change ∀ x : V.L.cFiber (boundary_cover n z₀), boundary_referenceHodgeNormSq V z₀ z x = ‖x‖ ^ 2
  intro x
  rw [boundary_reference_hodgeNormSq_eq_d1b V z₀ z x]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

#print axioms boundary_referenceHodgeNormSq_eq_core_norm
end HodgeLean.Foundations.Program
