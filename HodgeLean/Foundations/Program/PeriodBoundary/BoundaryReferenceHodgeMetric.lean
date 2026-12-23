module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHodgeNorm
public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

/-!
# The actual Hodge squared norm in the rational reference marking

The Hodge structure and polarization are constructed from the actual
lifted filtration. They are not additional hypotheses or limiting data.
-/

noncomputable section
open HodgeBlocks
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program

/-- The actual lifted Hodge decomposition on the full reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §2, Hodge filtrations and
Hodge decompositions; §4, reference marking of the period map. -/
def boundary_referenceHodgeStructure {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) :
    QHodgeStructure V.weight (V.L.fiber (boundary_cover n z₀)) where
  H := d1_hodgePiece V.weight (boundary_lifted V z₀ z)
  supported := d1_hodgePiece_supported V.weight (boundary_lifted V z₀ z)
  isInternal := d1_hodgePiece_isInternal (boundary_lifted_isPolarized V z₀ z).hodge
  conj_symm := d1_hodgePiece_conj V.weight (boundary_lifted V z₀ z)

/-- The retained flat rational form polarizes the actual lifted Hodge
structure, without selecting a complex eigenspace.
Source: Schmid, Invent. Math. 22 (1973), (2.10)--(2.11) and §4,
flat polarization under the reference marking. -/
def boundary_referencePolarisation {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) : Polarisation (boundary_referenceHodgeStructure V z₀ z) where
  form := V.Q (boundary_cover n z₀)
  nondegenerate := (boundary_lifted_isPolarized V z₀ z).nondegenerate
  symm := (boundary_lifted_isPolarized V z₀ z).symm
  orthogonal p q p' q' hne x hx y hy :=
    d1_fiber_orthogonal (boundary_lifted_isPolarized V z₀ z) p q p' q' hne x hx y hy
  hermitian_real p q hpq x _ :=
    d1_fiber_hermitian_real (boundary_lifted_isPolarized V z₀ z).symm p q hpq x
  positive := (boundary_lifted_isPolarized V z₀ z).riemann_second

/-- The actual polarized squared Hodge norm, varying with the cover
point while keeping vectors in the full rational reference marking.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3), p. 278. -/
def boundary_referenceHodgeNormSq {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (x : V.L.cFiber (boundary_cover n z₀)) : ℝ :=
  boundary_hodgeNormSq (boundary_referencePolarisation V z₀ z) x

#print axioms boundary_referenceHodgeStructure
#print axioms boundary_referencePolarisation
#print axioms boundary_referenceHodgeNormSq

/-- The actual squared Hodge norm is strictly positive on every nonzero
vector of the full complexified rational reference fibre, in every weight.
Source: Schmid, Invent. Math. 22 (1973), (2.11) and (8.3), p. 278. -/
theorem boundary_referenceHodgeNormSq_pos {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ z : Fin n → ℍ) (x : V.L.cFiber (boundary_cover n z₀)) (hx : x ≠ 0) :
    0 < boundary_referenceHodgeNormSq V z₀ z x :=
  boundary_hodgeNormSq_pos (boundary_referencePolarisation V z₀ z) x hx

#print axioms boundary_referenceHodgeNormSq_pos

end HodgeLean.Foundations.Program
