module

public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialProofs

/-! # Local relative exponential in a Lie frame
An implication from the analytification of a relative abelian scheme and a holomorphic
base map. The frame gives the relative exponential on actual points and local branches
of its lattice kernel.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Manifold
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open scoped ContDiff

namespace HodgeLean.Foundations.Library.Families.RelativeTorusExponential

/-- On a holomorphic pullback of an abelian scheme, a local Lie frame gives the continuous
relative exponential and holomorphic extensions of lattice elements through the chosen point.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005), §7.1
(checked against source); Corvaja–Noguchi–Zannier, *Analytic and rational sections of relative
semi-abelian varieties* (2020), §4.2, Eq. (4.6) (checked against source for a disc). -/
theorem relTorus_exists_localExponential
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Set B) (_ : IsOpen U) (hb₀ : b₀ ∈ U) (r : ℕ),
      Nonempty (LocalExponential E A q hP ⟨b₀, hb₀⟩ r) :=
  relTorus_exists_localExponential_aux M A q hq hP b₀

example {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom) :
    (0 : Fin (RelativeDegreeOnePeriodCoordinates.fibreDimension A σ) → ℂ) ∈ fibreLattice A σ hP :=
  Submodule.zero_mem _

#print axioms relTorus_exists_localExponential

end HodgeLean.Foundations.Library.Families.RelativeTorusExponential
