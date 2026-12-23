module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackChartInput
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Étale coordinates for a smooth pullback

The algebraic factorization and the analytic sheet have the same regular coordinates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

/-- The regular coordinates on an affine open of `X` come from an étale map to relative
affine `r`-space over an affine open of `W`. The equation on the constant polynomials
identifies the composite with the given projection.
Source: Stacks Project (2026), Lemma 29.37.21, Tag 054L (checked against source). -/
def IsEtaleCoordinateChart {X M : Over (Spec ↧ℂ)} (p : X ⟶ M) (W : M.left.Opens)
    (V : X.left.Opens) {r : ℕ} (coord : Fin r → Γ(X.left, V)) : Prop :=
  IsAffineOpen V ∧ ∃ (U : M.left.affineOpens) (_ : U.1 ≤ W)
    (hVU : V ≤ p.left ⁻¹ᵁ U.1)
    (a : MvPolynomial (Fin r) Γ(M.left, U.1) →+* Γ(X.left, V)),
    a.Etale ∧ a.comp MvPolynomial.C = (p.left.appLE U.1 V hVU).hom ∧
      ∀ i, a (MvPolynomial.X i) = coord i

/-- The 5a implication with the rank window used by U4c. Through every point over the
shrunk base, the forward chart is given by regular étale coordinates. The inverse is
a local analytic sheet into the actual topological pullback.
Source: Stacks Project (2026), Lemma 29.37.21, Tag 054L and SGA 1 (1971),
Exposé XII, §§1 and 3 (checked against source). -/
def HasEtaleChartsAfterPullback
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (p : X ⟶ M) (q : B → ComplexPoint M) (b₀ : B) (W : M.left.Opens) (r : ℕ) : Prop :=
  an_IsHom (an_manifoldSpace E B) (f4_analytification M) q →
  q b₀ ∈ Point.overOpen W →
  SmoothOfRelativeDimension r (pullback.snd p.left W.ι) →
  ∃ (U : Opens B) (_ : b₀ ∈ U),
    (∀ b : U, q b ∈ Point.overOpen W) ∧
    ∃ C : ChartInput E p (fun b : U ↦ q b) r,
      ∀ x, IsEtaleCoordinateChart p W (C.coordinateOpen x) (C.coordinate x)

#print axioms IsEtaleCoordinateChart
#print axioms HasEtaleChartsAfterPullback

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
