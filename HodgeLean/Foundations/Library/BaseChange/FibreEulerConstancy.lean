module

public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyProofs

/-!
# Fibre Euler constancy

These are implications from bounded-complex data, finite projectivity, flat coherent
coefficients on Noetherian affine bases, and standard projective embeddings over fields.
The affine result concerns Euler values on all residue fibres. Individual higher-cohomology
ranks and assembly over a general base are outside these statements.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy

universe u

/-- Compare the cohomology and term Euler sums of a bounded complex.
Source: Stacks Project (2026), §33.33, Lemma 33.33.2 (dimension additivity). -/
theorem boundedComplexEulerIdentity : BoundedComplexEulerIdentity.{u} :=
  boundedComplexEulerIdentity_aux

example (C : ℕ → ModuleCat.{0} ℚ) (δ : ∀ i, C i →ₗ[ℚ] C (i + 1))
    (hδ : ∀ i, (δ (i + 1)).comp (δ i) = 0)
    (hfin : ∀ i, Module.Finite ℚ (C i)) (htail : ∀ i ≥ 0, Subsingleton (C i)) :
    Module.finrank ℚ (LinearMap.ker (δ 0)) = 0 := by
  have hχ := @boundedComplexEulerIdentity ℚ _ C δ 0 hδ hfin htail
  simpa using hχ

/-- The finite Euler sum of projective fibre ranks is locally constant.
Source: Stacks Project (2026), §10.78, Lemma 10.78.2 (finite locally free modules). -/
theorem finiteProjectiveEulerRankLocallyConstant : FiniteProjectiveEulerRankLocallyConstant.{u} :=
  finiteProjectiveEulerRankLocallyConstant_aux

example {R : Type u} [CommRing R] (P : ModuleCat.{u} R)
    [Module.Finite R P] [Module.Projective R P] :
    IsLocallyConstant (fun p : PrimeSpectrum R =>
      (Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] P) : ℤ)) := by
  simpa only [Finset.sum_range_one, pow_zero, one_mul] using
    finiteProjectiveEulerRankLocallyConstant (fun _ => P) 1 (fun _ => ⟨inferInstance, inferInstance⟩)

/-- The fibre Euler value of a flat coherent module is locally constant on the affine base.
Source: Stacks Project (2026), Lemma 36.30.1 and Lemma 30.2.6. -/
theorem projectiveFibreEulerOnSpec : ProjectiveFibreEulerOnSpec.{u} :=
  projectiveFibreEulerOnSpec_aux

example {X : Scheme} (f : X ⟶ Spec (.of ℚ)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat ℚ (sectionModuleOverBase f M U)) :
    ∃ χ : PrimeSpectrum ℚ → ℤ, IsLocallyConstant χ := by
  obtain ⟨χ, hχ, _⟩ := projectiveFibreEulerOnSpec f M hflat
  exact ⟨χ, hχ⟩

/-- The standard twisting sheaf is preserved by coefficient extension.
Source: Stacks Project (2026), §27.16, Lemma 27.16.10. -/
theorem twistingSheafCoefficientExtension : TwistingSheafCoefficientExtension.{u} :=
  twistingSheafCoefficientExtension_aux

example :
    Nonempty ((Scheme.Modules.pullback (ProjSpace.map ℤ ℚ 1)).obj
      (ProjSpace.twistingSheaf ℤ 1) ≅ ProjSpace.twistingSheaf ℚ 1) :=
  twistingSheafCoefficientExtension ℤ ℚ 1

/-- The Euler values satisfy the coordinate Koszul recurrence.
Source: Stacks Project (2026), Lemma 36.16.2 and Lemma 33.33.2. -/
theorem closedImmersionEulerDifference : ClosedImmersionEulerDifference.{u} :=
  closedImmersionEulerDifference_aux

example {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (χ : ℕ → ℤ)
    (hχ : ∀ (d : ℕ) (K : X.OrderedAffineCover),
      HasOrderedCechEulerValue (j ≫ ProjSpace.π k 1)
        (M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k 1).tensorPow d))
        K (χ d)) :
    ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * (Nat.choose 2 i : ℤ) * χ i = 0 := by
  simpa using closedImmersionEulerDifference 1 j M χ hχ 0

/-- The Euler polynomial of a coherent sheaf gives the eventual section ranks.
Source: Stacks Project (2026), §33.35, Lemmas 33.35.14 and 33.35.16. -/
theorem closedImmersionEulerPolynomial : ClosedImmersionEulerPolynomial.{u} :=
  closedImmersionEulerPolynomial_aux

example {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ P : Polynomial ℚ, P.natDegree ≤ 1 ∧
      ∃ N : ℕ, ∀ d ≥ N,
        (Module.finrank k (sectionModuleOverBase (j ≫ ProjSpace.π k 1)
          (M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k 1).tensorPow d))
          ⊤) : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨P, hP, _, N, hN⟩ := closedImmersionEulerPolynomial 1 j M
  exact ⟨P, hP, N, fun d hd => (hN d hd).2⟩

/-- Bounded-degree polynomials are locally constant when the sample evaluations are.
Source: Mathlib (2026), Lemmas Polynomial.card_roots' and IsLocallyConstant.isOpen_fiber. -/
theorem locallyConstantOfBoundedEvaluations : LocallyConstantOfBoundedEvaluations.{u} :=
  locallyConstantOfBoundedEvaluations_aux

example {S : Type u} [TopologicalSpace S] (Q : S → Polynomial ℚ)
    (hdeg : ∀ x, (Q x).natDegree ≤ 0)
    (heval : IsLocallyConstant (fun x => (Q x).eval 0)) : IsLocallyConstant Q := by
  apply locallyConstantOfBoundedEvaluations Q 0 hdeg
  intro d
  have hd : d.val = 0 := Nat.lt_one_iff.mp d.isLt
  simpa only [hd, Nat.cast_zero] using heval

#print axioms boundedComplexEulerIdentity
#print axioms finiteProjectiveEulerRankLocallyConstant
#print axioms projectiveFibreEulerOnSpec
#print axioms twistingSheafCoefficientExtension
#print axioms closedImmersionEulerDifference
#print axioms closedImmersionEulerPolynomial
#print axioms locallyConstantOfBoundedEvaluations

end HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
