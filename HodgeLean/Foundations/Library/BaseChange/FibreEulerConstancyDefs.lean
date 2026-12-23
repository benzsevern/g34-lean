module

public import HodgeLean.Foundations.Library.BaseChange.PullbackCoverFiniteModel
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic

/-! # propositions for fibre Euler constancy -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy

universe u

/-- A Čech Euler value with explicit finiteness and an eventually zero positive tail.
Source: Stacks Project (2026), §33.33, Definition 33.33.1 and Lemma 30.2.6. -/
def HasOrderedCechEulerValue {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (M : X.Modules) (K : X.OrderedAffineCover) (χ : ℤ) : Prop :=
  let F := toOModulePresheaf f M
  Module.Finite k (F.H0 K) ∧
    (∀ q, Module.Finite k (F.HSucc K q)) ∧
    ∃ N : ℕ, (∀ q ≥ N, Subsingleton (F.HSucc K q)) ∧
      χ = (Module.finrank k (F.H0 K) : ℤ) +
        ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (Module.finrank k (F.HSucc K q) : ℤ)

/-- The Euler sum of cohomology equals the Euler sum of the terms of a bounded complex.
Source: Mathlib, Algebra.Homology.EulerCharacteristic, §Euler characteristic;
Stacks Project (2026), §33.33, Lemma 33.33.2 for alternating dimension additivity. -/
def BoundedComplexEulerIdentity : Prop :=
  ∀ {k : Type u} [Field k] (C : ℕ → ModuleCat.{u} k)
    (δ : ∀ i, C i →ₗ[k] C (i + 1)) (N : ℕ),
    (∀ i, (δ (i + 1)).comp (δ i) = 0) →
    (∀ i, Module.Finite k (C i)) →
    (∀ i ≥ N, Subsingleton (C i)) →
    (Module.finrank k (LinearMap.ker (δ 0)) : ℤ) +
      (∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) *
        (Module.finrank k (LinearMap.ker (δ (q + 1)) ⧸
          (LinearMap.range (δ q)).comap (LinearMap.ker (δ (q + 1))).subtype) : ℤ)) =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank k (C i) : ℤ)

/-- Alternating sums of the fibre ranks of finitely many finite projectives are locally constant.
Source: Mathlib, Module.isLocallyConstant_rankAtStalk and Ideal.finrank_fiber_eq_rankAtStalk. -/
def FiniteProjectiveEulerRankLocallyConstant : Prop :=
  ∀ {R : Type u} [CommRing R] (C : ℕ → ModuleCat.{u} R) (N : ℕ),
    (∀ i, Module.Finite R (C i) ∧ Module.Projective R (C i)) →
    IsLocallyConstant (fun p : PrimeSpectrum R =>
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
        (Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] C i) : ℤ))

/-- Fibre Euler values over an affine base, identified on every ordered affine cover.
Source: Stacks Project (2026), Lemma 36.30.1 and Lemma 30.2.6. -/
def ProjectiveFibreEulerOnSpec : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType],
    (∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U)) →
    ∃ χ : PrimeSpectrum R → ℤ, IsLocallyConstant χ ∧
      ∀ p : PrimeSpectrum R,
        let g := Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField
        let M' := (Scheme.Modules.pullback (pullback.fst f g)).obj M
        ∀ K : (Limits.pullback f g).OrderedAffineCover,
          HasOrderedCechEulerValue (pullback.snd f g) M' K (χ p)

/-- The coordinate twisting sheaf commutes with projective coefficient extension.
Source: Stacks Project (2026), Lemma 27.16.10, base change of Proj and its twists. -/
def TwistingSheafCoefficientExtension : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ),
    Nonempty ((Scheme.Modules.pullback (ProjSpace.map R A n)).obj
      (ProjSpace.twistingSheaf R n) ≅ ProjSpace.twistingSheaf A n)

/-- The coordinate Koszul sequence makes the forward Euler difference of order
`n + 1` vanish on a closed subscheme of standard projective space.
Source: Stacks Project (2026), Lemma 36.16.2 and Lemma 33.33.2. -/
-- choice-def: Nat.choose here is the binomial coefficient in the Euler difference.
def ClosedImmersionEulerDifference : Prop :=
  ∀ {k : Type u} [Field k] (n : ℕ) {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType],
    let f := j ≫ ProjSpace.π k n
    let F := fun d : ℕ => M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow d)
    ∀ χ : ℕ → ℤ,
      (∀ (d : ℕ) (K : X.OrderedAffineCover), HasOrderedCechEulerValue f (F d) K (χ d)) →
      ∀ d : ℕ, ∑ i ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ i * (Nat.choose (n + 1) i : ℤ) * χ (d + i) = 0

/-- The degree bound, Euler evaluation and eventual section formula for coherent sheaves
on a closed subscheme of standard projective space over a field.
Source: Stacks Project (2026), Lemmas 33.35.14 and 33.35.16. -/
def ClosedImmersionEulerPolynomial : Prop :=
  ∀ {k : Type u} [Field k] (n : ℕ) {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType],
    let f := j ≫ ProjSpace.π k n
    let F := fun d : ℕ => M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow d)
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      (∀ d : ℕ, ∃ χ : ℤ, (χ : ℚ) = P.eval (d : ℚ) ∧
        ∀ K : X.OrderedAffineCover, HasOrderedCechEulerValue f (F d) K χ) ∧
      ∃ N : ℕ, ∀ d ≥ N,
        Module.Finite k (sectionModuleOverBase f (F d) ⊤) ∧
          (Module.finrank k (sectionModuleOverBase f (F d) ⊤) : ℚ) = P.eval (d : ℚ)

/-- A family of bounded-degree polynomials is locally constant if its evaluations
at the first `n + 1` natural numbers are locally constant.
Source: Mathlib, Polynomial.card_roots' and IsLocallyConstant.isOpen_fiber. -/
def LocallyConstantOfBoundedEvaluations : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] (Q : S → Polynomial ℚ) (n : ℕ),
    (∀ x, (Q x).natDegree ≤ n) →
    (∀ d : Fin (n + 1), IsLocallyConstant (fun x => (Q x).eval (d.val : ℚ))) →
    IsLocallyConstant Q

example {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (M : X.Modules) (K : X.OrderedAffineCover) (χ : ℤ)
    (h : HasOrderedCechEulerValue f M K χ) :
    Module.Finite k ((toOModulePresheaf f M).H0 K) :=
  h.1

example (h : BoundedComplexEulerIdentity.{0}) (C : ℕ → ModuleCat.{0} ℚ) (δ : ∀ i, C i →ₗ[ℚ] C (i + 1))
    (hδ : ∀ i, (δ (i + 1)).comp (δ i) = 0)
    (hfin : ∀ i, Module.Finite ℚ (C i)) (htail : ∀ i ≥ 0, Subsingleton (C i)) :
    Module.finrank ℚ (LinearMap.ker (δ 0)) = 0 := by
  have hχ := @h ℚ _ C δ 0 hδ hfin htail
  simpa using hχ

example (h : FiniteProjectiveEulerRankLocallyConstant.{u}) {R : Type u} [CommRing R] (P : ModuleCat.{u} R)
    [Module.Finite R P] [Module.Projective R P] :
    IsLocallyConstant (fun p : PrimeSpectrum R =>
      (Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] P) : ℤ)) := by
  simpa only [Finset.sum_range_one, pow_zero, one_mul] using
    h (fun _ => P) 1 (fun _ => ⟨inferInstance, inferInstance⟩)

example (h : ProjectiveFibreEulerOnSpec.{0}) {X : Scheme} (f : X ⟶ Spec (.of ℚ)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat ℚ (sectionModuleOverBase f M U)) :
    ∃ χ : PrimeSpectrum ℚ → ℤ, IsLocallyConstant χ := by
  obtain ⟨χ, hχ, _⟩ := h f M hflat
  exact ⟨χ, hχ⟩

example (h : TwistingSheafCoefficientExtension.{0}) :
    Nonempty ((Scheme.Modules.pullback (ProjSpace.map ℤ ℚ 1)).obj
      (ProjSpace.twistingSheaf ℤ 1) ≅ ProjSpace.twistingSheaf ℚ 1) :=
  h ℤ ℚ 1

example (h : ClosedImmersionEulerDifference.{u}) {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (χ : ℕ → ℤ)
    (hχ : ∀ (d : ℕ) (K : X.OrderedAffineCover),
      HasOrderedCechEulerValue (j ≫ ProjSpace.π k 1)
        (M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k 1).tensorPow d))
        K (χ d)) :
    ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * (Nat.choose 2 i : ℤ) * χ i = 0 := by
  simpa using h 1 j M χ hχ 0

example (h : ClosedImmersionEulerPolynomial.{u}) {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ P : Polynomial ℚ, P.natDegree ≤ 1 ∧
      ∃ N : ℕ, ∀ d ≥ N,
        (Module.finrank k (sectionModuleOverBase (j ≫ ProjSpace.π k 1)
          (M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k 1).tensorPow d))
          ⊤) : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨P, hP, _, N, hN⟩ := h 1 j M
  exact ⟨P, hP, N, fun d hd => (hN d hd).2⟩

example (h : LocallyConstantOfBoundedEvaluations.{u}) {S : Type u} [TopologicalSpace S] (Q : S → Polynomial ℚ)
    (hdeg : ∀ x, (Q x).natDegree ≤ 0)
    (heval : IsLocallyConstant (fun x => (Q x).eval 0)) : IsLocallyConstant Q := by
  apply h Q 0 hdeg
  intro d
  have hd : d.val = 0 := Nat.lt_one_iff.mp d.isLt
  simpa only [hd, Nat.cast_zero] using heval

#print axioms HasOrderedCechEulerValue
#print axioms BoundedComplexEulerIdentity
#print axioms FiniteProjectiveEulerRankLocallyConstant
#print axioms ProjectiveFibreEulerOnSpec
#print axioms TwistingSheafCoefficientExtension
#print axioms ClosedImmersionEulerDifference
#print axioms ClosedImmersionEulerPolynomial
#print axioms LocallyConstantOfBoundedEvaluations

end HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy
