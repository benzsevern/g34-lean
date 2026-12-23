module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodGraphQuotient
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

/-! Automorphy on the fixed graph cover and homogeneous coordinates for its third power. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open scoped ContDiff Manifold TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "Q" => weil_period_E (weil_period_diag 3 1)
local notation "s" => graphQuotientLift

/-- The integral translation in graph coordinates.
Source: `b2_latticeMap` and `graphQuotientCoordinates`. -/
def graphPeriodShift (τ : PeriodBase) (l : Λ) : Cover :=
  graphQuotientCoordinates τ (b2_incl Λ l)

example (τ : PeriodBase) : graphPeriodShift τ 0 = 0 := by
  simp only [graphPeriodShift, map_zero]

/-- The original polarization in the holomorphic gauge given by the fixed graph complement.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §2.2; `b5_chi`. -/
def graphPolarizationFactor (τ : PeriodBase) (l : Λ) (z : Cover) : ℂ :=
  (b5_chi Λ Q l : ℂ) * Complex.exp
    (2 * Real.pi * Complex.I *
      (Q).baseChange ℂ (b2_incl Λ l) (s (z + (2 : ℂ)⁻¹ • graphPeriodShift τ l)))

example (τ : PeriodBase) (l : Λ) (z : Cover) : graphPolarizationFactor τ l z ≠ 0 :=
  mul_ne_zero (b5_chi Λ Q l).coe_ne_zero (Complex.exp_ne_zero _)

/-- The graph-cover transition on the trivial line for a tensor power.
Source: `graphPolarizationFactor` and the product rule for factors of automorphy. -/
def graphPolarizationTranslate (n : ℕ) (l : Λ) (p : PeriodBase × Cover × ℂ) :
    PeriodBase × Cover × ℂ :=
  (p.1, p.2.1 + graphPeriodShift p.1 l, graphPolarizationFactor p.1 l p.2.1 ^ n * p.2.2)

example (l : Λ) (p : PeriodBase × Cover × ℂ) :
    (graphPolarizationTranslate 3 l p).2.2 = graphPolarizationFactor p.1 l p.2.1 ^ 3 * p.2.2 :=
  rfl

/-- The total carrier presented by graph-cover identifications for the given power.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §2.2. -/
def GraphPolarizationPower (n : ℕ) : Type :=
  Quot (fun p q : PeriodBase × Cover × ℂ ↦ ∃ l : Λ, graphPolarizationTranslate n l p = q)

example (p : PeriodBase × Cover × ℂ) : GraphPolarizationPower 1 :=
  Quot.mk _ p

instance (n : ℕ) : TopologicalSpace (GraphPolarizationPower n) :=
  TopologicalSpace.coinduced (Quot.mk _ : PeriodBase × Cover × ℂ → GraphPolarizationPower n)
    inferInstance

/-- The Riemann form used to algebraize each retained fibre.
Source: `weil_period_fibre` and `weil_period_riemann`. -/
theorem graphPolarization_riemann (τ : PeriodBase) : b2_IsRiemannForm Λ (filtration τ) Q :=
  weil_period_riemann (weil_period_diag 3 1) (weil_period_normalization 3 1)
    (weil_period_normalization_sign 3 1 (by norm_num)) τ

example (τ : PeriodBase) (v w : ℂ ⊗[ℤ] Λ)
    (hv : v ∈ filtration τ) (hw : w ∈ filtration τ) : (Q).baseChange ℂ v w = 0 :=
  (graphPolarization_riemann τ).isotropic v hv w hw

/-- The weight-one decomposition for comparing the two fibre gauges.
Source: `weil_period_weight_one`. -/
theorem graphPolarization_weightOne (τ : PeriodBase) : b2_IsWeightOne Λ (filtration τ) :=
  weil_period_weight_one (weil_period_diag 3 1) (weil_period_normalization 3 1)
    (weil_period_normalization_ne 3 1 (by norm_num))
    (weil_period_normalization_sign 3 1 (by norm_num)) τ

example (τ : PeriodBase) : Disjoint (filtration τ) (b2_conjSubmodule Λ (filtration τ)) :=
  (graphPolarization_weightOne τ).1

/-- The cover map in the coordinates used by the retained theta factor.
Source: `b5_lattice` and `graphQuotientLift`. -/
def graphThetaCoordinates (τ : PeriodBase) : Cover →ₗ[ℂ] b5_V Λ (filtration τ) :=
  (b2_coord _).toLinearMap.comp ((filtration τ).mkQ.comp s)

example (τ : PeriodBase) : graphThetaCoordinates τ 0 = 0 := map_zero _

/-- The quadratic change of trivialization from the conjugate lift to the graph lift.
Source: `b5_lift`, `b5_H` and `weil_period_pairing_F`. -/
def graphPolarizationGauge (τ : PeriodBase) (z : Cover) : ℂ :=
  let t := b5_lift Λ (filtration τ) (graphPolarization_weightOne τ) (graphThetaCoordinates τ z)
  Complex.exp (Real.pi * Complex.I * (Q).baseChange ℂ (s z) (s z - t))

example (τ : PeriodBase) (z : Cover) : graphPolarizationGauge τ z ≠ 0 :=
  Complex.exp_ne_zero _

/-- A local list of cubic theta sections inducing closed immersions on the marked fibres.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §4.5;
`b54_theta_polynomial_proj_embedding`. -/
def IsGraphCubeChart (U : TopologicalSpace.Opens PeriodBase) (n : ℕ)
    (sections : (U × Cover) → (Fin (n + 1) → ℂ)) : Prop :=
  ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover)) 𝓘(ℂ, Fin (n + 1) → ℂ) ω sections ∧
  (∀ (τ : U) (l : Λ) (z : Cover),
    sections (τ, z + graphPeriodShift τ.val l) =
      graphPolarizationFactor τ.val l z ^ 3 • sections (τ, z)) ∧
  ∀ τ : U,
    ∃ j : (boundary_g34_universalFamily.univ τ.val).X.left ⟶
        ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ),
      IsClosedImmersion j ∧
      j ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
        (boundary_g34_universalFamily.univ τ.val).X.hom ∧
      ∀ z : Cover, ∃ hn : sections (τ, z) ≠ 0,
        (theta τ.val (QuotientAddGroup.mk ((filtration τ.val).mkQ (s z)))).left ≫ j =
          ComplexProjectiveSpace.vectorToProjectiveSpace (sections (τ, z)) hn

example {U : TopologicalSpace.Opens PeriodBase} {n : ℕ}
    {sections : U × Cover → (Fin (n + 1) → ℂ)} (h : IsGraphCubeChart U n sections)
    (τ : U) (z : Cover) : sections (τ, z) ≠ 0 := by
  obtain ⟨_, _, _, hvalue⟩ := h.2.2 τ
  exact (hvalue z).choose

end HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
