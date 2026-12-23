module

public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover
public import HodgeLean.Foundations.Program.G34Native.SaturatedFactorModel
public import HodgeLean.Foundations.Program.G34Native.SaturatedCharacters
public import HodgeLean.Foundations.Program.G34Native.SaturatedTorusEmbedding
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! # Retained group-ring factors of a geometric cover

The primitive projector and quadratic generator act on the periods of the specified cover.
The construction uses the saturated integral image and its original intersection form.
-/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
open HodgeLean.Foundations HodgeLean.Foundations.Symplectic
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program.G34Native

variable {G : Type} [Group G] [Fintype G] {r : ℕ} (D : GaloisCurveCover G r)
local instance curvePeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)
local instance curvePeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_free

/-- Integral group-ring data for a primitive rational factor of a specified cover. The
quadratic generator is retained as a second group-ring element on the same curve. These are
raw operator identities; dimensions and Hodge numbers are absent.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§5.3, 12.1–12.2;
G34 v1.5, Definition 3.2 and Lemma 3.3. -/
structure CurveFactorData where
  degree : ℕ
  representation : Representation ℂ G (Fin degree → ℂ)
  irreducible : representation.IsIrreducible
  coefficient : G → ℤ
  /-- The primitive numerator has rank one on the selected complex representation. -/
  coefficient_rank : Module.finrank ℂ (LinearMap.range
    (∑ g, (coefficient g : ℂ) • representation g)) = 1
  /-- No other rational isotypic component occurs in this factor. -/
  kills_other : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ G V), τ.IsIrreducible →
      (∀ f : Representation.IntertwiningMap τ representation, f = 0) →
      (∀ f : Representation.IntertwiningMap τ (HurwitzPrymRex_barRep representation), f = 0) →
      ∑ g, (coefficient g : ℂ) • τ g = 0
  denominator : ℕ
  denominator_ne_zero : denominator ≠ 0
  projector_sq : ∀ x : b3_periodLattice ℂ D.C,
    b4_groupEnd ℂ coefficient (b4_groupEnd ℂ coefficient x) =
      denominator • b4_groupEnd ℂ coefficient x
  intersection : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C)
  intersection_spec : b3_IsIntersectionForm ℂ intersection
  quadratic_coefficient : G → ℤ
  commutes : ∀ x : b3_periodLattice ℂ D.C,
    b4_groupEnd ℂ coefficient (b4_groupEnd ℂ quadratic_coefficient x) =
      b4_groupEnd ℂ quadratic_coefficient (b4_groupEnd ℂ coefficient x)
  quadratic_sq : ∀ x : projectorLattice
      (b4_groupEnd ℂ (C := D.C) coefficient) denominator,
    b4_groupEnd ℂ quadratic_coefficient (b4_groupEnd ℂ quadratic_coefficient x) = (-3 : ℤ) • (x : b3_periodLattice ℂ D.C)
  quadratic_skew : ∀ x y : projectorLattice
      (b4_groupEnd ℂ (C := D.C) coefficient) denominator,
    intersection (b4_groupEnd ℂ quadratic_coefficient x) y =
      -intersection x (b4_groupEnd ℂ quadratic_coefficient y)

variable (B : CurveFactorData D)

/-- The actual saturated sublattice of the cover's periods.
Source: Birkenhake–Lange, §§5.3, 12.1; `projectorLattice_eq_saturation`. -/
abbrev CurveFactorData.lattice :=
  projectorLattice (b4_groupEnd ℂ (C := D.C) B.coefficient) B.denominator

/-- The quadratic operator is the restriction of the retained group-ring action.
Source: Birkenhake–Lange, §§5.3, 12.1. -/
def CurveFactorData.operator : B.lattice D →+ B.lattice D :=
  saturatedImageOperator (b4_groupEnd ℂ B.coefficient)
    (b4_groupEnd ℂ B.quadratic_coefficient) B.denominator B.commutes

/-- Pullback of the original period filtration along the integral inclusion.
Source: Birkenhake–Lange, §§5.3, 12.1. -/
abbrev CurveFactorData.filtration :=
  projectorF (b4_groupEnd ℂ (C := D.C) B.coefficient) B.denominator (b3_periodF ℂ D.C)

/-- The restricted operator satisfies the quadratic field equation.
Source: the `quadratic_sq` identity of `CurveFactorData`; G34 Lemma 3.3. -/
theorem CurveFactorData.operator_sq (x : B.lattice D) :
    B.operator D (B.operator D x) = (-3 : ℤ) • x :=
  Subtype.ext (B.quadratic_sq x)

/-- Hodge preservation follows from the holomorphic group action on the specified cover.
Source: Birkenhake–Lange, §§1.2, 12.1; `b4_groupEnd_periodF`. -/
theorem CurveFactorData.operator_preserves :
    B.filtration D ≤ (B.filtration D).comap (b2_cplxMap (B.operator D)) := by
  let p := b2_cplxMap (B.lattice D).subtype.toAddMonoidHom
  have hc : p ∘ₗ b2_cplxMap (B.operator D) =
      b2_cplxMap (b4_groupEnd ℂ B.quadratic_coefficient) ∘ₗ p := by
    ext c x
    rfl
  intro u hu
  change p (b2_cplxMap (B.operator D) u) ∈ b3_periodF ℂ D.C
  rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply]
  exact b4_groupEnd_periodF D.holomorphic_action B.quadratic_coefficient hu

/-- The abelian factor constructed from this cover and its fixed primitive projector data.
Source: Birkenhake–Lange, Theorem 4.5.1, §§5.3, 12.1; `saturatedFactor`. -/
def CurveFactorData.fiber : g32t_Sixfold :=
  saturatedFactor (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- Its H¹ marking takes values on the saturated periods of this very cover.
Source: Birkenhake–Lange, §§1.1–1.2, 12.1; `saturatedFactorH1`. -/
def CurveFactorData.h1 : HQ (B.fiber D).X 1 ≃ₗ[ℚ] (B.lattice D →+ ℚ) :=
  saturatedFactorH1 (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ D.C) (b3_isWeightOne (by simp))
    (b4_groupEnd_periodF D.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (by simp) B.intersection B.intersection_spec)
    (B.operator D) (B.operator_sq D) (B.operator_preserves D)

/-- H¹ of the factor embedded in the rational characters of the same curve's periods.
Source: Birkenhake–Lange, §§1.1–1.2, 12.1; `saturatedCharacterEquiv`. -/
def CurveFactorData.h1Image : HQ (B.fiber D).X 1 ≃ₗ[ℚ]
    LinearMap.range (saturatedCharacterExtension
      (b4_groupEnd ℂ (C := D.C) B.coefficient) B.denominator B.projector_sq) :=
  (B.h1 D).trans (saturatedCharacterEquiv _ _ B.projector_sq B.denominator_ne_zero)

end HodgeLean.Foundations.Program.G34Native
