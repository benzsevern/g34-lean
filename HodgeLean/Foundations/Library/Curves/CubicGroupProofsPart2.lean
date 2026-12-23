module

public import HodgeLean.Foundations.Library.Curves.CubicGroupProofsPart1


set_option maxHeartbeats 400000

namespace HodgeLean.Foundations.Curves

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry.ComplexPoint
open scoped TensorProduct

/-! Algebraic identities underlying the finite--finite pieces of the addition morphism.

These are stated without divisions.  Consequently they apply directly in the localizations of
the coordinate ring used for the basic-open pieces of the eventual gluing construction. -/

private theorem chord_addition_equation {R : Type*} [CommRing R] {x₁ y₁ x₂ y₂ l : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hl : l * (x₂ - x₁) = y₂ - y₁) (hu : IsUnit (x₂ - x₁)) :
    let x₃ := l ^ 2 - x₁ - x₂
    let y₃ := l * (x₁ - x₃) - y₁
    y₃ ^ 2 = x₃ ^ 3 + x₃ := by
  dsimp
  have hs : l * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1 := by
    apply hu.mul_left_cancel
    linear_combination (y₁ + y₂) * hl + h₂ - h₁
  have hk : l ^ 2 * (x₁ - x₂) - 2 * l * y₁ +
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) = 0 := by
    linear_combination -l * hl - hs
  linear_combination h₁ - (l ^ 2 - 2 * x₁ - x₂) * hk

private theorem tangentChord_addition_equation {R : Type*} [CommRing R] {x₁ y₁ x₂ y₂ l : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hl : l * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1)
    (hu : IsUnit (y₁ + y₂)) :
    let x₃ := l ^ 2 - x₁ - x₂
    let y₃ := l * (x₁ - x₃) - y₁
    y₃ ^ 2 = x₃ ^ 3 + x₃ := by
  dsimp
  have hs : l * (x₂ - x₁) = y₂ - y₁ := by
    apply hu.mul_left_cancel
    linear_combination (x₂ - x₁) * hl + h₁ - h₂
  have hk : l ^ 2 * (x₁ - x₂) - 2 * l * y₁ +
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) = 0 := by
    linear_combination -l * hs - hl
  linear_combination h₁ - (l ^ 2 - 2 * x₁ - x₂) * hk

private theorem chord_tangent_slopes_eq {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ l k : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hl : l * (x₂ - x₁) = y₂ - y₁)
    (hk : k * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1)
    (hu : IsUnit (x₂ - x₁)) (hv : IsUnit (y₁ + y₂)) : l = k := by
  apply hv.mul_right_cancel
  rw [hk]
  apply hu.mul_left_cancel
  linear_combination (y₁ + y₂) * hl + h₂ - h₁

private theorem chord_tangent_outputs_eq {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ l k : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hl : l * (x₂ - x₁) = y₂ - y₁)
    (hk : k * (y₁ + y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1)
    (hu : IsUnit (x₂ - x₁)) (hv : IsUnit (y₁ + y₂)) :
    l ^ 2 - x₁ - x₂ = k ^ 2 - x₁ - x₂ ∧
      l * (x₁ - (l ^ 2 - x₁ - x₂)) - y₁ =
        k * (x₁ - (k ^ 2 - x₁ - x₂)) - y₁ := by
  rw [chord_tangent_slopes_eq h₁ h₂ hl hk hu hv]
  exact ⟨rfl, rfl⟩

private theorem reciprocalChord_addition_equation {R : Type*} [CommRing R] {x₁ y₁ x₂ y₂ μ : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hμ : μ * (y₂ - y₁) = x₂ - x₁) (hu : IsUnit (y₂ - y₁)) :
    let A := 1 - μ ^ 2 * (x₁ + x₂)
    let B := -1 + μ ^ 2 * (2 * x₁ + x₂) - μ ^ 3 * y₁
    B ^ 2 = A ^ 3 + μ ^ 4 * A := by
  dsimp
  have hs : μ * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) = y₁ + y₂ := by
    apply hu.mul_left_cancel
    linear_combination (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) * hμ - h₂ + h₁
  have hk : μ ^ 2 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) - 2 * μ * y₁ +
      x₁ - x₂ = 0 := by
    linear_combination μ * hs + hμ
  linear_combination μ ^ 6 * h₁ +
    μ ^ 2 * (2 * μ ^ 2 * x₁ + μ ^ 2 * x₂ - 1) * hk

private theorem reciprocalTangentChord_addition_equation {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ μ : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hμ : μ * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) = y₁ + y₂)
    (hu : IsUnit (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1)) :
    let A := 1 - μ ^ 2 * (x₁ + x₂)
    let B := -1 + μ ^ 2 * (2 * x₁ + x₂) - μ ^ 3 * y₁
    B ^ 2 = A ^ 3 + μ ^ 4 * A := by
  dsimp
  have hs : μ * (y₂ - y₁) = x₂ - x₁ := by
    apply hu.mul_left_cancel
    linear_combination (y₂ - y₁) * hμ + h₂ - h₁
  have hk : μ ^ 2 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) - 2 * μ * y₁ +
      x₁ - x₂ = 0 := by
    linear_combination μ * hμ + hs
  linear_combination μ ^ 6 * h₁ +
    μ ^ 2 * (2 * μ ^ 2 * x₁ + μ ^ 2 * x₂ - 1) * hk

private theorem reciprocal_slopes_eq {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ μ ν : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hμ : μ * (y₂ - y₁) = x₂ - x₁)
    (hν : ν * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) = y₁ + y₂)
    (hu : IsUnit (y₂ - y₁))
    (hv : IsUnit (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1)) : μ = ν := by
  apply hv.mul_right_cancel
  rw [hν]
  apply hu.mul_left_cancel
  linear_combination
    (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) * hμ - h₂ + h₁

private theorem reciprocal_outputs_eq {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ μ ν : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂)
    (hμ : μ * (y₂ - y₁) = x₂ - x₁)
    (hν : ν * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1) = y₁ + y₂)
    (hu : IsUnit (y₂ - y₁))
    (hv : IsUnit (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1)) :
    1 - μ ^ 2 * (x₁ + x₂) = 1 - ν ^ 2 * (x₁ + x₂) ∧
      -1 + μ ^ 2 * (2 * x₁ + x₂) - μ ^ 3 * y₁ =
        -1 + ν ^ 2 * (2 * x₁ + x₂) - ν ^ 3 * y₁ := by
  rw [reciprocal_slopes_eq h₁ h₂ hμ hν hu hv]
  exact ⟨rfl, rfl⟩

private theorem reciprocal_coordinates_scale {R : Type*} [CommRing R]
    {x₁ y₁ x₂ l μ : R} (hμ : μ * l = 1) :
    let x₃ := l ^ 2 - x₁ - x₂
    let y₃ := l * (x₁ - x₃) - y₁
    let A := 1 - μ ^ 2 * (x₁ + x₂)
    let B := -1 + μ ^ 2 * (2 * x₁ + x₂) - μ ^ 3 * y₁
    A = μ ^ 2 * x₃ ∧ B = μ ^ 3 * y₃ := by
  dsimp
  constructor
  · linear_combination -(μ * l + 1) * hμ
  · linear_combination
      (-μ ^ 2 * (2 * x₁ + x₂) + (μ * l) ^ 2 + μ * l + 1) * hμ

private theorem reciprocal_y_chart_equation {R : Type*} [CommRing R] (A B μ t : R)
    (hAB : B ^ 2 = A ^ 3 + μ ^ 4 * A) (ht : B * t = 1) :
    μ ^ 3 * t = (μ * A * t) ^ 3 + (μ * A * t) * (μ ^ 3 * t) ^ 2 := by
  apply sub_eq_zero.mp
  calc
    μ ^ 3 * t - ((μ * A * t) ^ 3 + (μ * A * t) * (μ ^ 3 * t) ^ 2) =
        μ ^ 3 * t ^ 3 * (B ^ 2 - A ^ 3 - μ ^ 4 * A) +
          μ ^ 3 * t * (1 - (B * t) ^ 2) := by ring
    _ = 0 := by rw [hAB, ht]; ring


private theorem finite_addition_basic_opens_cover {x₁ y₁ x₂ y₂ : ℂ}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 + x₂) :
    x₂ - x₁ ≠ 0 ∨ y₁ + y₂ ≠ 0 ∨ y₂ - y₁ ≠ 0 ∨
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 1 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hxx, hys, hyd, hS⟩
  have hx : x₂ = x₁ := sub_eq_zero.mp hxx
  have hy : y₂ = y₁ := sub_eq_zero.mp hyd
  have hy₁ : y₁ = 0 := by
    rw [hy] at hys
    linear_combination (2 : ℂ)⁻¹ * hys
  have hS' : 3 * x₁ ^ 2 + 1 = 0 := by
    rw [hx] at hS
    linear_combination hS
  have hcurve : x₁ * (x₁ ^ 2 + 1) = 0 := by
    rw [hy₁, zero_pow (by norm_num : 2 ≠ 0)] at h₁
    linear_combination -h₁
  rcases mul_eq_zero.mp hcurve with hx₁ | hx₁
  · rw [hx₁] at hS'
    norm_num at hS'
  · have hx₁' : x₁ ^ 2 = -1 := by linear_combination hx₁
    rw [hx₁'] at hS'
    norm_num at hS'

noncomputable section

@[expose] public abbrev CubicGroupProofsPart2.AddA := W.toAffine.CoordinateRing
@[expose] public def CubicGroupProofsPart2.addXCoord : CubicGroupProofsPart2.AddA := AdjoinRoot.of W.toAffine.polynomial Polynomial.X
@[expose] public def CubicGroupProofsPart2.addYCoord : CubicGroupProofsPart2.AddA := AdjoinRoot.root W.toAffine.polynomial

public theorem CubicGroupProofsPart2.addA_relation : CubicGroupProofsPart2.addYCoord ^ 2 - CubicGroupProofsPart2.addXCoord ^ 3 - CubicGroupProofsPart2.addXCoord = 0 := by
  let f : ℂ →+* CubicGroupProofsPart2.AddA := algebraMap ℂ CubicGroupProofsPart2.AddA
  have hcoeff : AdjoinRoot.of W.toAffine.polynomial =
      Polynomial.eval₂RingHom f CubicGroupProofsPart2.addXCoord := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [CubicGroupProofsPart2.addXCoord, f, AdjoinRoot.algebraMap_eq']
    · simp [CubicGroupProofsPart2.addXCoord]
  have hr := AdjoinRoot.eval₂_root W.toAffine.polynomial
  rw [hcoeff, Polynomial.eval₂_eval₂RingHom_apply] at hr
  have hxy : (W.map f).toAffine.Equation CubicGroupProofsPart2.addXCoord CubicGroupProofsPart2.addYCoord := by
    rw [WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.map_polynomial]
    exact hr
  rw [WeierstrassCurve.Affine.equation_iff] at hxy
  simp [W, WeierstrassCurve.ofJ1728] at hxy
  linear_combination hxy

private abbrev AddZZ := CubicGroupProofsPart2.AddA ⊗[ℂ] CubicGroupProofsPart2.AddA
private def addX₁ : AddZZ :=
  (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord
private def addY₁ : AddZZ :=
  (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord
private def addX₂ : AddZZ :=
  (Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord
private def addY₂ : AddZZ :=
  (Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord
private def chordDenom : AddZZ := addX₂ - addX₁
private abbrev ChordRing := Localization.Away chordDenom
private def chordInv : ChordRing := IsLocalization.Away.invSelf chordDenom
private def chordMap (a : AddZZ) : ChordRing := algebraMap AddZZ ChordRing a
private def chordSlope : ChordRing := (chordMap addY₂ - chordMap addY₁) * chordInv
private def chordX : ChordRing := chordSlope ^ 2 - chordMap addX₁ - chordMap addX₂
private def chordY : ChordRing := chordSlope * (chordMap addX₁ - chordX) - chordMap addY₁

private theorem chordMap_relation_left :
    chordMap addY₁ ^ 2 = chordMap addX₁ ^ 3 + chordMap addX₁ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ ChordRing) h
  simp only [map_sub, map_pow, map_zero] at h'
  change (algebraMap AddZZ ChordRing)
      ((Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord) ^ 2 =
    (algebraMap AddZZ ChordRing)
        ((Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord) ^ 3 +
      (algebraMap AddZZ ChordRing)
        ((Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord)
  linear_combination h'

private theorem chordMap_relation_right :
    chordMap addY₂ ^ 2 = chordMap addX₂ ^ 3 + chordMap addX₂ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ ChordRing) h
  simp only [map_sub, map_pow, map_zero] at h'
  change (algebraMap AddZZ ChordRing)
      ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord) ^ 2 =
    (algebraMap AddZZ ChordRing)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord) ^ 3 +
      (algebraMap AddZZ ChordRing)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord)
  linear_combination h'

private theorem chord_denom_unit : IsUnit (chordMap addX₂ - chordMap addX₁) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨chordInv, ?_⟩
  simpa [chordInv, chordMap, chordDenom, map_sub] using
    (IsLocalization.Away.mul_invSelf chordDenom (S := ChordRing))

private theorem chordSlope_spec :
    chordSlope * (chordMap addX₂ - chordMap addX₁) =
      chordMap addY₂ - chordMap addY₁ := by
  have h : (chordMap addX₂ - chordMap addX₁) * chordInv = 1 := by
    simpa [chordInv, chordMap, chordDenom, map_sub] using
      (IsLocalization.Away.mul_invSelf chordDenom (S := ChordRing))
  calc
    chordSlope * (chordMap addX₂ - chordMap addX₁) =
        (chordMap addY₂ - chordMap addY₁) *
          ((chordMap addX₂ - chordMap addX₁) * chordInv) := by
            simp only [chordSlope]
            ring
    _ = chordMap addY₂ - chordMap addY₁ := by rw [h, mul_one]

private theorem chord_coordinates_equation : chordY ^ 2 = chordX ^ 3 + chordX := by
  exact chord_addition_equation chordMap_relation_left chordMap_relation_right chordSlope_spec
    chord_denom_unit

private def chordCoordinates : CubicGroupProofsPart2.AddA →+* ChordRing :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap ℂ ChordRing) chordX) chordY (by
    have heval (a b : ChordRing) :
        Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℂ ChordRing) a) b
          W.toAffine.polynomial = b ^ 2 - a ^ 3 - a := by
      simp [WeierstrassCurve.Affine.polynomial, W, WeierstrassCurve.ofJ1728,
        Polynomial.eval₂_eval₂RingHom_apply, Polynomial.evalEval_C]
      <;> ring
    rw [heval]
    linear_combination chord_coordinates_equation)

private theorem chordCoordinates_X : chordCoordinates CubicGroupProofsPart2.addXCoord = chordX := by
  simp [chordCoordinates, CubicGroupProofsPart2.addXCoord, AdjoinRoot.lift_of]

private theorem chordCoordinates_Y : chordCoordinates CubicGroupProofsPart2.addYCoord = chordY := by
  simp [chordCoordinates, CubicGroupProofsPart2.addYCoord]

private theorem chordCoordinates_over :
    chordCoordinates.comp (algebraMap ℂ CubicGroupProofsPart2.AddA) = algebraMap ℂ ChordRing := by
  ext c
  change chordCoordinates ((AdjoinRoot.mk W.toAffine.polynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [chordCoordinates, AdjoinRoot.algebraMap_eq']

private def chordLocal : Spec ↧ChordRing ⟶ E.left :=
  Spec.map (CommRingCat.ofHom chordCoordinates) ≫ zChartMap

private theorem chordLocal_over :
    chordLocal ≫ E.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ ChordRing)) := by
  rw [chordLocal, Category.assoc, zChartMap_over, ← Spec.map_comp]
  rw [show CommRingCat.ofHom (algebraMap ℂ CubicGroupProofsPart2.AddA) ≫
      CommRingCat.ofHom chordCoordinates =
      CommRingCat.ofHom (algebraMap ℂ ChordRing) by
    apply CommRingCat.hom_ext
    exact chordCoordinates_over]

private def tangentDenom : AddZZ := addY₁ + addY₂
private abbrev TangentRing := Localization.Away tangentDenom
private def tangentInv : TangentRing := IsLocalization.Away.invSelf tangentDenom
private def tangentMap (a : AddZZ) : TangentRing := algebraMap AddZZ TangentRing a
private def tangentSlope : TangentRing :=
  (tangentMap addX₁ ^ 2 + tangentMap addX₁ * tangentMap addX₂ +
    tangentMap addX₂ ^ 2 + 1) * tangentInv
private def tangentX : TangentRing :=
  tangentSlope ^ 2 - tangentMap addX₁ - tangentMap addX₂
private def tangentY : TangentRing :=
  tangentSlope * (tangentMap addX₁ - tangentX) - tangentMap addY₁

private theorem tangentMap_relation_left :
    tangentMap addY₁ ^ 2 = tangentMap addX₁ ^ 3 + tangentMap addX₁ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ TangentRing) h
  simp only [map_sub, map_pow, map_zero] at h'
  change (algebraMap AddZZ TangentRing)
      ((Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord) ^ 2 =
    (algebraMap AddZZ TangentRing)
        ((Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord) ^ 3 +
      (algebraMap AddZZ TangentRing)
        ((Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord)
  linear_combination h'

private theorem tangentMap_relation_right :
    tangentMap addY₂ ^ 2 = tangentMap addX₂ ^ 3 + tangentMap addX₂ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ TangentRing) h
  simp only [map_sub, map_pow, map_zero] at h'
  change (algebraMap AddZZ TangentRing)
      ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord) ^ 2 =
    (algebraMap AddZZ TangentRing)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord) ^ 3 +
      (algebraMap AddZZ TangentRing)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord)
  linear_combination h'

private theorem tangent_denom_unit :
    IsUnit (tangentMap addY₁ + tangentMap addY₂) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨tangentInv, ?_⟩
  simpa [tangentInv, tangentMap, tangentDenom, map_add] using
    (IsLocalization.Away.mul_invSelf tangentDenom (S := TangentRing))

private theorem tangentSlope_spec :
    tangentSlope * (tangentMap addY₁ + tangentMap addY₂) =
      tangentMap addX₁ ^ 2 + tangentMap addX₁ * tangentMap addX₂ +
        tangentMap addX₂ ^ 2 + 1 := by
  have h : (tangentMap addY₁ + tangentMap addY₂) * tangentInv = 1 := by
    simpa [tangentInv, tangentMap, tangentDenom, map_add] using
      (IsLocalization.Away.mul_invSelf tangentDenom (S := TangentRing))
  calc
    tangentSlope * (tangentMap addY₁ + tangentMap addY₂) =
        (tangentMap addX₁ ^ 2 + tangentMap addX₁ * tangentMap addX₂ +
          tangentMap addX₂ ^ 2 + 1) *
          ((tangentMap addY₁ + tangentMap addY₂) * tangentInv) := by
            simp only [tangentSlope]
            ring
    _ = _ := by rw [h, mul_one]

private theorem tangent_coordinates_equation : tangentY ^ 2 = tangentX ^ 3 + tangentX := by
  exact tangentChord_addition_equation tangentMap_relation_left tangentMap_relation_right
    tangentSlope_spec tangent_denom_unit

private def tangentCoordinates : CubicGroupProofsPart2.AddA →+* TangentRing :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap ℂ TangentRing) tangentX) tangentY (by
    have heval (a b : TangentRing) :
        Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℂ TangentRing) a) b
          W.toAffine.polynomial = b ^ 2 - a ^ 3 - a := by
      simp [WeierstrassCurve.Affine.polynomial, W, WeierstrassCurve.ofJ1728,
        Polynomial.eval₂_eval₂RingHom_apply, Polynomial.evalEval_C]
      <;> ring
    rw [heval]
    linear_combination tangent_coordinates_equation)

private theorem tangentCoordinates_over :
    tangentCoordinates.comp (algebraMap ℂ CubicGroupProofsPart2.AddA) = algebraMap ℂ TangentRing := by
  ext c
  change tangentCoordinates ((AdjoinRoot.mk W.toAffine.polynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [tangentCoordinates, AdjoinRoot.algebraMap_eq']

private def tangentLocal : Spec ↧TangentRing ⟶ E.left :=
  Spec.map (CommRingCat.ofHom tangentCoordinates) ≫ zChartMap

private theorem tangentLocal_over :
    tangentLocal ≫ E.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ TangentRing)) := by
  rw [tangentLocal, Category.assoc, zChartMap_over, ← Spec.map_comp]
  rw [show CommRingCat.ofHom (algebraMap ℂ CubicGroupProofsPart2.AddA) ≫
      CommRingCat.ofHom tangentCoordinates =
      CommRingCat.ofHom (algebraMap ℂ TangentRing) by
    apply CommRingCat.hom_ext
    exact tangentCoordinates_over]

/-! The first antidiagonal chart.  We first invert `y₂-y₁`, so that the reciprocal
slope `μ = (x₂-x₁)/(y₂-y₁)` is regular, and then invert the numerator `B` of the
resulting `y`-coordinate.  In the infinity chart the sum has coordinates
`u = μ A / B`, `v = μ³ / B`. -/

private def reciprocalChordDenom : AddZZ := addY₂ - addY₁
private abbrev ReciprocalChordBase := Localization.Away reciprocalChordDenom
private def reciprocalChordMap (a : AddZZ) : ReciprocalChordBase :=
  algebraMap AddZZ ReciprocalChordBase a
private def reciprocalChordInv : ReciprocalChordBase :=
  IsLocalization.Away.invSelf reciprocalChordDenom
private def reciprocalChordMu : ReciprocalChordBase :=
  (reciprocalChordMap addX₂ - reciprocalChordMap addX₁) * reciprocalChordInv
private def reciprocalChordA : ReciprocalChordBase :=
  1 - reciprocalChordMu ^ 2 * (reciprocalChordMap addX₁ + reciprocalChordMap addX₂)
private def reciprocalChordB : ReciprocalChordBase :=
  -1 + reciprocalChordMu ^ 2 *
      (2 * reciprocalChordMap addX₁ + reciprocalChordMap addX₂) -
    reciprocalChordMu ^ 3 * reciprocalChordMap addY₁
private abbrev ReciprocalChordRing := Localization.Away reciprocalChordB
private def reciprocalChordBaseMap (a : ReciprocalChordBase) : ReciprocalChordRing :=
  algebraMap ReciprocalChordBase ReciprocalChordRing a
private def reciprocalChordBInv : ReciprocalChordRing :=
  IsLocalization.Away.invSelf reciprocalChordB
private def reciprocalChordU : ReciprocalChordRing :=
  reciprocalChordBaseMap (reciprocalChordMu * reciprocalChordA) * reciprocalChordBInv
private def reciprocalChordV : ReciprocalChordRing :=
  reciprocalChordBaseMap (reciprocalChordMu ^ 3) * reciprocalChordBInv

private theorem reciprocalChordMap_relation_left :
    reciprocalChordMap addY₁ ^ 2 =
      reciprocalChordMap addX₁ ^ 3 + reciprocalChordMap addX₁ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ ReciprocalChordBase) h
  simp only [map_sub, map_pow, map_zero] at h'
  dsimp [reciprocalChordMap, addX₁, addY₁]
  linear_combination h'

private theorem reciprocalChordMap_relation_right :
    reciprocalChordMap addY₂ ^ 2 =
      reciprocalChordMap addX₂ ^ 3 + reciprocalChordMap addX₂ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ ReciprocalChordBase) h
  simp only [map_sub, map_pow, map_zero] at h'
  change (algebraMap AddZZ ReciprocalChordBase)
      ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord) ^ 2 =
    (algebraMap AddZZ ReciprocalChordBase)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord) ^ 3 +
      (algebraMap AddZZ ReciprocalChordBase)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord)
  linear_combination h'

private theorem reciprocalChord_denom_unit :
    IsUnit (reciprocalChordMap addY₂ - reciprocalChordMap addY₁) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨reciprocalChordInv, ?_⟩
  simpa [reciprocalChordInv, reciprocalChordMap, reciprocalChordDenom, map_sub] using
    (IsLocalization.Away.mul_invSelf reciprocalChordDenom (S := ReciprocalChordBase))

private theorem reciprocalChordMu_spec :
    reciprocalChordMu * (reciprocalChordMap addY₂ - reciprocalChordMap addY₁) =
      reciprocalChordMap addX₂ - reciprocalChordMap addX₁ := by
  have h : (reciprocalChordMap addY₂ - reciprocalChordMap addY₁) *
      reciprocalChordInv = 1 := by
    simpa [reciprocalChordInv, reciprocalChordMap, reciprocalChordDenom, map_sub] using
      (IsLocalization.Away.mul_invSelf reciprocalChordDenom (S := ReciprocalChordBase))
  simp only [reciprocalChordMu]
  calc
    (reciprocalChordMap addX₂ - reciprocalChordMap addX₁) * reciprocalChordInv *
        (reciprocalChordMap addY₂ - reciprocalChordMap addY₁) =
      (reciprocalChordMap addX₂ - reciprocalChordMap addX₁) *
        ((reciprocalChordMap addY₂ - reciprocalChordMap addY₁) *
          reciprocalChordInv) := by ring
    _ = _ := by rw [h, mul_one]

private theorem reciprocalChord_AB :
    reciprocalChordB ^ 2 = reciprocalChordA ^ 3 +
      reciprocalChordMu ^ 4 * reciprocalChordA := by
  exact reciprocalChord_addition_equation reciprocalChordMap_relation_left
    reciprocalChordMap_relation_right reciprocalChordMu_spec reciprocalChord_denom_unit

private theorem reciprocalChordB_inverse :
    reciprocalChordBaseMap reciprocalChordB * reciprocalChordBInv = 1 := by
  simpa [reciprocalChordBaseMap, reciprocalChordBInv] using
    (IsLocalization.Away.mul_invSelf reciprocalChordB (S := ReciprocalChordRing))

private theorem reciprocalChord_y_equation :
    reciprocalChordV = reciprocalChordU ^ 3 + reciprocalChordU * reciprocalChordV ^ 2 := by
  simpa only [reciprocalChordV, reciprocalChordU, reciprocalChordBaseMap, map_pow, map_mul] using
    reciprocal_y_chart_equation
    (reciprocalChordBaseMap reciprocalChordA)
    (reciprocalChordBaseMap reciprocalChordB)
    (reciprocalChordBaseMap reciprocalChordMu)
    reciprocalChordBInv
    (by
      have h := congrArg reciprocalChordBaseMap reciprocalChord_AB
      dsimp [reciprocalChordBaseMap] at h ⊢
      simpa only [map_pow, map_add, map_mul] using h)
    reciprocalChordB_inverse

private def reciprocalChordCoordinates : YCoordinateRing →+* ReciprocalChordRing :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (algebraMap ℂ ReciprocalChordRing) reciprocalChordU)
    reciprocalChordV (by
    simp [yAffinePolynomial, Polynomial.eval₂_eval₂RingHom_apply,
      Polynomial.evalEval_C]
    linear_combination reciprocalChord_y_equation)

private def reciprocalChordLocal : Spec ↧ReciprocalChordRing ⟶ E.left :=
  Spec.map (CommRingCat.ofHom reciprocalChordCoordinates) ≫ yChartMap

private theorem reciprocalChordCoordinates_over :
    reciprocalChordCoordinates.comp (algebraMap ℂ YCoordinateRing) =
      algebraMap ℂ ReciprocalChordRing := by
  ext c
  change reciprocalChordCoordinates ((AdjoinRoot.mk yAffinePolynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [reciprocalChordCoordinates, AdjoinRoot.algebraMap_eq']

private theorem reciprocalChordLocal_over :
    reciprocalChordLocal ≫ E.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ReciprocalChordRing)) := by
  rw [reciprocalChordLocal, Category.assoc, yChartMap_over, ← Spec.map_comp]
  rw [show CommRingCat.ofHom (algebraMap ℂ YCoordinateRing) ≫
      CommRingCat.ofHom reciprocalChordCoordinates =
      CommRingCat.ofHom (algebraMap ℂ ReciprocalChordRing) by
    apply CommRingCat.hom_ext
    exact reciprocalChordCoordinates_over]

/-! The complementary antidiagonal chart uses
`μ = (y₁+y₂)/(x₁²+x₁x₂+x₂²+1)`. -/

private def reciprocalTangentDenom : AddZZ :=
  addX₁ ^ 2 + addX₁ * addX₂ + addX₂ ^ 2 + 1

/-! The four first denominators already cover the finite--finite chart.  This is the
scheme-theoretic version of `finite_addition_basic_opens_cover`: their ideal is the unit ideal
in the tensor-product coordinate ring. -/

private def finiteAdditionDenom : Fin 4 → AddZZ
  | 0 => chordDenom
  | 1 => tangentDenom
  | 2 => reciprocalChordDenom
  | 3 => reciprocalTangentDenom

private theorem finiteAdditionDenom_span :
    Ideal.span (Set.range finiteAdditionDenom) = ⊤ := by
  let I : Ideal AddZZ := Ideal.span (Set.range finiteAdditionDenom)
  change I = ⊤
  apply I.eq_top_iff_one.mpr
  have hmem (i : Fin 4) : finiteAdditionDenom i ∈ I :=
    Ideal.subset_span (Set.mem_range_self i)
  have hdx : addX₂ - addX₁ ∈ I := by simpa [finiteAdditionDenom, chordDenom] using hmem 0
  have hys : addY₁ + addY₂ ∈ I := by simpa [finiteAdditionDenom, tangentDenom] using hmem 1
  have hyd : addY₂ - addY₁ ∈ I := by
    simpa [finiteAdditionDenom, reciprocalChordDenom] using hmem 2
  have hS : addX₁ ^ 2 + addX₁ * addX₂ + addX₂ ^ 2 + 1 ∈ I := by
    simpa [finiteAdditionDenom, reciprocalTangentDenom] using hmem 3
  have hy₁ : addY₁ ∈ I := by
    have : (2 : AddZZ) * addY₁ ∈ I := by
      convert I.sub_mem hys hyd using 1 <;> ring
    have hunit : IsUnit (2 : AddZZ) := by
      simpa only [map_ofNat] using
        (show IsUnit (2 : ℂ) from by norm_num).map (algebraMap ℂ AddZZ)
    exact (I.unit_mul_mem_iff_mem hunit).mp this
  have hcurve : addX₁ ^ 3 + addX₁ ∈ I := by
    have hrel := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
      (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
      CubicGroupProofsPart2.addA_relation
    simp only [map_sub, map_pow, map_zero] at hrel
    change addY₁ ^ 2 - addX₁ ^ 3 - addX₁ = 0 at hrel
    have hy₁sq : addY₁ ^ 2 ∈ I := I.mul_mem_left _ hy₁
    have heq : addX₁ ^ 3 + addX₁ = addY₁ ^ 2 := by linear_combination -hrel
    rwa [heq]
  have hx₁ : addX₁ ∈ I := by
    have hS' : 3 * addX₁ ^ 2 + 1 ∈ I := by
      convert I.sub_mem hS (I.mul_mem_left (addX₂ + 2 * addX₁) hdx) using 1 <;> ring
    have htwo : 2 * addX₁ ∈ I := by
      convert I.sub_mem (I.mul_mem_left 3 hcurve) (I.mul_mem_left addX₁ hS') using 1 <;> ring
    have hunit : IsUnit (2 : AddZZ) := by
      simpa only [map_ofNat] using
        (show IsUnit (2 : ℂ) from by norm_num).map (algebraMap ℂ AddZZ)
    exact (I.unit_mul_mem_iff_mem hunit).mp htwo
  have hS' : 3 * addX₁ ^ 2 + 1 ∈ I := by
    convert I.sub_mem hS (I.mul_mem_left (addX₂ + 2 * addX₁) hdx) using 1 <;> ring
  convert I.sub_mem hS' (I.mul_mem_left (3 * addX₁) hx₁) using 1 <;> ring

private def reciprocalChordCleared : AddZZ :=
  -(reciprocalChordDenom ^ 3) + chordDenom ^ 2 * reciprocalChordDenom *
      (2 * addX₁ + addX₂) - chordDenom ^ 3 * addY₁

private def reciprocalTangentCleared : AddZZ :=
  -(reciprocalTangentDenom ^ 3) + tangentDenom ^ 2 * reciprocalTangentDenom *
      (2 * addX₁ + addX₂) - tangentDenom ^ 3 * addY₁

private def finiteAdditionRefinedDenom : Fin 4 → AddZZ
  | 0 => chordDenom
  | 1 => tangentDenom
  | 2 => reciprocalChordDenom * reciprocalChordCleared
  | 3 => reciprocalTangentDenom * reciprocalTangentCleared

private theorem finiteAdditionRefinedDenom_span :
    Ideal.span (Set.range finiteAdditionRefinedDenom) = ⊤ := by
  let J : Ideal AddZZ := Ideal.span (Set.range finiteAdditionRefinedDenom)
  have hmem (i : Fin 4) : finiteAdditionRefinedDenom i ∈ J :=
    Ideal.subset_span (Set.mem_range_self i)
  have hdx : chordDenom ∈ J := by simpa [finiteAdditionRefinedDenom] using hmem 0
  have hsy : tangentDenom ∈ J := by simpa [finiteAdditionRefinedDenom] using hmem 1
  have hdy4 : reciprocalChordDenom ^ 4 ∈ J := by
    have h := hmem 2
    have h₁ := J.mul_mem_left
      (chordDenom * reciprocalChordDenom ^ 2 * (2 * addX₁ + addX₂)) hdx
    have h₂ := J.mul_mem_left (chordDenom ^ 2 * reciprocalChordDenom * addY₁) hdx
    convert J.sub_mem (J.add_mem (J.neg_mem h) h₁) h₂ using 1 <;>
      simp only [finiteAdditionRefinedDenom, reciprocalChordCleared] <;> ring
  have hS4 : reciprocalTangentDenom ^ 4 ∈ J := by
    have h := hmem 3
    have h₁ := J.mul_mem_left
      (tangentDenom * reciprocalTangentDenom ^ 2 * (2 * addX₁ + addX₂)) hsy
    have h₂ := J.mul_mem_left (tangentDenom ^ 2 * reciprocalTangentDenom * addY₁) hsy
    convert J.sub_mem (J.add_mem (J.neg_mem h) h₁) h₂ using 1 <;>
      simp only [finiteAdditionRefinedDenom, reciprocalTangentCleared] <;> ring
  have hpowers : Ideal.span ((fun x : AddZZ ↦ x ^ 4) ''
      Set.range finiteAdditionDenom) = ⊤ :=
    Ideal.span_pow_eq_top _ finiteAdditionDenom_span 4
  apply top_unique
  rw [← hpowers]
  apply Ideal.span_le.mpr
  rintro _ ⟨x, ⟨i, rfl⟩, rfl⟩
  fin_cases i
  · change chordDenom ^ 4 ∈ J
    convert J.mul_mem_left (chordDenom ^ 3) hdx using 1 <;> ring
  · change tangentDenom ^ 4 ∈ J
    convert J.mul_mem_left (tangentDenom ^ 3) hsy using 1 <;> ring
  · exact hdy4
  · exact hS4
private abbrev ReciprocalTangentBase := Localization.Away reciprocalTangentDenom
private def reciprocalTangentMap (a : AddZZ) : ReciprocalTangentBase :=
  algebraMap AddZZ ReciprocalTangentBase a
private def reciprocalTangentInv : ReciprocalTangentBase :=
  IsLocalization.Away.invSelf reciprocalTangentDenom
private def reciprocalTangentMu : ReciprocalTangentBase :=
  (reciprocalTangentMap addY₁ + reciprocalTangentMap addY₂) * reciprocalTangentInv
private def reciprocalTangentA : ReciprocalTangentBase :=
  1 - reciprocalTangentMu ^ 2 *
    (reciprocalTangentMap addX₁ + reciprocalTangentMap addX₂)
private def reciprocalTangentB : ReciprocalTangentBase :=
  -1 + reciprocalTangentMu ^ 2 *
      (2 * reciprocalTangentMap addX₁ + reciprocalTangentMap addX₂) -
    reciprocalTangentMu ^ 3 * reciprocalTangentMap addY₁
private abbrev ReciprocalTangentRing := Localization.Away reciprocalTangentB
private def reciprocalTangentBaseMap (a : ReciprocalTangentBase) : ReciprocalTangentRing :=
  algebraMap ReciprocalTangentBase ReciprocalTangentRing a
private def reciprocalTangentBInv : ReciprocalTangentRing :=
  IsLocalization.Away.invSelf reciprocalTangentB
private def reciprocalTangentU : ReciprocalTangentRing :=
  reciprocalTangentBaseMap (reciprocalTangentMu * reciprocalTangentA) * reciprocalTangentBInv
private def reciprocalTangentV : ReciprocalTangentRing :=
  reciprocalTangentBaseMap (reciprocalTangentMu ^ 3) * reciprocalTangentBInv

private theorem reciprocalTangentMap_relation_left :
    reciprocalTangentMap addY₁ ^ 2 =
      reciprocalTangentMap addX₁ ^ 3 + reciprocalTangentMap addX₁ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ ReciprocalTangentBase) h
  simp only [map_sub, map_pow, map_zero] at h'
  dsimp [reciprocalTangentMap, addX₁, addY₁]
  linear_combination h'

private theorem reciprocalTangentMap_relation_right :
    reciprocalTangentMap addY₂ ^ 2 =
      reciprocalTangentMap addX₂ ^ 3 + reciprocalTangentMap addX₂ := by
  have h := congrArg (fun a : CubicGroupProofsPart2.AddA ↦
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) a)
    CubicGroupProofsPart2.addA_relation
  have h' := congrArg (algebraMap AddZZ ReciprocalTangentBase) h
  simp only [map_sub, map_pow, map_zero] at h'
  change (algebraMap AddZZ ReciprocalTangentBase)
      ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addYCoord) ^ 2 =
    (algebraMap AddZZ ReciprocalTangentBase)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord) ^ 3 +
      (algebraMap AddZZ ReciprocalTangentBase)
        ((Algebra.TensorProduct.includeRight (R := ℂ) (A := CubicGroupProofsPart2.AddA) (B := CubicGroupProofsPart2.AddA)) CubicGroupProofsPart2.addXCoord)
  linear_combination h'

private theorem reciprocalTangent_denom_unit :
    IsUnit (reciprocalTangentMap addX₁ ^ 2 +
      reciprocalTangentMap addX₁ * reciprocalTangentMap addX₂ +
      reciprocalTangentMap addX₂ ^ 2 + 1) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨reciprocalTangentInv, ?_⟩
  simpa [reciprocalTangentInv, reciprocalTangentMap, reciprocalTangentDenom,
    map_add, map_mul, map_pow] using
    (IsLocalization.Away.mul_invSelf reciprocalTangentDenom (S := ReciprocalTangentBase))

private theorem reciprocalTangentMu_spec :
    reciprocalTangentMu *
      (reciprocalTangentMap addX₁ ^ 2 +
        reciprocalTangentMap addX₁ * reciprocalTangentMap addX₂ +
        reciprocalTangentMap addX₂ ^ 2 + 1) =
      reciprocalTangentMap addY₁ + reciprocalTangentMap addY₂ := by
  have h : (reciprocalTangentMap addX₁ ^ 2 +
      reciprocalTangentMap addX₁ * reciprocalTangentMap addX₂ +
      reciprocalTangentMap addX₂ ^ 2 + 1) * reciprocalTangentInv = 1 := by
    simpa [reciprocalTangentInv, reciprocalTangentMap, reciprocalTangentDenom,
      map_add, map_mul, map_pow] using
      (IsLocalization.Away.mul_invSelf reciprocalTangentDenom (S := ReciprocalTangentBase))
  simp only [reciprocalTangentMu]
  calc
    (reciprocalTangentMap addY₁ + reciprocalTangentMap addY₂) * reciprocalTangentInv *
        (reciprocalTangentMap addX₁ ^ 2 +
          reciprocalTangentMap addX₁ * reciprocalTangentMap addX₂ +
          reciprocalTangentMap addX₂ ^ 2 + 1) =
      (reciprocalTangentMap addY₁ + reciprocalTangentMap addY₂) *
        ((reciprocalTangentMap addX₁ ^ 2 +
          reciprocalTangentMap addX₁ * reciprocalTangentMap addX₂ +
          reciprocalTangentMap addX₂ ^ 2 + 1) * reciprocalTangentInv) := by ring
    _ = _ := by rw [h, mul_one]

private theorem reciprocalChordB_clear_denominator :
    reciprocalChordB * reciprocalChordMap reciprocalChordDenom ^ 3 =
      reciprocalChordMap reciprocalChordCleared := by
  calc
    reciprocalChordB * reciprocalChordMap reciprocalChordDenom ^ 3 =
        -(reciprocalChordMap reciprocalChordDenom ^ 3) +
          (reciprocalChordMu * reciprocalChordMap reciprocalChordDenom) ^ 2 *
            reciprocalChordMap reciprocalChordDenom *
              (2 * reciprocalChordMap addX₁ + reciprocalChordMap addX₂) -
          (reciprocalChordMu * reciprocalChordMap reciprocalChordDenom) ^ 3 *
            reciprocalChordMap addY₁ := by
      simp only [reciprocalChordB]
      ring
    _ = -(reciprocalChordMap reciprocalChordDenom ^ 3) +
          (reciprocalChordMap addX₂ - reciprocalChordMap addX₁) ^ 2 *
            reciprocalChordMap reciprocalChordDenom *
              (2 * reciprocalChordMap addX₁ + reciprocalChordMap addX₂) -
          (reciprocalChordMap addX₂ - reciprocalChordMap addX₁) ^ 3 *
            reciprocalChordMap addY₁ := by
      have hspec : reciprocalChordMu * reciprocalChordMap reciprocalChordDenom =
          reciprocalChordMap addX₂ - reciprocalChordMap addX₁ := by
        rw [show reciprocalChordMap reciprocalChordDenom =
          reciprocalChordMap addY₂ - reciprocalChordMap addY₁ by
            simp [reciprocalChordMap, reciprocalChordDenom, map_sub]]
        exact reciprocalChordMu_spec
      rw [hspec]
    _ = reciprocalChordMap reciprocalChordCleared := by
      simp only [reciprocalChordCleared, chordDenom, reciprocalChordMap,
        map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat]

private theorem reciprocalTangentB_clear_denominator :
    reciprocalTangentB * reciprocalTangentMap reciprocalTangentDenom ^ 3 =
      reciprocalTangentMap reciprocalTangentCleared := by
  calc
    reciprocalTangentB * reciprocalTangentMap reciprocalTangentDenom ^ 3 =
        -(reciprocalTangentMap reciprocalTangentDenom ^ 3) +
          (reciprocalTangentMu * reciprocalTangentMap reciprocalTangentDenom) ^ 2 *
            reciprocalTangentMap reciprocalTangentDenom *
              (2 * reciprocalTangentMap addX₁ + reciprocalTangentMap addX₂) -
          (reciprocalTangentMu * reciprocalTangentMap reciprocalTangentDenom) ^ 3 *
            reciprocalTangentMap addY₁ := by
      simp only [reciprocalTangentB]
      ring
    _ = -(reciprocalTangentMap reciprocalTangentDenom ^ 3) +
          (reciprocalTangentMap addY₁ + reciprocalTangentMap addY₂) ^ 2 *
            reciprocalTangentMap reciprocalTangentDenom *
              (2 * reciprocalTangentMap addX₁ + reciprocalTangentMap addX₂) -
          (reciprocalTangentMap addY₁ + reciprocalTangentMap addY₂) ^ 3 *
            reciprocalTangentMap addY₁ := by
      have hspec : reciprocalTangentMu * reciprocalTangentMap reciprocalTangentDenom =
          reciprocalTangentMap addY₁ + reciprocalTangentMap addY₂ := by
        rw [show reciprocalTangentMap reciprocalTangentDenom =
          reciprocalTangentMap addX₁ ^ 2 +
            reciprocalTangentMap addX₁ * reciprocalTangentMap addX₂ +
            reciprocalTangentMap addX₂ ^ 2 + 1 by
              simp [reciprocalTangentMap, reciprocalTangentDenom,
                map_add, map_mul, map_pow]]
        exact reciprocalTangentMu_spec
      rw [hspec]
    _ = reciprocalTangentMap reciprocalTangentCleared := by
      simp only [reciprocalTangentCleared, tangentDenom, reciprocalTangentMap,
        map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat]

private noncomputable def reciprocalChordRefinedEquiv :
    Localization.Away (reciprocalChordDenom * reciprocalChordCleared) ≃ₐ[AddZZ]
      ReciprocalChordRing := by
  have hu : IsUnit (reciprocalChordMap reciprocalChordDenom ^ 3) :=
    (IsLocalization.Away.algebraMap_isUnit reciprocalChordDenom).pow 3
  have ha : Associated reciprocalChordB (reciprocalChordMap reciprocalChordCleared) :=
    (associated_mul_unit_right reciprocalChordB _ hu).trans
      (.of_eq reciprocalChordB_clear_denominator)
  letI : IsLocalization.Away
      ((algebraMap AddZZ ReciprocalChordBase) reciprocalChordCleared)
      ReciprocalChordRing := IsLocalization.Away.of_associated (by
        simpa [reciprocalChordMap] using ha)
  letI : IsLocalization.Away (reciprocalChordDenom * reciprocalChordCleared)
      ReciprocalChordRing :=
    IsLocalization.Away.mul' ReciprocalChordBase ReciprocalChordRing
      reciprocalChordDenom reciprocalChordCleared
  exact IsLocalization.algEquiv
    (Submonoid.powers (reciprocalChordDenom * reciprocalChordCleared)) _ _

private noncomputable def reciprocalTangentRefinedEquiv :
    Localization.Away (reciprocalTangentDenom * reciprocalTangentCleared) ≃ₐ[AddZZ]
      ReciprocalTangentRing := by
  have hu : IsUnit (reciprocalTangentMap reciprocalTangentDenom ^ 3) :=
    (IsLocalization.Away.algebraMap_isUnit reciprocalTangentDenom).pow 3
  have ha : Associated reciprocalTangentB
      (reciprocalTangentMap reciprocalTangentCleared) :=
    (associated_mul_unit_right reciprocalTangentB _ hu).trans
      (.of_eq reciprocalTangentB_clear_denominator)
  letI : IsLocalization.Away
      ((algebraMap AddZZ ReciprocalTangentBase) reciprocalTangentCleared)
      ReciprocalTangentRing := IsLocalization.Away.of_associated (by
        simpa [reciprocalTangentMap] using ha)
  letI : IsLocalization.Away (reciprocalTangentDenom * reciprocalTangentCleared)
      ReciprocalTangentRing :=
    IsLocalization.Away.mul' ReciprocalTangentBase ReciprocalTangentRing
      reciprocalTangentDenom reciprocalTangentCleared
  exact IsLocalization.algEquiv
    (Submonoid.powers (reciprocalTangentDenom * reciprocalTangentCleared)) _ _

private noncomputable def finiteAdditionCover : (Spec ↧AddZZ).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop finiteAdditionRefinedDenom
    finiteAdditionRefinedDenom_span

private theorem reciprocalTangent_AB :
    reciprocalTangentB ^ 2 = reciprocalTangentA ^ 3 +
      reciprocalTangentMu ^ 4 * reciprocalTangentA := by
  exact reciprocalTangentChord_addition_equation reciprocalTangentMap_relation_left
    reciprocalTangentMap_relation_right reciprocalTangentMu_spec reciprocalTangent_denom_unit

private theorem reciprocalTangentB_inverse :
    reciprocalTangentBaseMap reciprocalTangentB * reciprocalTangentBInv = 1 := by
  simpa [reciprocalTangentBaseMap, reciprocalTangentBInv] using
    (IsLocalization.Away.mul_invSelf reciprocalTangentB (S := ReciprocalTangentRing))

private theorem reciprocalTangent_y_equation :
    reciprocalTangentV = reciprocalTangentU ^ 3 +
      reciprocalTangentU * reciprocalTangentV ^ 2 := by
  simpa only [reciprocalTangentV, reciprocalTangentU, reciprocalTangentBaseMap,
    map_pow, map_mul] using
    reciprocal_y_chart_equation
      (reciprocalTangentBaseMap reciprocalTangentA)
      (reciprocalTangentBaseMap reciprocalTangentB)
      (reciprocalTangentBaseMap reciprocalTangentMu)
      reciprocalTangentBInv
      (by
        have h := congrArg reciprocalTangentBaseMap reciprocalTangent_AB
        dsimp [reciprocalTangentBaseMap] at h ⊢
        simpa only [map_pow, map_add, map_mul] using h)
      reciprocalTangentB_inverse

private def reciprocalTangentCoordinates : YCoordinateRing →+* ReciprocalTangentRing :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (algebraMap ℂ ReciprocalTangentRing) reciprocalTangentU)
    reciprocalTangentV (by
      simp [yAffinePolynomial, Polynomial.eval₂_eval₂RingHom_apply,
        Polynomial.evalEval_C]
      linear_combination reciprocalTangent_y_equation)

private def reciprocalTangentLocal : Spec ↧ReciprocalTangentRing ⟶ E.left :=
  Spec.map (CommRingCat.ofHom reciprocalTangentCoordinates) ≫ yChartMap

private theorem reciprocalTangentCoordinates_over :
    reciprocalTangentCoordinates.comp (algebraMap ℂ YCoordinateRing) =
      algebraMap ℂ ReciprocalTangentRing := by
  ext c
  change reciprocalTangentCoordinates ((AdjoinRoot.mk yAffinePolynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [reciprocalTangentCoordinates, AdjoinRoot.algebraMap_eq']

private theorem reciprocalTangentLocal_over :
    reciprocalTangentLocal ≫ E.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ReciprocalTangentRing)) := by
  rw [reciprocalTangentLocal, Category.assoc, yChartMap_over, ← Spec.map_comp]
  rw [show CommRingCat.ofHom (algebraMap ℂ YCoordinateRing) ≫
      CommRingCat.ofHom reciprocalTangentCoordinates =
      CommRingCat.ofHom (algebraMap ℂ ReciprocalTangentRing) by
    apply CommRingCat.hom_ext
    exact reciprocalTangentCoordinates_over]

private noncomputable def reciprocalChordRefinedLocal :
    Spec ↧(Localization.Away (reciprocalChordDenom * reciprocalChordCleared)) ⟶ E.left :=
  Spec.map (CommRingCat.ofHom reciprocalChordRefinedEquiv.symm.toRingHom) ≫
    reciprocalChordLocal

private theorem reciprocalChordRefinedLocal_over :
    reciprocalChordRefinedLocal ≫ E.hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (Localization.Away
          (reciprocalChordDenom * reciprocalChordCleared)))) := by
  rw [reciprocalChordRefinedLocal, Category.assoc, reciprocalChordLocal_over,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  change reciprocalChordRefinedEquiv.symm ((algebraMap ℂ ReciprocalChordRing) a) =
    (algebraMap ℂ (Localization.Away
      (reciprocalChordDenom * reciprocalChordCleared))) a
  simpa only [IsScalarTower.algebraMap_apply ℂ AddZZ ReciprocalChordRing,
    IsScalarTower.algebraMap_apply ℂ AddZZ
      (Localization.Away (reciprocalChordDenom * reciprocalChordCleared))] using
    (reciprocalChordRefinedEquiv.symm.commutes (algebraMap ℂ AddZZ a))

private noncomputable def reciprocalTangentRefinedLocal :
    Spec ↧(Localization.Away (reciprocalTangentDenom * reciprocalTangentCleared)) ⟶ E.left :=
  Spec.map (CommRingCat.ofHom reciprocalTangentRefinedEquiv.symm.toRingHom) ≫
    reciprocalTangentLocal

private theorem reciprocalTangentRefinedLocal_over :
    reciprocalTangentRefinedLocal ≫ E.hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (Localization.Away
          (reciprocalTangentDenom * reciprocalTangentCleared)))) := by
  rw [reciprocalTangentRefinedLocal, Category.assoc, reciprocalTangentLocal_over,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  change reciprocalTangentRefinedEquiv.symm ((algebraMap ℂ ReciprocalTangentRing) a) =
    (algebraMap ℂ (Localization.Away
      (reciprocalTangentDenom * reciprocalTangentCleared))) a
  simpa only [IsScalarTower.algebraMap_apply ℂ AddZZ ReciprocalTangentRing,
    IsScalarTower.algebraMap_apply ℂ AddZZ
      (Localization.Away (reciprocalTangentDenom * reciprocalTangentCleared))] using
    (reciprocalTangentRefinedEquiv.symm.commutes (algebraMap ℂ AddZZ a))

private noncomputable def finiteAdditionLocal
    (i : Fin 4) : finiteAdditionCover.openCover.X i ⟶ E.left := by
  refine Fin.cases chordLocal ?_ i
  intro i
  refine Fin.cases tangentLocal ?_ i
  intro i
  refine Fin.cases reciprocalChordRefinedLocal ?_ i
  intro i
  refine Fin.cases reciprocalTangentRefinedLocal ?_ i
  intro j
  exact Fin.elim0 j

private noncomputable def finiteAdditionGlued
    (h : ∀ i j,
      pullback.fst (finiteAdditionCover.openCover.f i)
          (finiteAdditionCover.openCover.f j) ≫ finiteAdditionLocal i =
        pullback.snd (finiteAdditionCover.openCover.f i)
          (finiteAdditionCover.openCover.f j) ≫ finiteAdditionLocal j) :
    Spec ↧AddZZ ⟶ E.left :=
  finiteAdditionCover.openCover.glueMorphisms finiteAdditionLocal h

private theorem finiteAdditionGlued_restrict
    (h : ∀ i j,
      pullback.fst (finiteAdditionCover.openCover.f i)
          (finiteAdditionCover.openCover.f j) ≫ finiteAdditionLocal i =
        pullback.snd (finiteAdditionCover.openCover.f i)
          (finiteAdditionCover.openCover.f j) ≫ finiteAdditionLocal j)
    (i : Fin 4) :
    finiteAdditionCover.openCover.f i ≫ finiteAdditionGlued h =
      finiteAdditionLocal i := by
  exact finiteAdditionCover.openCover.ι_glueMorphisms finiteAdditionLocal h i

/-! Transport the four finite--finite formula domains from affine spectra to the actual
product scheme.  These are the open immersions that will form the finite part of the gluing
cover. -/

private noncomputable def zzTensorIso :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ CubicGroupProofsPart2.AddA))) ⊗
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ CubicGroupProofsPart2.AddA)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ AddZZ))) :=
  Over.isoMk (pullbackSpecIso ℂ CubicGroupProofsPart2.AddA CubicGroupProofsPart2.AddA) (pullbackSpecIso_hom_base ℂ CubicGroupProofsPart2.AddA CubicGroupProofsPart2.AddA)

private noncomputable def zzToProduct : Spec ↧AddZZ ⟶ (E ⊗ E).left :=
  zzTensorIso.inv.left ≫ (CubicGroupProofsPart1.zChartOver ⊗ₘ CubicGroupProofsPart1.zChartOver).left

private noncomputable def chordDomain : Spec ↧ChordRing ⟶ (E ⊗ E).left :=
  Spec.map (CommRingCat.ofHom (algebraMap AddZZ ChordRing)) ≫ zzToProduct

private noncomputable def tangentDomain : Spec ↧TangentRing ⟶ (E ⊗ E).left :=
  Spec.map (CommRingCat.ofHom (algebraMap AddZZ TangentRing)) ≫ zzToProduct

private noncomputable def reciprocalChordDomain :
    Spec ↧ReciprocalChordRing ⟶ (E ⊗ E).left :=
  Spec.map (CommRingCat.ofHom (algebraMap ReciprocalChordBase ReciprocalChordRing)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap AddZZ ReciprocalChordBase)) ≫ zzToProduct

private noncomputable def reciprocalTangentDomain :
    Spec ↧ReciprocalTangentRing ⟶ (E ⊗ E).left :=
  Spec.map (CommRingCat.ofHom (algebraMap ReciprocalTangentBase ReciprocalTangentRing)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap AddZZ ReciprocalTangentBase)) ≫ zzToProduct

private instance : IsOpenImmersion zzToProduct := by
  letI : IsOpenImmersion CubicGroupProofsPart1.zChartOver.left := by
    change IsOpenImmersion zChartMap
    dsimp [zChartMap]
    infer_instance
  dsimp [zzToProduct]
  rw [Over.tensorHom_left]
  infer_instance

private instance : IsOpenImmersion chordDomain := by
  dsimp [chordDomain]
  infer_instance

private instance : IsOpenImmersion tangentDomain := by
  dsimp [tangentDomain]
  infer_instance

private instance : IsOpenImmersion reciprocalChordDomain := by
  dsimp [reciprocalChordDomain]
  infer_instance

private instance : IsOpenImmersion reciprocalTangentDomain := by
  dsimp [reciprocalTangentDomain]
  infer_instance

end

end HodgeLean.Foundations.Curves
