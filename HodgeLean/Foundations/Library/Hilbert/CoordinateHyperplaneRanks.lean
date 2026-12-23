module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateHomogeneousPreimages
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneSections
public import HodgeLean.Foundations.Library.Hilbert.SaturationBounds

@[expose] public section

/-! # Coordinate hyperplane Hilbert ranks -/
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Coordinate projection on the actual homogeneous form spaces. -/
def coordinateProjectionGrade (n d : ℕ) :
    homogeneousSubmodule (Fin (n + 1 + 1)) ℂ d →ₗ[ℂ]
      homogeneousSubmodule (Fin (n + 1)) ℂ d where
  toFun a := ⟨coordinateProjection n a, coordinateProjection_homogeneous n d a a.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Checked: after adjoining the coordinate equation, the degree-d quotient
has the rank of the actual image ideal in the smaller polynomial ring.
Source: Hartshorne II.5, the graded coordinate ring of a hyperplane section. -/
theorem coordinateProjection_quotientHilbertFunction (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ)) :
    quotientHilbertFunction (n + 1) (Ideal.span {X 0} ⊔ I) d =
      quotientHilbertFunction n (coordinateHyperplaneImageIdeal n I) d := by
  let K : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ) := Ideal.span {X 0} ⊔ I
  let J := coordinateHyperplaneImageIdeal n I
  let f := coordinateProjectionGrade n d
  have hK : K ≤ J.comap (coordinateProjection n).toRingHom := by
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro a rfl
      change coordinateProjection n (X 0) ∈ J
      rw [coordinateProjection_zero]
      exact J.zero_mem
    · intro a ha
      exact Ideal.mem_map_of_mem (coordinateProjection n).toRingHom ha
  let F := (equationSpace (n + 1) K d).mapQ (equationSpace n J d) f
    (fun a ha => hK ha)
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      have ha : coordinateProjection n a.1 ∈ J :=
        (Submodule.Quotient.mk_eq_zero (equationSpace n J d)).mp hq
      obtain ⟨b, hb, heq⟩ := (Ideal.mem_map_iff_of_surjective
        (coordinateProjection n).toRingHom
        (coordinateProjection_rightInverse n).surjective).mp ha
      have hab : a.1 - b ∈ Ideal.span ({X 0} : Set (MvPolynomial (Fin (n + 1 + 1)) ℂ)) := by
        rw [← coordinateProjection_ker]
        change coordinateProjection n (a.1 - b) = 0
        rw [map_sub]
        change coordinateProjection n a.1 - (coordinateProjection n).toRingHom b = 0
        rw [heq, sub_self]
      apply (Submodule.Quotient.mk_eq_zero (equationSpace (n + 1) K d)).mpr
      have hmem := K.add_mem (show a.1 - b ∈ K from Submodule.mem_sup_left hab)
        (show b ∈ K from Submodule.mem_sup_right hb)
      change a.1 ∈ K
      simpa only [sub_add_cancel] using hmem
  have hsurj : Function.Surjective F := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      let b : homogeneousSubmodule (Fin (n + 1 + 1)) ℂ d :=
        ⟨MvPolynomial.rename Fin.succ a.1, a.2.rename_isHomogeneous⟩
      refine ⟨Submodule.Quotient.mk b, ?_⟩
      change Submodule.Quotient.mk (f b) = Submodule.Quotient.mk a
      congr 1
      apply Subtype.ext
      exact coordinateProjection_rightInverse n a.1
  exact (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).finrank_eq

/-- The saturated image ideal in the lower-dimensional coordinate ring. -/
def saturatedCoordinateHyperplaneIdeal (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ)) : SaturatedIdeal n where
  ideal := irrelevantSaturation n (coordinateHyperplaneImageIdeal n I)
  homogeneous := irrelevantSaturation_homogeneous n _
    (coordinateHyperplaneImageIdeal_homogeneous n I hI)
  saturated := irrelevantSaturation_saturated n _

/-- Checked: a regular coordinate section has the backward-difference Hilbert
polynomial in the actual smaller polynomial ring, before saturation.
Source: Nitsure §2, the hyperplane sequence and Hilbert polynomial differences. -/
theorem coordinateHyperplaneImage_eventual_polynomial (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ))
    (hreg : ∀ a, a * X 0 ∈ I → a ∈ I) (P : Polynomial ℚ)
    (hP : ∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction (n + 1) I d : ℚ) = P.eval (d : ℚ)) :
    ∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction n (coordinateHyperplaneImageIdeal n I) d : ℚ) =
        (P - P.comp (Polynomial.X - 1)).eval (d : ℚ) := by
  obtain ⟨b, hb⟩ := hP
  refine ⟨b + 1, fun d hd => ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have h := hyperplane_eventual_values (n + 1) I hI ⟨X 0, isHomogeneous_X ℂ 0⟩
    hreg P b hb e (by omega)
  rw [coordinateProjection_quotientHilbertFunction] at h
  simpa only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_one, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

/-- Checked: saturating the actual coordinate section preserves its
backward-difference Hilbert polynomial. This constructs the polynomial part
of the hyperplane comparison without any open cohomology statement.
Source: Hartshorne II.5, saturation and eventual graded ranks; Nitsure §2. -/
theorem saturatedCoordinateHyperplaneIdeal_eventual_polynomial (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1 + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1 + 1)) ℂ))
    (hreg : ∀ a, a * X 0 ∈ I → a ∈ I) (P : Polynomial ℚ)
    (hP : ∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction (n + 1) I d : ℚ) = P.eval (d : ℚ)) :
    ∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction n (saturatedCoordinateHyperplaneIdeal n I hI).ideal d : ℚ) =
        (P - P.comp (Polynomial.X - 1)).eval (d : ℚ) := by
  obtain ⟨b, hb⟩ := coordinateHyperplaneImage_eventual_polynomial n I hI hreg P hP
  obtain ⟨c, hc⟩ := saturation_eventual_coordinate_rank n (coordinateHyperplaneImageIdeal n I)
    (coordinateHyperplaneImageIdeal_homogeneous n I hI)
  refine ⟨max b c, fun d hd => ?_⟩
  have hr : quotientHilbertFunction n (saturatedCoordinateHyperplaneIdeal n I hI).ideal d =
      quotientHilbertFunction n (coordinateHyperplaneImageIdeal n I) d := hc d (by omega)
  rw [hr]
  exact hb d (by omega)

#print axioms saturatedCoordinateHyperplaneIdeal
#print axioms coordinateHyperplaneImage_eventual_polynomial
#print axioms saturatedCoordinateHyperplaneIdeal_eventual_polynomial
#print axioms coordinateProjectionGrade
#print axioms coordinateProjection_quotientHilbertFunction
end HodgeLean.Foundations.Library.Hilbert
