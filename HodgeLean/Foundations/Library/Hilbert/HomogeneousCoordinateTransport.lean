module

public import HodgeLean.Foundations.Library.Hilbert.LinearCoordinateChange
public import HodgeLean.Foundations.Library.Hilbert.CoordinateHomogeneousPreimages
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-! # Saturation and Hilbert ranks under homogeneous coordinate changes -/
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Ideal membership after an algebra automorphism can be tested by its inverse. -/
theorem homogeneous_map_mem_iff {n : ℕ}
    (e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (a : MvPolynomial (Fin (n + 1)) ℂ) :
    a ∈ I.map e.toRingHom ↔ e.symm a ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · rintro ⟨b, hb, rfl⟩
    change e.symm (e b) ∈ I
    rw [e.symm_apply_apply]
    exact hb
  · intro h
    exact ⟨e.symm a, h, e.apply_symm_apply a⟩

/-- The actual linear equivalence of ordinary homogeneous form spaces. -/
def homogeneousFormEquiv {n : ℕ}
    (e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (he : ∀ d a, a.IsHomogeneous d →
      (e a).IsHomogeneous d ∧ (e.symm a).IsHomogeneous d) (d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) ℂ d ≃ₗ[ℂ]
      homogeneousSubmodule (Fin (n + 1)) ℂ d where
  toFun a := ⟨e a, (he d a a.2).1⟩
  invFun a := ⟨e.symm a, (he d a a.2).2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv a := Subtype.ext (e.apply_symm_apply a)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)

/-- Checked: changing homogeneous coordinates preserves saturation by all
forms of a common degree.
Source: Hartshorne II.5, saturation by the irrelevant ideal. -/
theorem homogeneous_map_saturated {n : ℕ}
    (e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (he : ∀ d a, a.IsHomogeneous d →
      (e a).IsHomogeneous d ∧ (e.symm a).IsHomogeneous d)
    (I : SaturatedIdeal n) :
    ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I.ideal.map e.toRingHom) → a ∈ I.ideal.map e.toRingHom := by
  intro a ⟨d, hd⟩
  rw [homogeneous_map_mem_iff]
  apply I.saturated
  refine ⟨d, fun b => ?_⟩
  have h := hd ⟨e b, (he d b b.2).1⟩
  rw [homogeneous_map_mem_iff] at h
  simpa only [map_mul, AlgEquiv.symm_apply_apply] using h

/-- Checked: homogeneous ideal generators remain homogeneous under the
coordinate substitution.
Source: Hartshorne II.5, homogeneous ideals and projective coordinate changes. -/
theorem homogeneous_map_homogeneous {n : ℕ}
    (e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (he : ∀ d a, a.IsHomogeneous d →
      (e a).IsHomogeneous d ∧ (e.symm a).IsHomogeneous d)
    (I : SaturatedIdeal n) :
    (I.ideal.map e.toRingHom).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) := by
  exact homogeneous_ideal_map_homogeneous e.toAlgHom (fun d a ha => (he d a ha).1)
    I.ideal I.homogeneous

/-- The transported ideal with its actual homogeneity and saturation proofs. -/
def homogeneousSaturatedIdealMap {n : ℕ}
    (e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (he : ∀ d a, a.IsHomogeneous d →
      (e a).IsHomogeneous d ∧ (e.symm a).IsHomogeneous d)
    (I : SaturatedIdeal n) : SaturatedIdeal n where
  ideal := I.ideal.map e.toRingHom
  homogeneous := homogeneous_map_homogeneous e he I
  saturated := homogeneous_map_saturated e he I

/-- Checked: the coordinate Hilbert function is unchanged in every degree,
not merely eventually, under a homogeneous algebra automorphism.
Source: Hartshorne II.5, homogeneous coordinate changes and graded quotients. -/
theorem homogeneous_map_hilbertFunction {n : ℕ}
    (e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (he : ∀ d a, a.IsHomogeneous d →
      (e a).IsHomogeneous d ∧ (e.symm a).IsHomogeneous d)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) :
    quotientHilbertFunction n (I.map e.toRingHom) d = quotientHilbertFunction n I d := by
  let E := homogeneousFormEquiv e he d
  have hmap : (equationSpace n I d).map E.toLinearMap =
      equationSpace n (I.map e.toRingHom) d := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      change e b ∈ I.map e.toRingHom
      rw [homogeneous_map_mem_iff, AlgEquiv.symm_apply_apply]
      exact hb
    · intro ha
      refine ⟨E.symm a, ?_, E.apply_symm_apply a⟩
      exact (homogeneous_map_mem_iff e I a).mp ha
  exact (Submodule.Quotient.equiv _ _ E hmap).finrank_eq.symm

#print axioms homogeneous_map_mem_iff
#print axioms homogeneousFormEquiv
#print axioms homogeneous_map_saturated
#print axioms homogeneous_map_homogeneous
#print axioms homogeneousSaturatedIdealMap
#print axioms homogeneous_map_hilbertFunction
end HodgeLean.Foundations.Library.Hilbert
