module

public import HodgeLean.Foundations.Library.Hilbert.IndividualBounds
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Graded hyperplane sections

The multiplication maps here use the actual homogeneous coordinate quotients.
They form the algebraic starting point for induction on the ambient dimension.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Multiplication by a linear equation on homogeneous polynomial spaces.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §2, hyperplane sequence. -/
def linearFormMul (n d : ℕ)
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1) :
    homogeneousSubmodule (Fin (n + 1)) ℂ d →ₗ[ℂ]
      homogeneousSubmodule (Fin (n + 1)) ℂ (d + 1) where
  toFun a := ⟨a.1 * l.1, a.2.mul l.2⟩
  map_add' a b := Subtype.ext (add_mul a.1 b.1 l.1)
  map_smul' c a := Subtype.ext (smul_mul_assoc c a.1 l.1)

/-- The induced multiplication on graded coordinate quotients.
Source: Nitsure, §2, the left map of the hyperplane restriction sequence. -/
def quotientLinearFormMul (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1) :
    (homogeneousSubmodule (Fin (n + 1)) ℂ d ⧸ equationSpace n I d) →ₗ[ℂ]
      (homogeneousSubmodule (Fin (n + 1)) ℂ (d + 1) ⧸ equationSpace n I (d + 1)) :=
  (equationSpace n I d).mapQ (equationSpace n I (d + 1)) (linearFormMul n d l)
    (fun a ha => I.mul_mem_right l.1 ha)

/-- Checked: a linear non-zero-divisor on the coordinate ring acts injectively on
its actual degree quotients. No choice of quotient representatives remains in the result.
Source: Nitsure, §2, injectivity in the hyperplane restriction sequence. -/
theorem quotientLinearFormMul_injective (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1)
    (hreg : ∀ a, a * l.1 ∈ I → a ∈ I) :
    Function.Injective (quotientLinearFormMul n d I l) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change (equationSpace n I (d + 1)).mkQ (linearFormMul n d l a) = 0 at hq
    have ham := (Submodule.Quotient.mk_eq_zero (equationSpace n I (d + 1))).mp hq
    have ha : a.1 ∈ I := hreg a.1 ham
    exact (Submodule.Quotient.mk_eq_zero (equationSpace n I d)).mpr ha

/-- Restriction from the coordinate quotient to its hyperplane section.
Source: Nitsure, §2, the right map of the hyperplane restriction sequence. -/
def hyperplaneRestriction (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1) :
    (homogeneousSubmodule (Fin (n + 1)) ℂ d ⧸ equationSpace n I d) →ₗ[ℂ]
      (homogeneousSubmodule (Fin (n + 1)) ℂ d ⧸
        equationSpace n (Ideal.span {l.1} ⊔ I) d) :=
  (equationSpace n I d).mapQ (equationSpace n (Ideal.span {l.1} ⊔ I) d)
    LinearMap.id (fun _ ha => Submodule.mem_sup_right ha)

/-- Checked: hyperplane restriction is surjective on the actual graded quotients.
Source: Nitsure, §2, the hyperplane restriction sequence. -/
theorem hyperplaneRestriction_surjective (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1) :
    Function.Surjective (hyperplaneRestriction n d I l) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a => exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- Checked: the kernel of hyperplane restriction is precisely multiplication by
its linear equation. Homogeneity is used to take the correct degree of each coefficient.
Source: Nitsure, §2, exactness of the hyperplane restriction sequence. -/
theorem hyperplaneRestriction_exact (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1) :
    LinearMap.range (quotientLinearFormMul n d I l) =
      LinearMap.ker (hyperplaneRestriction n (d + 1) I l) := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    induction u using Submodule.Quotient.induction_on with
    | _ a =>
      change Submodule.Quotient.mk (linearFormMul n d l a) =
        (0 : homogeneousSubmodule (Fin (n + 1)) ℂ (d + 1) ⧸
          equationSpace n (Ideal.span {l.1} ⊔ I) (d + 1))
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨a.1, rfl⟩)
  · induction q using Submodule.Quotient.induction_on with
    | _ a =>
      intro hq
      have ha : a.1 ∈ Ideal.span {l.1} ⊔ I :=
        (Submodule.Quotient.mk_eq_zero (equationSpace n (Ideal.span {l.1} ⊔ I)
          (d + 1))).mp hq
      obtain ⟨b, c, hc, hbc⟩ := Ideal.mem_span_singleton_sup.mp ha
      let H := homogeneousSubmodule (Fin (n + 1)) ℂ
      let b' := DirectSum.decompose H b d
      have hdec : b'.1 * l.1 + (DirectSum.decompose H c (d + 1) : MvPolynomial (Fin (n + 1)) ℂ) = a.1 := by
        calc
          _ = (DirectSum.decompose H (b * l.1 + c) (d + 1) : MvPolynomial (Fin (n + 1)) ℂ) := by
            rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
              DirectSum.coe_decompose_mul_add_of_right_mem H l.2]
          _ = a.1 := by rw [hbc, DirectSum.decompose_of_mem_same H a.2]
      refine ⟨Submodule.Quotient.mk b', ?_⟩
      change Submodule.Quotient.mk (linearFormMul n d l b') = Submodule.Quotient.mk a
      apply (Submodule.Quotient.eq _).mpr
      change b'.1 * l.1 - a.1 ∈ I
      rw [← hdec, sub_add_cancel_left]
      exact I.neg_mem (hI (d + 1) hc)

/-- Checked: cutting by a linear non-zero-divisor takes the first difference of
the quotient Hilbert function. This follows from the actual short exact sequence.
Source: Nitsure, §2, hyperplane induction in the proof of Theorem 2.3. -/
theorem hyperplane_hilbertFunction (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1)
    (hreg : ∀ a, a * l.1 ∈ I → a ∈ I) :
    quotientHilbertFunction n I (d + 1) = quotientHilbertFunction n I d +
      quotientHilbertFunction n (Ideal.span {l.1} ⊔ I) (d + 1) := by
  haveI := degree_quotient_finite n I (d + 1)
  have h := (hyperplaneRestriction n (d + 1) I l).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hyperplaneRestriction_surjective n (d + 1) I l),
    finrank_top, ← hyperplaneRestriction_exact n d I hI l,
    LinearMap.finrank_range_of_inj (quotientLinearFormMul_injective n d I l hreg)] at h
  exact h.symm.trans (Nat.add_comm _ _)

/-- Checked: the eventual polynomial of a regular hyperplane section is the first
difference of the original polynomial, in the same shifted degree as the exact sequence.
Source: Nitsure, §2, proof of Theorem 2.3. -/
theorem hyperplane_eventual_values (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (l : homogeneousSubmodule (Fin (n + 1)) ℂ 1)
    (hreg : ∀ a, a * l.1 ∈ I → a ∈ I) (P : Polynomial ℚ)
    (d₀ : ℕ) (hP : ∀ d ≥ d₀,
      (quotientHilbertFunction n I d : ℚ) = P.eval (d : ℚ)) :
    ∀ d ≥ d₀, (quotientHilbertFunction n (Ideal.span {l.1} ⊔ I) (d + 1) : ℚ) =
      P.eval ((d + 1 : ℕ) : ℚ) - P.eval (d : ℚ) := by
  intro d hd
  have h := congrArg (fun t : ℕ => (t : ℚ)) (hyperplane_hilbertFunction n d I hI l hreg)
  rw [Nat.cast_add, hP d hd, hP (d + 1) (hd.trans (Nat.le_succ d))] at h
  exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans h.symm)

#print axioms hyperplane_eventual_values

#print axioms hyperplane_hilbertFunction

#print axioms hyperplaneRestriction
#print axioms hyperplaneRestriction_surjective
#print axioms hyperplaneRestriction_exact

#print axioms linearFormMul
#print axioms quotientLinearFormMul
#print axioms quotientLinearFormMul_injective

end HodgeLean.Foundations.Library.Hilbert
