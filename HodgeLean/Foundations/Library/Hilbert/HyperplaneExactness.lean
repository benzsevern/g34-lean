module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-! # Restricting an ideal along a regular equation

The intersection identity here is the algebraic Tor-independence step in the
hyperplane induction for uniform regularity.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Hilbert

variable {R : Type*} [CommRing R]

/-- Checked: regularity of l on R/I identifies the intersection with (l) with lI.
This is the algebraic reason the ideal sequence stays injective on a hyperplane.
Source: Nitsure, Construction of Hilbert and Quot Schemes, proof of Theorem 2.3,
the vanishing of Tor¹(O_H, O/I). -/
theorem ideal_intersection_of_regular (I : Ideal R) (l : R)
    (hreg : ∀ a, a * l ∈ I → a ∈ I) :
    I ⊓ Ideal.span {l} = Ideal.span {l} * I := by
  apply le_antisymm
  · intro a ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha.2
    have hbI : b ∈ I := hreg b (hb ▸ ha.1)
    rw [← hb]
    have hmul : l * b ∈ Ideal.span {l} * I :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton l)) hbI
    simpa only [mul_comm l b] using hmul
  · intro a ha
    exact ⟨Ideal.mul_le_right ha, Ideal.mul_le_left ha⟩

/-- The actual restriction map from I/lI to R/(l), using native module quotients.
Source: the ideal/quotient hyperplane sequence; Nitsure, proof of Theorem 2.3. -/
def idealHyperplaneMap (I : Ideal R) (l : R) :
    (I ⧸ Submodule.comap I.subtype (Ideal.span {l} * I)) →ₗ[R]
      (R ⧸ (Ideal.span {l} : Submodule R R)) :=
  (Submodule.comap I.subtype (Ideal.span {l} * I)).liftQ
    ((Ideal.span {l}).mkQ.comp I.subtype) (by
      intro a ha
      exact (Submodule.Quotient.mk_eq_zero (Ideal.span {l})).mpr (Ideal.mul_le_left ha))

/-- Checked: a regular equation on R/I makes I/lI inject into R/(l).
This retains the actual ideal modules rather than only their support or ranks.
Source: Nitsure, proof of Theorem 2.3, restriction of the ideal sequence. -/
theorem idealHyperplaneMap_injective (I : Ideal R) (l : R)
    (hreg : ∀ a, a * l ∈ I → a ∈ I) :
    Function.Injective (idealHyperplaneMap I l) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    have ha : a.1 ∈ Ideal.span {l} :=
      (Submodule.Quotient.mk_eq_zero (Ideal.span {l})).mp hq
    apply (Submodule.Quotient.mk_eq_zero (Submodule.comap I.subtype (Ideal.span {l} * I))).mpr
    change a.1 ∈ Ideal.span {l} * I
    rw [← ideal_intersection_of_regular I l hreg]
    exact ⟨a.2, ha⟩

#print axioms ideal_intersection_of_regular
#print axioms idealHyperplaneMap
#print axioms idealHyperplaneMap_injective

end HodgeLean.Foundations.Library.Hilbert
