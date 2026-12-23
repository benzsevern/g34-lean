module

public import HodgeLean.Papers.G34.Assembly.Prop46

/-!
# The contraction degree of the Schoen dual on the actual ordered complement

The `degree` field of `Prop46.SchoenDual` holds at the actual selected quotients: twice the
complementary codimension equals the total retained rank. It is arithmetic from the quotient
dimension formula, the product dimension formula, positivity of the totient and the parity of
the occurrence degrees.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

attribute [local irreducible] markedComplementQuotient

namespace Prop46

/-- Degree arithmetic for ordered factors: if each factor has doubled dimension `φ j * ρ j`
with `1 ≤ φ j`, and the tail degrees `(φ j - 1) * ρ j` have even total, then the total `ρ`
is twice the dimension left after removing half the tail degree.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public theorem degree_identity {r : ℕ} (φ ρ δ : Fin r → ℕ)
    (hdim : ∀ j, 2 * δ j = φ j * ρ j) (hφ : ∀ j, 1 ≤ φ j)
    (heven : (∑ j, (φ j - 1) * ρ j) % 2 = 0) :
    (∑ j, ρ j) = 2 * ((∑ j, δ j) - (∑ j, (φ j - 1) * ρ j) / 2) := by
  have hd : 2 * (∑ j, δ j) = ∑ j, φ j * ρ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hdim j
  have hsplit : (∑ j, (φ j - 1) * ρ j) + (∑ j, ρ j) = ∑ j, φ j * ρ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (hφ j)]
  generalize (∑ j, (φ j - 1) * ρ j) = A at hsplit heven ⊢
  generalize (∑ j, ρ j) = R at hsplit ⊢
  generalize (∑ j, δ j) = D at hd ⊢
  generalize (∑ j, φ j * ρ j) = P at hd hsplit
  omega

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The Schoen dual's contraction degree on the actual ordered complement: the total retained
rank is twice the complementary codimension `complementDimension s - tailHalfDegree s`.
This is the exact type of the `degree` field of `Prop46.SchoenDual`.
Source: G34 v1.5, §4.2, Proposition 4.6, Spaces, classes and degrees (checked against source). -/
public theorem schoenDual_degree (s : PrintedCoverIndex) :
    (∑ j, rank s (markedOrderedComplementEquiv j).1) =
      2 * (complementDimension s - tailHalfDegree s) := by
  have hdim : complementDimension s =
      ∑ j, TopologicalSpace.dim (markedComplementQuotient s j).Q.X.left :=
    orderedProductVariety_dim_eq_sum (fun j => (markedComplementQuotient s j).Q)
  have hφ (j : Fin markedOrderedComplementCount) :
      1 ≤ (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient := by
    have h3 := (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).three_le
    exact Nat.totient_pos.mpr (by omega)
  have heven := g34_actual_prop46_degrees.2 s
  have key := degree_identity
    (fun j => (OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient)
    (fun j => rank s (markedOrderedComplementEquiv j).1)
    (fun j => TopologicalSpace.dim (markedComplementQuotient s j).Q.X.left)
    (markedComplementQuotient_dim s) hφ heven
  rw [hdim]
  exact key

#print axioms degree_identity
#print axioms schoenDual_degree

end Prop46

end HodgeLean.Foundations.Program.G34Native
