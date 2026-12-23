module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.SignedComplementOccurrencesProofs
import HodgeLean.Foundations.Program.G34Native.MarkedOccurrenceSupply
import HodgeLean.Foundations.Program.G34Native.MarkedContractionDegrees
import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
import HodgeLean.Foundations.Library.Curves.JacobianModel
import HodgeLean.Foundations.AbelianQuotient.Checks

/-! An implication from selected embedded cyclic Pryms supplies complementary subvarieties for the
signed copies. An implication from the quotient dimension formula and even block ranks supplies
ordered degrees for the separated contraction. The selection of the embedded factors and the marked
dimension and rank comparisons are not proved in this file. -/

@[expose] public section

noncomputable section

open HodgeLean.Adapters HodgeLean.Foundations
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

/-- Enumerate the signed copies and choose a complementary kernel for each embedded factor.
Source: G34 v1.5, Proposition 4.6, step 2; `AbelianQuotient.complement_exists`. -/
theorem signedCopies_ordered_complements
    {I B : Type*} (t : Finset B) (a : B → ℤ)
    (J : I → AbelianQuotient.Variety)
    (S : ∀ s, t → AbelianQuotient.Subvariety (J s)) :
    ∃ (r : ℕ) (e : Fin r ≃ SignedCopies t a)
      (N : ∀ s, SignedCopies t a → AbelianQuotient.Subvariety (J s)),
      ∀ s k, ccm2_IsogenyOnPoints (AbelianQuotient.additionMap (S s k.1) (N s k)) :=
  signedCopies_ordered_complements_aux t a J S

/-- Form the complementary determinant degree of each occurrence, with capacity and parity.
Source: G34 v1.5, Proposition 4.6, Spaces, classes and degrees. -/
theorem ordered_occurrence_degrees_of_totient
    {I B : Type*} {t : Finset B} {a : B → ℤ} {r : ℕ}
    (e : Fin r ≃ SignedCopies t a)
    (Q : I → Fin r → AbelianQuotient.Variety)
    (order : t → ℕ) (h : I → t → ℕ)
    (hdim : ∀ s j, 2 * TopologicalSpace.dim (Q s j).X.left =
      (order (e j).1).totient * h s (e j).1)
    (he : ∀ s b, h s b % 2 = 0) :
    ∃ m : I → Fin r → ℕ,
      (∀ s j, m s j = ((order (e j).1).totient - 1) * h s (e j).1) ∧
      (∀ s j, m s j ≤ 2 * TopologicalSpace.dim (Q s j).X.left) ∧
      (∀ s, (∑ j, m s j) % 2 = 0) :=
  ordered_occurrence_degrees_of_totient_aux e Q order h hdim he

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

private noncomputable def occurrenceJacobian
    (s : markedPrintedGeometricPrymFamily.toPrymFamily.S) : AbelianQuotient.Variety :=
  curveJacobian (markedPrintedGeometricPrymFamily.cover s).C

-- P1 supplies N at the signed-copy binder and Q for the marked Milne product.
example {B : Type*} (t : Finset B) (a : B → ℤ)
    (S : ∀ s, t → AbelianQuotient.Subvariety (occurrenceJacobian s)) :
    ∃ (r : ℕ) (e : Fin r ≃ SignedCopies t a)
      (N : ∀ s, SignedCopies t a → AbelianQuotient.Subvariety (occurrenceJacobian s))
      (Q : markedPrintedGeometricPrymFamily.toPrymFamily.S → Fin r → AbelianQuotient.Variety)
      (q : ∀ s j, AbelianQuotient.Projection (N s (e j))),
      (∀ s k, ccm2_IsogenyOnPoints (AbelianQuotient.additionMap (S s k.1) (N s k))) ∧
      (∀ s j, Q s j = (q s j).Q) ∧
      (∀ s j, Function.Surjective (Point.map (q s j).map.hom)) ∧
      (∀ s j, LinearMap.range (homPullback (q s j).map.hom 1) =
        LinearMap.ker (homPullback (N s (e j)).inclusion.hom 1)) := by
  obtain ⟨r, e, N, hN⟩ := signedCopies_ordered_complements t a occurrenceJacobian S
  obtain ⟨q, hq, _, hH1⟩ :=
    ordered_complement_quotients_of_subvarieties occurrenceJacobian (fun s j => N s (e j))
  exact ⟨r, e, N, fun s j => (q s j).Q, q, hN, fun _ _ => rfl, hq, hH1⟩

-- P2 supplies m, hm and heven and gives hc and hv for the marked Milne example.
example {B : Type*} {t : Finset B} {a : B → ℤ} {r : ℕ}
    (e : Fin r ≃ SignedCopies t a)
    (Q : markedPrintedGeometricPrymFamily.toPrymFamily.S → Fin r → AbelianQuotient.Variety)
    (order : t → ℕ) (h : markedPrintedGeometricPrymFamily.toPrymFamily.S → t → ℕ)
    (hdim : ∀ s j, 2 * TopologicalSpace.dim (Q s j).X.left =
      (order (e j).1).totient * h s (e j).1)
    (he : ∀ s b, h s b % 2 = 0) :
    ∃ m : markedPrintedGeometricPrymFamily.toPrymFamily.S → Fin r → ℕ,
      (∀ s j, m s j = ((order (e j).1).totient - 1) * h s (e j).1) ∧
      (∀ s j, m s j ≤ 2 * TopologicalSpace.dim (Q s j).X.left) ∧
      (∀ s, (∑ j, m s j) % 2 = 0) ∧
      (∀ s,
        let d := ∑ j, TopologicalSpace.dim (Q s j).X.left
        let v := ∑ j, m s j
        (2 * 4 + v = 2 * (4 + v / 2)) ∧ (v + 2 * (d - v / 2) = 2 * d)) := by
  obtain ⟨m, hmFormula, hm, heven⟩ := ordered_occurrence_degrees_of_totient e Q order h hdim he
  refine ⟨m, hmFormula, hm, heven, fun s => ?_⟩
  apply contraction_degree_equations_of_even_degree
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hm s j
  · exact heven s

open AbelianQuotient CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Foundations.Curves HodgeLean.RealDefs

private theorem zeroSub_addition_not_isogeny :
    ¬ ccm2_IsogenyOnPoints (additionMap zeroSub zeroSub) := by
  intro h
  have hz : additionMap zeroSub zeroSub =
      (1 : MonoidalCategory.tensorObj point.X point.X ⟶ E) := by
    change (fst point.X point.X ≫ zeroSub.inclusion.hom) *
      (snd point.X point.X ≫ zeroSub.inclusion.hom) = 1
    have hi : zeroSub.inclusion.hom = (1 : point.X ⟶ E) := by
      change η[E] = (1 : MonoidalCategory.tensorUnit (Over (Spec ↧ℂ)) ⟶ E)
      simp only [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [hi, MonObj.comp_one, MonObj.comp_one, one_mul]
  have hid : (1 : E ⟶ E) = 𝟙 E := by
    apply complexPoint_hom_ext
    intro p
    obtain ⟨q, hq⟩ := h.2 p
    rw [hz] at hq
    change q ≫ (1 : _ ⟶ E) = p at hq
    rw [MonObj.comp_one] at hq
    rw [MonObj.comp_one, Category.comp_id, hq]
  have := nontrivial_HQ_one_cubic
  obtain ⟨x, hx⟩ := exists_ne (0 : HQ E 1)
  have hc := congrArg (fun f : E ⟶ E => homPullback f 1 x) hid
  rw [spec_homPullback_one, spec_homPullback_id] at hc
  exact hx hc.symm

-- Two copies of the zero subvariety require two nonzero complements.
example :
    ∃ (r : ℕ) (e : Fin r ≃ SignedCopies ({()} : Finset Unit) (fun _ => -2))
      (N : SignedCopies ({()} : Finset Unit) (fun _ => -2) → Subvariety elliptic),
      r = 2 ∧ (∀ j, ccm2_IsogenyOnPoints (additionMap zeroSub (N (e j)))) ∧
        ∀ j, N (e j) ≠ zeroSub := by
  let t : Finset Unit := {()}
  obtain ⟨r, e, N, hN⟩ := signedCopies_ordered_complements t (fun _ => -2)
    (fun _ : Unit => elliptic) (fun _ _ => zeroSub)
  have hcard : Fintype.card (SignedCopies t (fun _ => -2)) = 2 := by decide +kernel
  refine ⟨r, e, N (), (Fintype.card_fin r).symm.trans ((Fintype.card_congr e).trans hcard),
    fun j => hN () (e j), fun j hj => ?_⟩
  have hjIsogeny := hN () (e j)
  rw [hj] at hjIsogeny
  exact zeroSub_addition_not_isogeny hjIsogeny

-- One occurrence of order three and rank two has complement degree two.
example (Q : Variety) (hQ : TopologicalSpace.dim Q.X.left = 2) :
    ∃ m : Unit → Fin 1 → ℕ, (∀ j, m () j = 2) ∧
      (∀ j, m () j ≤ 2 * TopologicalSpace.dim Q.X.left) ∧ (∑ j, m () j) % 2 = 0 := by
  classical
  let t : Finset Unit := {()}
  let a : Unit → ℤ := fun _ => 1
  have hcard : Fintype.card (SignedCopies t a) = 1 := by decide +kernel
  let e : Fin 1 ≃ SignedCopies t a :=
    (finCongr hcard.symm).trans (Fintype.equivFin (SignedCopies t a)).symm
  obtain ⟨m, hformula, hbound, heven⟩ := ordered_occurrence_degrees_of_totient (t := t) (a := a) e
    (fun (_ : Unit) _ => Q) (fun _ => 3) (fun _ _ => 2)
    (by intro s j; rw [hQ]; decide) (by intro s b; decide)
  exact ⟨m, fun j => (hformula () j).trans (by decide), hbound (), heven ()⟩

-- The dimension formula alone allows an odd complement degree.
example : 2 * 1 = (3 : ℕ).totient * 1 ∧ (((3 : ℕ).totient - 1) * 1) % 2 ≠ 0 := by decide

#print axioms signedCopies_ordered_complements
#print axioms ordered_occurrence_degrees_of_totient

end HodgeLean.Foundations.Program.G34Native
