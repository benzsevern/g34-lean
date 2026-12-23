module

public import HodgeLean.Foundations.Program.G34Native.Assembly.SameFamilySpreadContractsDefs

/-! # Same-family forward incidence

Implication from the class laws of the marked relative Hilbert realization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits MvPolynomial Set
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Singular
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold BigOperators UpperHalfPlane
open Filter Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "Polys" => {p : Polynomial ℚ // Polynomial.natDegree p = 4}

set_option maxHeartbeats 400000 in
/-- Restricted classes along Hilbert points over equal polynomials agree. -/
private theorem restrictedClass_congr (A : Spread.ActualIncidenceData) (m : B) (p p' : Polys)
    (e : p = p') (a : Spread.HilbertPoint (A.hilbertSpace p.val p.property) (A.q m))
    (a' : Spread.HilbertPoint (A.hilbertSpace p'.val p'.property) (A.q m)) (haa : HEq a' a) :
    Top.restrictedHilbertClass ((F).univ m).X (f1_weilDegree ((F).univ m))
        (Spread.sameFamilyRestrictedIdeal A.fibreIso A.hilbertSpace A.universalIdeal (p := p') a') =
      Top.restrictedHilbertClass ((F).univ m).X (f1_weilDegree ((F).univ m))
        (Spread.sameFamilyRestrictedIdeal A.fibreIso A.hilbertSpace A.universalIdeal (p := p) a) := by
  subst e
  cases eq_of_heq haa
  rfl

namespace SameFamilySpreadContractsProofs

set_option maxHeartbeats 400000 in
/-- Joining two Hilbert words end to end adds their classes.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
theorem hilbertWordClass_append (A : Spread.ActualIncidenceData) (m : B) {ℓ₁ ℓ₂ : ℕ}
    (P₁ : Fin ℓ₁ → Polys) (P₂ : Fin ℓ₂ → Polys)
    (h₁ : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P₁ j).val (P₁ j).property) (A.q m))
    (h₂ : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P₂ j).val (P₂ j).property) (A.q m)) :
    ∃ h : ∀ j, Spread.HilbertPoint
        (A.hilbertSpace (Fin.append P₁ P₂ j).val (Fin.append P₁ P₂ j).property) (A.q m),
      A.hilbertWordClass m P₁ h₁ + A.hilbertWordClass m P₂ h₂ =
        A.hilbertWordClass m (Fin.append P₁ P₂) h := by
  refine ⟨fun j ↦ Fin.addCases
    (motive := fun j ↦ Spread.HilbertPoint
      (A.hilbertSpace (Fin.append P₁ P₂ j).val (Fin.append P₁ P₂ j).property) (A.q m))
    (fun k ↦ cast (congrArg (fun p : Polys ↦
      Spread.HilbertPoint (A.hilbertSpace p.val p.property) (A.q m))
        (Fin.append_left P₁ P₂ k).symm) (h₁ k))
    (fun k ↦ cast (congrArg (fun p : Polys ↦
      Spread.HilbertPoint (A.hilbertSpace p.val p.property) (A.q m))
        (Fin.append_right P₁ P₂ k).symm) (h₂ k)) j, ?_⟩
  unfold Spread.ActualIncidenceData.hilbertWordClass
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦
      (restrictedClass_congr A m _ _ (Fin.append_left P₁ P₂ k).symm _ _ ?_).symm)
    (Finset.sum_congr rfl fun k _ ↦
      (restrictedClass_congr A m _ _ (Fin.append_right P₁ P₂ k).symm _ _ ?_).symm)
  · simp only [Fin.addCases_left]
    exact cast_heq _ _
  · simp only [Fin.addCases_right]
    exact cast_heq _ _

#print axioms hilbertWordClass_append

end SameFamilySpreadContractsProofs

set_option maxHeartbeats 400000 in
/-- Supplier obligation: forward incidence at the marked Hilbert realization that the Top
application consumes, with the type of `hRelative` at that instance. Wiring from the class-level
laws `A.Canonical`: each effective class is a sum of prime component classes, `represents` turns
each into a Hilbert word, the words are joined end to end, and `resolves` with `label_eq` gives
the resolution point.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
theorem g34_same_family_incidence_target_aux (A : Spread.ActualIncidenceData) (hA : A.Canonical) :
    ∀ m v, v ∈ f1_fibreClasses (F).univ A.frame m →
      ∃ i, ∃ p : A.resolution i, A.projection i p = m ∧ A.label i p = v := by
  rintro m _ ⟨w, hw, rfl⟩
  have hword : ∃ (ℓ : ℕ) (P : Fin ℓ → Polys)
      (h : ∀ j, Spread.HilbertPoint (A.hilbertSpace (P j).val (P j).property) (A.q m)),
      w = A.hilbertWordClass m P h := by
    have hw' : w ∈ AddSubmonoid.closure {c | ∃ (x : ((F).univ m).X.left)
        (hx : Order.coheight x = f1_weilDegree ((F).univ m)),
        c = cycleComponentSheafClass ((F).univ m).X x hx} := hw
    clear hw
    induction hw' using AddSubmonoid.closure_induction with
    | mem c hc =>
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨ℓ, P, h, hP⟩ := hA.represents m (ccm3_primeIdeal ((F).univ m).X.left x)
      exact ⟨ℓ, P, h, (Spread.restrictedHilbertClass_prime m x hx).symm.trans hP⟩
    | zero => exact ⟨0, Fin.elim0, fun j ↦ j.elim0, (Finset.sum_of_isEmpty _).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨ℓ₁, P₁, h₁, rfl⟩ := ha
      obtain ⟨ℓ₂, P₂, h₂, rfl⟩ := hb
      obtain ⟨h, hsum⟩ := SameFamilySpreadContractsProofs.hilbertWordClass_append A m P₁ P₂ h₁ h₂
      exact ⟨ℓ₁ + ℓ₂, Fin.append P₁ P₂, h, hsum⟩
  obtain ⟨ℓ, P, h, rfl⟩ := hword
  obtain ⟨i, p, hp, hwc⟩ := hA.resolves m ℓ P h
  exact ⟨i, p, hp, (hA.label_eq i p).trans hwc⟩

#print axioms g34_same_family_incidence_target_aux

end HodgeLean.Foundations.Program.G34Native
