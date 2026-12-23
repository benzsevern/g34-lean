module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedOccurrenceSupplyProofs
import HodgeLean.Foundations.Library.Algebra.SignedCopies
import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
import HodgeLean.Foundations.Program.G34Native.SignedSchoenContractionChecksProofs
import HodgeLean.Foundations.Library.Curves.JacobianModel

/-! An implication from specified kernel subvarieties gives ordered algebraic quotient factors. The
marked-family example enumerates selected signed copies and supplies the count and quotient factors
to the Proposition 4.6 assembly. The selection of the complementary kernel subvarieties is not
proved in this file. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

/-- Choose the quotient of the specified subvariety for each occurrence and
identify its pullback in the original Jacobian's rational cohomology.
Source: G34 v1.5, Proposition 4.6, step 2; Mumford, Abelian Varieties, §§7–8;
`AbelianQuotient.quotient_exists` and `AbelianQuotient.quotient_h1`. -/
theorem ordered_complement_quotients_of_subvarieties
    {I : Type*} {r : ℕ}
    (J : I → AbelianQuotient.Variety)
    (N : ∀ s, Fin r → AbelianQuotient.Subvariety (J s)) :
    ∃ q : ∀ s j, AbelianQuotient.Projection (N s j),
      (∀ s j, Function.Surjective (Point.map (q s j).map.hom)) ∧
      (∀ s j, {x : ComplexPoint (J s).X | Point.map (q s j).map.hom x = 1} =
        Set.range (Point.map (N s j).inclusion.hom)) ∧
      (∀ s j, LinearMap.range (homPullback (q s j).map.hom 1) =
        LinearMap.ker (homPullback (N s j).inclusion.hom 1)) :=
  ordered_complement_quotients_of_subvarieties_aux J N

local notation "markedFamily" => markedPrintedGeometricPrymFamily.toPrymFamily

local notation "markedPrintedGeometricPrymFamily_prop46_of_separated_kernel" =>
  markedPrintedGeometricPrymFamily_prop46_of_separated_kernel_aux
private def markedOccurrenceJacobian (s : (markedFamily).S) : AbelianQuotient.Variety :=
  curveJacobian (markedPrintedGeometricPrymFamily.cover s).C

-- Enumerate the signed copies once and use their quotient varieties at both binders.
example {B : Type*} (t : Finset B) (a : B → ℤ)
    (N : ∀ s, SignedCopies t a → AbelianQuotient.Subvariety (markedOccurrenceJacobian s)) :
    ∃ (r : ℕ) (e : Fin r ≃ SignedCopies t a)
      (Q : (markedFamily).S → Fin r → AbelianQuotient.Variety)
      (q : ∀ s j, AbelianQuotient.Projection (N s (e j))),
      (∀ s j, Q s j = (q s j).Q) ∧
      (∀ s j, LinearMap.range (homPullback (q s j).map.hom 1) =
        LinearMap.ker (homPullback (N s (e j)).inclusion.hom 1)) := by
  classical
  let r := Fintype.card (SignedCopies t a)
  let e : Fin r ≃ SignedCopies t a := (Fintype.equivFin (SignedCopies t a)).symm
  obtain ⟨q, _, _, hH1⟩ :=
    ordered_complement_quotients_of_subvarieties markedOccurrenceJacobian (fun s j => N s (e j))
  let Q : (markedFamily).S → Fin r → AbelianQuotient.Variety := fun s j => (q s j).Q
  have _ := markedPrintedGeometricPrymFamily_prop46_of_separated_kernel (r := r) (Q := Q)
  exact ⟨r, e, Q, q, fun _ _ => rfl, hH1⟩

end HodgeLean.Foundations.Program.G34Native
