module

public import HodgeLean.Foundations.Program.G34Native.Assembly.SameFamilySpreadContractsProofs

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

local notation "F" => boundary_g34_universalFamily

set_option maxHeartbeats 400000 in
/-- Supplier obligation: forward incidence at the canonical marked Hilbert realization that
the Top application consumes, with the type of `hRelative` at that instance.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source). -/
theorem g34_same_family_incidence_target (A : Spread.ActualIncidenceData) (hA : A.Canonical) :
    ∀ m v, v ∈ f1_fibreClasses (F).univ A.frame m →
      ∃ i, ∃ p : A.resolution i, A.projection i p = m ∧ A.label i p = v :=
  g34_same_family_incidence_target_aux A hA

#print axioms g34_same_family_incidence_target

end HodgeLean.Foundations.Program.G34Native
