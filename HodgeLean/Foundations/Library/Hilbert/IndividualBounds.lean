module

public import HodgeLean.Foundations.Library.Hilbert.EquationGeneration
public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # Individual homogeneous generation bounds

Checked: finite generation supplies a bound for each individual homogeneous ideal.
Open: making the bound uniform on a fixed Hilbert-polynomial stratum.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the zero ideal has no nonzero equations in any degree.
Source: the definition of equationSpace. -/
theorem equationSpace_bot (n d : ℕ) :
    equationSpace n ⊥ d = ⊥ := by
  ext a
  change a.1 = 0 ↔ a = 0
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Checked: the unit ideal contains the whole degree space.
Source: the definition of equationSpace. -/
theorem equationSpace_top (n d : ℕ) :
    equationSpace n ⊤ d = ⊤ := by
  ext a
  exact Iff.rfl

#print axioms equationSpace_bot
#print axioms equationSpace_top



end HodgeLean.Foundations.Library.Hilbert
