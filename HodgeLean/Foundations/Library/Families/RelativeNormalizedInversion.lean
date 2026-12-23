module

public import HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionProofs

/-! # Relative line factors and fixed-locus inversion

From total-space symmetry, relative ampleness on the chosen fibres, and a
product marking, respectively, obtain the normalized fixed-locus action, actual
fibre factors, and marked lifts.
-/

public section

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- The symmetric line has a zero-normalized inversion and an involutory scalar
on the finite étale inversion fixed scheme.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.5
and Lemma 4.6.3 (checked against source). -/
theorem relativeSymmetricLine_inversionFixedAction :
    relativeSymmetricLine_inversionFixedAction_target :=
  relativeSymmetricLine_inversionFixedAction_aux

/-- Each actual ample fibre line has unitary character factors in its given
marked uniformization, with a positive Riemann form.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3
and §2.3 (checked against source). -/
theorem relativeAmpleLine_fibreAppellHumbert :
    relativeAmpleLine_fibreAppellHumbert_target :=
  relativeAmpleLine_fibreAppellHumbert_aux

/-- The product marking gives continuous lifts of half-period points into the
inversion fixed scheme.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
and Prop. 1.2.5 (checked against source). -/
theorem relativeMarkedHalfPeriod_lifts :
    relativeMarkedHalfPeriod_lifts_target :=
  relativeMarkedHalfPeriod_lifts_aux

#print axioms relativeSymmetricLine_inversionFixedAction
#print axioms relativeAmpleLine_fibreAppellHumbert
#print axioms relativeMarkedHalfPeriod_lifts

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
