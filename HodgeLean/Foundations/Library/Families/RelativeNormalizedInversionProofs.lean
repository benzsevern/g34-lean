module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationFixedTorsionDefs
public import HodgeLean.Foundations.Library.Families.RelativePolarizationFibreFactorsDefs
import HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR1
import HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR2
import HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR3

public section

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- Normalize the symmetric line along zero and extract the involution scalar.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.5
and Lemma 4.6.3 (checked against source). -/
theorem relativeSymmetricLine_inversionFixedAction_aux :
    relativeSymmetricLine_inversionFixedAction_target := by
  exact RelativeNormalizedInversionR1.inversionFixedAction

/-- Extract degree-one factors of the actual ample line on each chosen fibre.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3
and §2.3 (checked against source). -/
theorem relativeAmpleLine_fibreAppellHumbert_aux :
    relativeAmpleLine_fibreAppellHumbert_target := by
  exact RelativeNormalizedInversionR2.fibreAppellHumbert

/-- Lift the marked half-period paths to the inversion equalizer.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
and Prop. 1.2.5 (checked against source). -/
theorem relativeMarkedHalfPeriod_lifts_aux :
    relativeMarkedHalfPeriod_lifts_target := by
  exact RelativeNormalizedInversionR3.markedHalfPeriod_lifts

#print axioms relativeSymmetricLine_inversionFixedAction_aux
#print axioms relativeAmpleLine_fibreAppellHumbert_aux
#print axioms relativeMarkedHalfPeriod_lifts_aux

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
