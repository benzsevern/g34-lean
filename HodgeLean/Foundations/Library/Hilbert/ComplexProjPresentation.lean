module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentationProofs

/-! # Complex projective presentation and eventual section rank

Implication from a closed subscheme of complex projective space to a saturated
coordinate ideal and from that chart presentation to eventual agreement of
ranks. Higher Čech comparisons and transfer of generation are separate steps.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A closed subscheme has a saturated homogeneous presentation on the coordinate charts.
Source: Stacks Project, Lemma 27.13.7 and §31.32 (checked against source). -/
theorem complexProj_exists_saturatedIdeal
    {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) :
    ∃ I : SaturatedIdeal n, ComplexProjPresents I J :=
  ComplexProjPresentationProofs.complexProj_exists_saturatedIdeal_aux J

example : ∃ I : SaturatedIdeal 1,
    ComplexProjPresents I (⊥ : (degreeProjectiveSpace 1).left.IdealSheafData) :=
  complexProj_exists_saturatedIdeal ⊥

/-- The section ranks agree eventually with the Hilbert function of the same coordinate ideal.
Source: Stacks Project, Lemma 27.13.7 and §31.32, and Nitsure, §2
(checked against source). -/
theorem complexProj_eventual_sectionRank
    {n : ℕ} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    {I : SaturatedIdeal n} (hIJ : ComplexProjPresents I J) :
    ∃ b : ℕ, ∀ d ≥ b, quotientHilbertFunction n I.ideal d = complexProjQuotientRank J d :=
  ComplexProjPresentationProofs.complexProj_eventual_sectionRank_aux hIJ

-- Unit 4 uses the geometric polynomial law to select the input to native uniform regularity.
example {n : ℕ} (P : Polynomial ℚ) (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (hP : ∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ)) :
    ∃ I : SaturatedIdeal n, ComplexProjPresents I J ∧
      ∃ b : ℕ, ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨I, hIJ⟩ := complexProj_exists_saturatedIdeal J
  obtain ⟨a, ha⟩ := complexProj_eventual_sectionRank hIJ
  obtain ⟨b, hb⟩ := hP
  refine ⟨I, hIJ, max a b, fun d hd => ?_⟩
  rw [ha d ((le_max_left a b).trans hd), hb d ((le_max_right a b).trans hd)]

#print axioms complexProj_exists_saturatedIdeal
#print axioms complexProj_eventual_sectionRank

end HodgeLean.Foundations.Library.Hilbert
