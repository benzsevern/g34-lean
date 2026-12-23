module

public import HodgeLean.Foundations.Library.Hilbert.QuotientHilbertCechProofs
import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentation

/-! # Eventual Hilbert function and Čech H⁰ comparison

Implication from a saturated chart presentation to eventual equality with
degree-zero cohomology of the shifted quotient. The bound is allowed to
depend on the closed subscheme.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry MvPolynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (Dι)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "chartKernel" =>
  AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.J

/-- A saturated presentation identifies the degree equations with the kernel
of restriction to the closed subscheme on the coordinate charts.
Source: Stacks Project, Lemma 27.13.7 (03GL), checked against source. -/
theorem equationSpace_eq_closedImmersionKernel
    {n : ℕ} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    {I : SaturatedIdeal n} (hIJ : ComplexProjPresents I J) (d : ℕ) :
    equationSpace n I.ideal d =
      (chartKernel J.subschemeι).comap (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype :=
  QuotientHilbertCechProofs.equationSpace_eq_closedImmersionKernel_aux hIJ d

example {n : ℕ} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    {I : SaturatedIdeal n} (hIJ : ComplexProjPresents I J) (d : ℕ)
    (a : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    a ∈ equationSpace n I.ideal d ↔ a.val ∈ chartKernel J.subschemeι := by
  rw [equationSpace_eq_closedImmersionKernel hIJ d]
  rfl

/-- In sufficiently large degrees the graded quotient and its shifted Čech
H⁰ have the same dimension.
Source: Stacks Project, Lemma 30.14.3 (0AG7) and Section 30.2 (01X8),
checked against source. -/
theorem closedImmersionGrade_eventually_eq_cechH0_finrank
    {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) :
    ∃ b : ℕ, ∀ d ≥ b,
      Module.finrank ℂ ↥((Dι J.subschemeι).grade (d : ℤ)) =
        Module.finrank ℂ (ProjSpaceCech.GradedModule.H
          ((Dι J.subschemeι).shift (d : ℤ)) 0) :=
  QuotientHilbertCechProofs.closedImmersionGrade_eventually_eq_cechH0_finrank_aux J

example (J : (degreeProjectiveSpace 1).left.IdealSheafData) :
    ∃ b : ℕ, ∀ d ≥ b,
      Module.finrank ℂ ↥((Dι J.subschemeι).grade (d : ℤ)) =
        Module.finrank ℂ (ProjSpaceCech.GradedModule.H
          ((Dι J.subschemeι).shift (d : ℤ)) 0) :=
  closedImmersionGrade_eventually_eq_cechH0_finrank J

/-- The Hilbert function of the prescribed saturated ideal eventually agrees
with the dimension of the shifted quotient's Čech H⁰.
Source: Stacks Project, Lemmas 27.13.7 (03GL) and 30.14.3 (0AG7),
checked against source. -/
theorem quotientHilbertFunction_eventually_eq_cechH0_finrank
    {n : ℕ} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    {I : SaturatedIdeal n} (hIJ : ComplexProjPresents I J) :
    ∃ b : ℕ, ∀ d ≥ b,
      quotientHilbertFunction n I.ideal d =
        Module.finrank ℂ (ProjSpaceCech.GradedModule.H
          ((Dι J.subschemeι).shift (d : ℤ)) 0) :=
  QuotientHilbertCechProofs.quotientHilbertFunction_eventually_eq_cechH0_finrank_aux hIJ

example : ∃ I : SaturatedIdeal 1, ∃ b : ℕ, ∀ d ≥ b,
    quotientHilbertFunction 1 I.ideal d =
      Module.finrank ℂ (ProjSpaceCech.GradedModule.H
        ((Dι (⊥ : (degreeProjectiveSpace 1).left.IdealSheafData).subschemeι).shift (d : ℤ)) 0) := by
  obtain ⟨I, hIJ⟩ := complexProj_exists_saturatedIdeal ⊥
  exact ⟨I, quotientHilbertFunction_eventually_eq_cechH0_finrank hIJ⟩

#print axioms equationSpace_eq_closedImmersionKernel
#print axioms closedImmersionGrade_eventually_eq_cechH0_finrank
#print axioms quotientHilbertFunction_eventually_eq_cechH0_finrank

end HodgeLean.Foundations.Library.Hilbert
