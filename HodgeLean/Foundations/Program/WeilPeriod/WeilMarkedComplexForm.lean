module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedComplexComparison

@[expose] public section

noncomputable section
set_option maxRecDepth 8000
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program
variable (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (E : LinearMap.BilinForm ℤ Λ) (hE : b2_IsRiemannForm Λ F E)
    (J : Λ →+ Λ) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x)
    (hJF : F ≤ F.comap (b2_cplxMap J))
local notation "P" => weil_marked_torus Λ F hF E hE J hJ hJF
local notation "e" => weil_marked_integralMarking Λ F hF E hE J hJ hJF
local notation "Q" => b4b_transportForm Λ (g32t_Sixfold.X (weil_marked_torus Λ F hF E hE J hJ hJF)) (weil_marked_integralMarking Λ F hF E hE J hJ hJF) E
local notation "c" => weil_marked_cohomologyEquiv Λ F hF E hE J hJ hJF
local notation "h" => weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF

set_option maxHeartbeats 400000 in
/-- Scalar extension preserves the rational dual marking's polarization pairing.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_marked_cohomologyEquiv_form_complex
    (x y : ℂ ⊗[ℚ] b2b_dual Λ) :
    (polarizationForm (torusCohomology_cupProductOf (P).X)
      (weil_marked_torus_nondegenerate Λ F hF E hE J hJ hJF)).baseChange ℂ
      ((LinearEquiv.baseChange ℚ ℂ _ _ c) x)
      ((LinearEquiv.baseChange ℚ ℂ _ _ c) y) =
      (b2b_dualForm Λ E).baseChange ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b y =>
      simp only [LinearEquiv.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        weil_marked_cohomologyEquiv_form]
      exact congrArg (fun z : ℚ => z • (a*b))
        (weil_marked_cohomologyEquiv_form Λ F hF E hE J hJ hJF x y)

set_option maxHeartbeats 400000 in
/-- The original integral Riemann form equals the geometric cohomological form.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_marked_homologyCohomology_form (x y : ℂ ⊗[ℤ] Λ) :
    (polarizationForm (torusCohomology_cupProductOf (P).X)
      (weil_marked_torus_nondegenerate Λ F hF E hE J hJ hJF)).baseChange ℂ
      (h x) (h y) = E.baseChange ℂ x y := by
  rw [weil_marked_homologyCohomology_fixed, weil_marked_homologyCohomology_fixed,
    weil_marked_cohomologyEquiv_form_complex]
  exact b2bpol_dualForm_musical Λ E
    (b2bpol_flat_bijective Λ E (fun u hu => b2_riemannForm_nondegenerate F E hF hE u hu)) x y

#print axioms weil_marked_cohomologyEquiv_form_complex
#print axioms weil_marked_homologyCohomology_form
end HodgeLean.Foundations.Program
