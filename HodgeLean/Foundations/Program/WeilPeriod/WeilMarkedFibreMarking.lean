module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedRationalComparison
public import HodgeLean.Foundations.Program.UniversalFamilyB60cPeriod

@[expose] public section

/-! Rational comparisons between algebraizations of the same integral polarized lattice. -/
noncomputable section
set_option maxRecDepth 8000
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program
variable (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F G : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (hG : b2_IsWeightOne Λ G) (E : LinearMap.BilinForm ℤ Λ)
    (hEF : b2_IsRiemannForm Λ F E) (hEG : b2_IsRiemannForm Λ G E)
    (J : Λ →+ Λ) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x)
    (hJF : F ≤ F.comap (b2_cplxMap J)) (hJG : G ≤ G.comap (b2_cplxMap J))
local notation "P" => weil_marked_torus Λ F hF E hEF J hJ hJF
local notation "Q" => weil_marked_torus Λ G hG E hEG J hJ hJG
local notation "eF" => weil_marked_cohomologyEquiv Λ F hF E hEF J hJ hJF
local notation "eG" => weil_marked_cohomologyEquiv Λ G hG E hEG J hJ hJG

set_option maxHeartbeats 400000 in
/-- The common rational dual lattice compares two marked algebraizations.
Source: Birkenhake–Lange, §§1.2–1.3, 9.4–9.6. -/
def weil_marked_fibreMarking : HQ (P).X 1 ≃ₗ[ℚ] HQ (Q).X 1 := (eF).symm.trans eG

set_option maxHeartbeats 400000 in
/-- The common dual-lattice comparison preserves the quadratic action.
Source: Birkenhake–Lange, §§1.2–1.3, 9.4–9.6. -/
theorem weil_marked_fibreMarking_action (x : HQ (P).X 1) :
    weil_marked_fibreMarking Λ F G hF hG E hEF hEG J hJ hJF hJG ((P).W.J x) =
      (Q).W.J (weil_marked_fibreMarking Λ F G hF hG E hEF hEG J hJ hJF hJG x) := by
  obtain ⟨u, rfl⟩ := (eF).surjective x
  change eG ((eF).symm ((P).W.J (eF u))) = (Q).W.J (eG ((eF).symm (eF u)))
  rw [← weil_marked_cohomologyEquiv_action, (eF).symm_apply_apply,
    (eF).symm_apply_apply, weil_marked_cohomologyEquiv_action]

set_option maxHeartbeats 400000 in
/-- The common dual-lattice comparison preserves the original polarization bivectors.
Source: Birkenhake–Lange, §§2.2, 9.4–9.6. -/
theorem weil_marked_fibreMarking_polarization :
    exteriorPower.map 2
      (weil_marked_fibreMarking Λ F G hF hG E hEF hEG J hJ hJF hJG).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (P).X) (P).pol) =
      polarizationVec (torusCohomology_cupProductOf (Q).X) (Q).pol := by
  letI := (torusCohomology_cupProductOf (P).X).finite
  letI := (torusCohomology_cupProductOf (Q).X).finite
  apply b60c_bivector_map_of_dualForm _
    (weil_marked_torus_nondegenerate Λ F hF E hEF J hJ hJF)
    (weil_marked_torus_nondegenerate Λ G hG E hEG J hJ hJG)
  intro x y
  obtain ⟨u, rfl⟩ := (eF).surjective x
  obtain ⟨v, rfl⟩ := (eF).surjective y
  change polarizationForm _ _ (eG ((eF).symm (eF u))) (eG ((eF).symm (eF v))) = _
  rw [(eF).symm_apply_apply, (eF).symm_apply_apply]
  exact (weil_marked_cohomologyEquiv_form Λ G hG E hEG J hJ hJG u v).trans
    (weil_marked_cohomologyEquiv_form Λ F hF E hEF J hJ hJF u v).symm

#print axioms weil_marked_fibreMarking
#print axioms weil_marked_fibreMarking_action
#print axioms weil_marked_fibreMarking_polarization
end HodgeLean.Foundations.Program
