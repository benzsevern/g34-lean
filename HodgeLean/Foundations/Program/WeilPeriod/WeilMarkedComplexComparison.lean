module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedRationalComparison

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
/-- The homology comparison factors through the common rational dual lattice.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_marked_homologyCohomology_fixed (x : ℂ ⊗[ℤ] Λ) :
    h x = (LinearEquiv.baseChange ℚ ℂ _ _ c) (b2bpol_musical Λ E x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z u =>
    change (LinearEquiv.baseChange ℚ ℂ _ _ (b60b_periodLinearEquiv (P).X)).symm
      (b2bpol_musical (b2_abelianLattice (P).X) Q
        ((LinearEquiv.baseChange ℤ ℂ _ _ (e).toIntLinearEquiv) (z ⊗ₜ u))) = _
    rw [LinearEquiv.baseChange_tmul, b2bpol_musical_tmul, b2bpol_musical_tmul,
      LinearEquiv.baseChange_tmul]
    change z ⊗ₜ[ℚ] (b60b_periodLinearEquiv (P).X).symm
      (b2b_flat _ Q ((1 : ℚ) ⊗ₜ e u)) =
      z ⊗ₜ[ℚ] (b60b_periodLinearEquiv (P).X).symm
      (weil_marked_markedDualEquiv Λ F hF E hE J hJ hJF
        (b2b_flat Λ E ((1 : ℚ) ⊗ₜ u)))
    congr 2
    ext l
    simp [weil_marked_markedDualEquiv, b2b_flat, b4b_transportForm]

set_option maxHeartbeats 400000 in
/-- The common homology comparison preserves conjugation.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2. -/
theorem weil_marked_homologyCohomology_conj (x : ℂ ⊗[ℤ] Λ) :
    h (b2_conj Λ x) = HodgeBlocks.sigmaQ _ (h x) := by
  rw [weil_marked_homologyCohomology_fixed, weil_marked_homologyCohomology_fixed]
  change (c).toLinearMap.baseChange ℂ (b2bpol_musical Λ E (b2_conj Λ x)) =
    HodgeBlocks.sigmaQ _ ((c).toLinearMap.baseChange ℂ (b2bpol_musical Λ E x))
  rw [HodgeBlocks.sigmaQ_baseChange, b2bpol_sigma_musical]

#print axioms weil_marked_homologyCohomology_fixed
#print axioms weil_marked_homologyCohomology_conj
end HodgeLean.Foundations.Program
