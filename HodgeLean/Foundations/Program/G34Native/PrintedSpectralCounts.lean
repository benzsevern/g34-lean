module

public import HodgeLean.Foundations.Program.G34Native.PrintedFactorRank
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticScalars
public import HodgeLean.Foundations.Program.G34Native.IsotypicEigenspace
public import HodgeLean.Foundations.Program.G34Native.SaturatedSpectralImage

@[expose] public section

/-! # The two geometric filtration counts on the saturated printed primitive factor -/
set_option maxHeartbeats 400000
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- The quadratic eigenspaces are stable under the original target group action.
Source: G34 Lemma 3.3; Serre, §6, central group-ring elements. -/
theorem printedQuadratic_eigenspace_stable {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ PrintedReflectionGroup V) (μ : ℂ) (g : PrintedReflectionGroup) :
    Module.End.eigenspace (∑ k, (printedQuadraticCoefficient k : ℂ) • σ k) μ ≤
      (Module.End.eigenspace (∑ k, (printedQuadraticCoefficient k : ℂ) • σ k) μ).comap (σ g) := by
  intro v hv
  apply Module.End.mem_eigenspace_iff.mpr
  have he := congrArg (fun A : Module.End ℂ V ↦ A v)
    (printedQuadratic_commutes_representation σ g)
  change (∑ k, (printedQuadraticCoefficient k : ℂ) • σ k) (σ g v) =
    σ g ((∑ k, (printedQuadraticCoefficient k : ℂ) • σ k) v) at he
  rw [Module.End.mem_eigenspace_iff.mp hv, map_smul] at he
  exact he

variable (D : GaloisCurveCover PrintedReflectionGroup 20)
  (hD : HodgeLean.Papers.g34h_Nielsen (fun i ↦ printedMatrix (D.root i)))
local instance spectralPeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) :=
  b3_periodLattice_finite (by simp)
local instance spectralPeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
include hD

/-- Each quadratic eigenspace of the actual primitive filtration image has dimension four.
Source: Chevalley–Weil; Serre, §6; G34 Lemma 3.3. -/
theorem printedCover_spectral_sum_rank (μ : ℂ)
    (hμ : μ = HodgeBlocks.WeilAction.omegaC 3 ∨ μ = -HodgeBlocks.WeilAction.omegaC 3) :
    Module.finrank ℂ (((b3_periodF ℂ D.C) ⊓ Module.End.eigenspace
      (∑ k, (printedQuadraticCoefficient k : ℂ) • curveComplexPeriodAction D k) μ).map
      (∑ k, (printedPrimitiveCoefficient k : ℂ) • curveComplexPeriodAction D k)) = 4 := by
  let σ := curveComplexPeriodAction D
  let F := b3_periodF ℂ D.C
  let q := fun k ↦ (printedQuadraticCoefficient k : ℂ)
  have hW : ∀ g, (F ⊓ Module.End.eigenspace (∑ k, q k • σ k) μ) ≤
      (F ⊓ Module.End.eigenspace (∑ k, q k • σ k) μ).comap (σ g) := by
    intro g v hv
    exact ⟨b4_cplxAct_periodF D.holomorphic_action g hv.1,
      printedQuadratic_eigenspace_stable σ μ g hv.2⟩
  have hr := printedPrimitive_image_rank σ
    (F ⊓ Module.End.eigenspace (∑ k, q k • σ k) μ) hW
  have hm := printedCover_period_multiplicities D hD
  rcases hμ with rfl | rfl
  · have h₁ := homG_inf_matching_eigenspace printedRepresentation σ F q _ printedQuadratic_scalar
    have h₂ := homG_inf_other_eigenspace (HurwitzPrymRex_barRep printedRepresentation)
      σ F q _ _ printedQuadratic_bar_scalar printedQuadratic_scalars_distinct.symm
    have hn₁ := (congrArg (fun W : Submodule ℂ ((Fin 6 → ℂ) →ₗ[ℂ]
      (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C)) ↦ Module.finrank ℂ W) h₁).trans hm.1
    have hn₂ : Module.finrank ℂ (b4_HomG (HurwitzPrymRex_barRep printedRepresentation)
        (fun g ↦ σ g) (F ⊓ Module.End.eigenspace (∑ k, q k • σ k)
          (HodgeBlocks.WeilAction.omegaC 3))) = 0 := by
      simpa only [finrank_bot] using congrArg (fun W : Submodule ℂ
        (HurwitzPrymRex_Bar (Fin 6 → ℂ) →ₗ[ℂ] (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C)) ↦
          Module.finrank ℂ W) h₂
    exact hr.trans ((congrArg₂ (fun x y : ℕ ↦ x + y) hn₁ hn₂).trans (by decide))
  · have h₁ := homG_inf_other_eigenspace printedRepresentation σ F q _ _
      printedQuadratic_scalar printedQuadratic_scalars_distinct
    have h₂ := homG_inf_matching_eigenspace (HurwitzPrymRex_barRep printedRepresentation)
      σ F q _ printedQuadratic_bar_scalar
    have hn₁ : Module.finrank ℂ (b4_HomG printedRepresentation (fun g ↦ σ g)
        (F ⊓ Module.End.eigenspace (∑ k, q k • σ k) (-HodgeBlocks.WeilAction.omegaC 3))) = 0 := by
      simpa only [finrank_bot] using congrArg (fun W : Submodule ℂ
        ((Fin 6 → ℂ) →ₗ[ℂ] (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C)) ↦ Module.finrank ℂ W) h₁
    have hn₂ := (congrArg (fun W : Submodule ℂ (HurwitzPrymRex_Bar (Fin 6 → ℂ) →ₗ[ℂ]
      (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C)) ↦ Module.finrank ℂ W) h₂).trans hm.2
    exact hr.trans ((congrArg₂ (fun x y : ℕ ↦ x + y) hn₁ hn₂).trans (by decide))

/-- The operator-sum calculation uses precisely the integral operators on the retained periods.
Source: Birkenhake–Lange, §11.4; G34 Lemma 3.3. -/
theorem printedCover_spectral_image_rank (μ : ℂ)
    (hμ : μ = HodgeBlocks.WeilAction.omegaC 3 ∨ μ = -HodgeBlocks.WeilAction.omegaC 3) :
    Module.finrank ℂ (((b3_periodF ℂ D.C) ⊓ Module.End.eigenspace
      (b2_cplxMap (b4_groupEnd ℂ (C := D.C) printedQuadraticCoefficient)) μ).map
      (b2_cplxMap (b4_groupEnd ℂ (C := D.C) printedPrimitiveCoefficient))) = 4 := by
  have he := congrArg₂ (fun A J : Module.End ℂ (ℂ ⊗[ℤ] b3_periodLattice ℂ D.C) ↦
    Module.finrank ℂ (((b3_periodF ℂ D.C) ⊓ Module.End.eigenspace J μ).map A))
    (b4_cplxMap_groupEnd (E := ℂ) (C := D.C) printedPrimitiveCoefficient)
    (b4_cplxMap_groupEnd (E := ℂ) (C := D.C) printedQuadraticCoefficient)
  exact he.trans (printedCover_spectral_sum_rank D hD μ hμ)

/-- Each matching filtration eigenspace on the saturated primitive lattice has dimension four.
Source: Birkenhake–Lange, §§5.3, 12.1; G34 Lemma 3.3 and Chevalley–Weil. -/
theorem printedCurveFactor_spectral_count (μ : ℂ)
    (hμ : μ = HodgeBlocks.WeilAction.omegaC 3 ∨ μ = -HodgeBlocks.WeilAction.omegaC 3) :
    Module.finrank ℂ ↥((printedCurveFactor D).filtration D ⊓
      Module.End.eigenspace (b2_cplxMap ((printedCurveFactor D).operator D)) μ) = 4 := by
  exact (saturatedSpectral_finrank
    (b4_groupEnd ℂ (C := D.C) printedPrimitiveCoefficient)
    (b4_groupEnd ℂ (C := D.C) printedQuadraticCoefficient)
    printedPrimitiveDenominator (printedPrimitiveCoefficient_period_square D)
    printedPrimitiveDenominator_ne_zero
    (printedQuadraticCoefficient_commutes D printedPrimitiveCoefficient)
    (b3_periodF ℂ D.C) (b4_groupEnd_periodF D.holomorphic_action printedPrimitiveCoefficient) μ).trans
      (printedCover_spectral_image_rank D hD μ hμ)

#print axioms printedQuadratic_eigenspace_stable
#print axioms printedCover_spectral_sum_rank
#print axioms printedCover_spectral_image_rank
#print axioms printedCurveFactor_spectral_count
end HodgeLean.Foundations.Program.G34Native
