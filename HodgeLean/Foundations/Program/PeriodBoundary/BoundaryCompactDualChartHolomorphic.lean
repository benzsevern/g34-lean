module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section


/-! # Holomorphic coordinates for compact dual families in a fixed cell -/
noncomputable section
open Module Set Topology
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}
local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

set_option maxHeartbeats 400000 in
/-- Holomorphic frames of a compact-dual family give holomorphic coordinates
in any fixed cell containing its values. Positivity of those values is not
needed for the finite logarithm formula for cell coordinates.
Source: Carlson--Müller-Stach--Peters, Period Mappings and Period Domains,
§4.3; Schmid, Invent. Math. 22 (1973), §8, (8.16). -/
theorem boundary_compactDual_chart_differentiable
    {G₀ C : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (hC : C ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C)
    (Φ : ℂ → d1b_Flag V) {U : Set ℂ} (hU : IsOpen U)
    (hD : ∀ z ∈ U, Φ z ∈ d1b_CompactDual n Q f)
    (hopp : ∀ z ∈ U, d1b_IsOpposite n (Φ z) C)
    (hΦ : ∀ p, d1_IsHolomorphicFamilyOn ℂ (fun z ↦ Φ z p) U) :
    DifferentiableOn ℂ (fun z ↦ (d1b_chartInv Q G₀ C (Φ z)).1) U := by
  intro z₀ hz₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc'⟩ := h₀.1.separated
  set L := (c - a).toNat
  have hcL : G₀ (a + L) = ⊥ := eq_bot_iff.mpr (hc' ▸ h₀.1.antitone (by omega))
  have hE : ∀ k : ℕ, ∃ E : ℂ → (EV →L[ℂ] EV), (∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ E z) ∧
      (∀ᶠ z in 𝓝 z₀,
      ∀ h : IsCompl (Φ z (a + k)) (C (n - (a + k) + 1)),
        PeriodDomainGeometryGeo_theta V ((Φ z (a + k)).projection (C (n - (a + k) + 1)) h) = E z) ∧
      ∀ᶠ z in 𝓝 z₀, E z * E z = E z ∧
        LinearMap.range (E z : EV →ₗ[ℂ] EV) = (Φ z (a + k)).map (d1b_euclid V).toLinearMap :=
    fun k ↦ PeriodDomainGeometryGeo_oblique_frame Φ hz₀ (hΦ (a + k)) (hopp z₀ hz₀ (a + k))
  choose E hEd' hEev _ using hE
  set M : ℂ → MatV := fun z ↦ d1b_endCoord V ((PeriodDomainGeometryGeo_theta V).symm
    (PeriodDomainGeometryGeo_logPoly (∑ k ∈ Finset.range L,
      E k z * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)))))
  have hMd : ∀ z₁, (∀ k ∈ Finset.range L, DifferentiableAt ℂ (E k) z₁) →
      DifferentiableAt ℂ M z₁ := by
    intro z₀ hEd
    have hsum : DifferentiableAt ℂ (fun z ↦ ∑ k ∈ Finset.range L,
        E k z * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k))) z₀ :=
      DifferentiableAt.fun_sum fun k hk ↦ (hEd k hk).mul (differentiableAt_const _)
    have hlog : DifferentiableAt ℂ (fun z ↦ PeriodDomainGeometryGeo_logPoly (∑ k ∈ Finset.range L,
        E k z * PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)))) z₀ := by
      unfold PeriodDomainGeometryGeo_logPoly
      exact DifferentiableAt.fun_sum fun j _ ↦
        DifferentiableAt.const_smul (c := ((-1 : ℂ) ^ j / (j + 1)))
          ((hsum.sub (differentiableAt_const (1 : EV →L[ℂ] EV))).pow (j + 1))
    exact (LinearMap.toContinuousLinearMap ((d1b_endCoord V).toLinearMap ∘ₗ
      (PeriodDomainGeometryGeo_theta V).symm.toLinearMap)).differentiableAt.comp z₀ hlog
  have heq : ∀ᶠ z in 𝓝 z₀, (fun z ↦ (d1b_chartInv Q G₀ C (Φ z)).1) z = M z := by
    filter_upwards [hU.mem_nhds hz₀, (Filter.eventually_all_finset (Finset.range L)).mpr
      fun k _ ↦ hEev k] with z hz hzE
    have hS : Φ z ∈ PeriodDomainGeometryGeo_oppSet n Q f C := ⟨hD z hz, hopp z hz⟩
    have h2 := PeriodDomainGeometryGeo_chartInv_eq hC h₀ ho ha hcL ⟨Φ z, hS⟩
    show ((d1b_chartInv Q G₀ C (Φ z) : d1b_nilCoord Q C) : MatV) = M z
    rw [show d1b_chartInv Q G₀ C (Φ z) = _ from h2]
    show d1b_endCoord V (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho (hopp z hz) a L)) = M z
    apply congrArg (d1b_endCoord V)
    apply (PeriodDomainGeometryGeo_theta V).injective
    rw [AlgEquiv.apply_symm_apply, PeriodDomainGeometryGeo_theta_logUnipotent,
      PeriodDomainGeometryGeo_theta_cellMap]
    have hE' : ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_theta V
        (PeriodDomainGeometryGeo_oppProj (hopp z hz) (a + k)) *
          PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)) =
        ∑ k ∈ Finset.range L, E k z *
          PeriodDomainGeometryGeo_theta V (PeriodDomainGeometryGeo_piece ho (a + k)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [PeriodDomainGeometryGeo_oppProj, hzE k hk]
    rw [hE']
    rfl
  have hev : ∀ᶠ z₁ in 𝓝 z₀, DifferentiableAt ℂ
      (fun z ↦ (d1b_chartInv Q G₀ C (Φ z)).1) z₁ := by
    filter_upwards [heq.eventually_nhds, (Filter.eventually_all_finset (Finset.range L)).mpr
      fun k _ ↦ hEd' k] with z₁ hz₁ hEz₁
    exact (hMd z₁ hEz₁).congr_of_eventuallyEq hz₁
  exact hev.self_of_nhds.differentiableWithinAt

#print axioms boundary_compactDual_chart_differentiable
end HodgeLean.Foundations.Program
