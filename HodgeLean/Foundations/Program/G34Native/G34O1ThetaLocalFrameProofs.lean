module

public import HodgeLean.Foundations.Program.G34Native.G34O1ThetaDefs

import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationProofs
import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
import HodgeLean.Foundations.Program.RelativeTorusTheta
import all HodgeLean.Foundations.Program.RelativeTorusThetaProofs
import HodgeLean.Foundations.Program.RelativeTorusThetaSections
import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodThetaRank

@[expose] public noncomputable section

open HodgeLean.Papers Module
open scoped BigOperators ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs

open BoundaryPeriodTorus
open BoundaryPeriodTorus.BoundaryPeriodPolarizationProofs
open G34PaperModuliA2W (g34_riemannForm_diag)

local notation "PeriodBase" => wtr_Domain 4
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "GraphModel" => (ModelWithCorners.prod 𝓘(ℂ, PeriodModel) 𝓘(ℂ, Cover))
local notation "H" => (Fin 8 → ZMod 3)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)

/-- The residue series form a basis of the normalized section module.
Source: `BoundaryPeriodPolarizationProofs.normalizedThetaBasis`, using
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1. -/
private theorem normalizedThetaBasis {g : ℕ} (d : Fin g → ℕ) (hd : ∀ i, 0 < d i)
    (Ω : Matrix (Fin g) (Fin g) ℂ) (hsymm : ∀ i j, Ω i j = Ω j i)
    (hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (S : Submodule ℂ ((Fin g → ℂ) → ℂ))
    (hS : ∀ f, f ∈ S ↔ IsNormalizedThetaSection d Ω f) :
    ∃ b : Basis (∀ i, Fin (3 * d i)) ℂ S,
      ∀ z a, (b a).val z = b2_levelThreeTheta d Ω z a := by
  let v (a : ∀ i, Fin (3 * d i)) : S := ⟨fun z ↦ b2_levelThreeTheta d Ω z a, by
    apply (hS _).mpr
    refine ⟨fun z ↦ ?_, fun m z ↦ levelThreeTheta_integerPeriod d Ω z a m,
      fun n z ↦ levelThreeTheta_complexPeriod d Ω hsymm z a n⟩
    exact ((RelativeTorusThetaProofs.levelThreeTheta_analyticAt_aux d a Ω z hpos).comp
      ((analyticAt_const (v := fun i j : Fin g ↦ Ω i j)).prod analyticAt_id)).differentiableAt⟩
  have hli : LinearIndependent ℂ v :=
    LinearIndependent.of_comp S.subtype (normalizedThetaIndependent_aux d hd Ω hpos)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro f _
    obtain ⟨c, hc⟩ := RelativeTorusThetaSections.normalized_theta_fourier_span
      d hd Ω hsymm hpos f.val ((hS f.val).mp f.property)
    have heq : f = ∑ a, c a • v a := by
      apply Subtype.ext
      funext z
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, v] using hc z
    rw [heq]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact ⟨Basis.mk hli hspan, fun z a ↦
    congrArg (fun s : S ↦ s.val z) (Basis.mk_apply hli hspan a)⟩

/-- Proofs for the local frame with its normalized theta presentation. -/
theorem graphCubeLocalFrame_theta_exists_aux (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ)
      (values : U × Cover → (Fin (n + 1) → ℂ)),
      ContMDiff (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover))
        𝓘(ℂ, Fin (n + 1) → ℂ) ω values ∧
      ∃ basis : ∀ p : U, Basis (Fin (n + 1)) ℂ
          (b5_sections Λ (filtration p.val) (graphPolarization_weightOne p.val) Q 3),
        (∀ p z i, values (p, z) i =
          graphPolarizationGauge p.val z ^ 3 *
            (basis p i).val (graphThetaCoordinates p.val z)) ∧
        ∃ e : Fin (n + 1) ≃ (Fin 8 → ZMod 3), GraphCubeThetaPresentation values basis e := by
  have hT : b2_IsPolarizedTorusFamily PeriodModel latticeSystem filtration (fun _ ↦ Q) :=
    ⟨holomorphicFiltration, fun _ _ _ _ _ ↦ rfl, graphPolarization_weightOne,
      graphPolarization_riemann⟩
  have hrank (p : PeriodBase) : Module.finrank ℤ (latticeSystem.fiber p) = 2 * 8 := by
    change Module.finrank ℤ Λ = 2 * 8
    simp only [weil_period_lattice_rank, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨U, hτ, P, hU, hflat⟩ :=
    RelativeTorusThetaProofs.local_flat_normalized_periods
      latticeSystem filtration (fun _ ↦ Q) hT 8 hrank τ
  have hmark (p q : U) (v : (Fin 8 → ℤ) × (Fin 8 → ℤ)) :
      P.marking p v = P.marking q v :=
    (b2a_const_transport Λ (b2_LatticeLocalSystem.classIn (U : Set PeriodBase) hU p q)
      (P.marking p v)).symm.trans (hflat p q v)
  obtain ⟨he, hx⟩ := graphNormalizedCoordinates_aux P hmark
  obtain ⟨offset, multiplier, hoffset, hmultiplier, hμ, hfactor⟩ :=
    graphNormalizedCubeFactor_aux P hmark hx
  let coord (p : U × Cover) : Fin 8 → ℂ :=
    P.coord p.1 ((filtration p.1.val).mkQ (graphQuotientLift p.2)) - offset p.1
  have hcoord : ContMDiff GraphModel 𝓘(ℂ, Fin 8 → ℂ) ω coord :=
    hx.sub (hoffset.comp contMDiff_fst)
  have hfibre (p : U) : Differentiable ℂ (fun z : Cover ↦ multiplier (p, z)) := by
    have hi : ContMDiff 𝓘(ℂ, Cover) GraphModel ω (fun z : Cover ↦ (p, z)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (contMDiff_iff_contDiff.mp (hmultiplier.comp hi)).differentiable (by simp)
  choose S transport hS htransport using fun p : U ↦
    graphNormalizedSectionEquiv_aux P p (offset p) (fun z ↦ multiplier (p, z))
      (he p) (hfibre p) (fun z ↦ hμ (p, z)) (hfactor p)
  choose normalizedBasis hnormalized using fun p : U ↦
    normalizedThetaBasis P.degree P.degree_pos (P.omega p) (P.symmetric p) (P.positive p)
      (S p) (hS p)
  have hdegree (j : Fin 8) : P.degree j = 1 := by
    let p₀ : U := ⟨τ, hτ⟩
    have hcard := Module.finrank_eq_card_basis ((normalizedBasis p₀).map (transport p₀))
    have hprod : ∏ i : Fin 4 ⊕ Fin 4, (weil_period_diag 3 1 i).natAbs = 1 := by
      apply Finset.prod_eq_one
      intro i _
      rcases g34_riemannForm_diag i with h | h <;> simp [h]
    have hdim := weil_period_thetaSections_finrank (weil_period_diag 3 1)
      (filtration τ) (graphPolarization_weightOne τ) (graphPolarization_riemann τ) 3 (by decide)
    have hcount : (∏ i, 3 * P.degree i) = 3 ^ 8 := by
      simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_sum, hprod, mul_one]
        using hcard.symm.trans hdim
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcount
    have hone : (∏ i, P.degree i) = 1 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3 ^ 8) (hcount.trans (mul_one _).symm)
    exact (Finset.prod_eq_one_iff_of_one_le
      (fun i _ ↦ Nat.succ_le_of_lt (P.degree_pos i))).mp hone j (Finset.mem_univ j)
  obtain ⟨n, idx, θ, hθ, hhol⟩ := b2_levelThreeTheta_holomorphic P
  let values : U × Cover → (Fin (n + 1) → ℂ) :=
    fun p i ↦ multiplier p * θ (p.1, coord p) i
  let basis (p : U) := ((normalizedBasis p).reindex idx.symm).map (transport p)
  let e : Fin (n + 1) ≃ H := idx.trans (Equiv.piCongrRight fun j ↦
    (finCongr (congrArg (3 * ·) (hdegree j))).trans (ZMod.finEquiv 3).toEquiv)
  have hchange : ContMDiff GraphModel
      (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Fin 8 → ℂ)) ω
      (fun p : U × Cover ↦ (p.1, coord p)) :=
    contMDiff_fst.prodMk hcoord
  have hθcomp := hhol.comp hchange
  refine ⟨U, hτ, n, values, contMDiff_pi_module_iff.mpr ?_, basis, ?_, e, ?_⟩
  · intro i
    exact hmultiplier.mul ((contMDiff_pi_module_iff.mp hθcomp) i)
  · intro p z i
    change multiplier (p, z) * θ (p, coord (p, z)) i =
      graphPolarizationGauge p.val z ^ 3 *
        ((((normalizedBasis p).reindex idx.symm).map (transport p)) i).val
          (graphThetaCoordinates p.val z)
    rw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_symm, htransport, hnormalized, hθ]
  · exact ⟨P, idx, θ, coord, multiplier, offset, S, transport, normalizedBasis, hdegree, hmark,
      fun _ _ ↦ rfl, hθ, fun _ ↦ rfl, hμ, hS, htransport, hnormalized, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs
