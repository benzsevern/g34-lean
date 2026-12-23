module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodPositive
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodNormalization

@[expose] public section

/-! Algebraic marked fibres for every balanced rank and positive rational model coefficient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct Matrix ComplexOrder
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- Every normalized graph over the bounded domain satisfies the Riemann relations.
Source: van Geemen, LNM 1594, §§5.7–5.11; Birkenhake–Lange, §2.1. -/
theorem weil_period_riemann {n : ℕ}
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (τ : wtr_Domain n) :
    b2_IsRiemannForm (weil_period_Lattice (Fin n ⊕ Fin n))
      (weil_period_F r (wtr_toMat n τ)) (weil_period_E d) := by
  let Z := wtr_toMat n τ
  have hA : (1 - Zᴴ * Z).PosDef := by
    have hτ : (τ : Fin (n ^ 2) → ℂ) ∈ interior (wtr_periodSet n) := τ.property
    exact (interior_subset hτ : (τ : Fin (n ^ 2) → ℂ) ∈ wtr_periodSet n)
  have hC : (1 - Z * Zᴴ).PosDef := (b60_posDef_one_sub_swap Z).mp hA
  let G := Matrix.fromBlocks (1 - Zᴴ * Z) 0 0 (1 - Z * Zᴴ)ᵀ
  have hG : G.PosDef := weil_period_positive_blocks _ _ hA hC.transpose
  refine ⟨weil_period_E_alternating d, weil_period_pairing_F d r hnorm Z, ?_⟩
  intro x hx hx0
  apply weil_period_positive_of_gram d (weil_period_frame r Z) G hG
    (2 / Real.sqrt 3) (by positivity) _ x hx hx0
  intro i j
  rw [weil_period_riemann_frame_gram d r hnorm]
  cases i <;> cases j <;> simp only [G, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.transpose_apply, Matrix.zero_apply, mul_zero]
  all_goals simp only [Complex.ofReal_div, Complex.ofReal_ofNat]

/-- The Riemann graph and its conjugate give the weight-one decomposition.
Source: Birkenhake–Lange, §§1.1, 2.1; van Geemen, LNM 1594, §5.10. -/
theorem weil_period_weight_one {n : ℕ}
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ) (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (τ : wtr_Domain n) :
    b2_IsWeightOne (weil_period_Lattice (Fin n ⊕ Fin n))
      (weil_period_F r (wtr_toMat n τ)) := by
  let Λ := weil_period_Lattice (Fin n ⊕ Fin n)
  let F := weil_period_F r (wtr_toMat n τ)
  have hR := weil_period_riemann d r hnorm τ
  have hdis : F ⊓ b2_conjSubmodule Λ F = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    have hc : b2_conj Λ x ∈ F := b2a_conj_mem_of_mem_conjSubmodule hx.2
    have hi := hR.isotropic x hx.1 (b2_conj Λ x) hc
    have hp := hR.positive x hx.1 hx0
    rw [hi] at hp
    norm_num at hp
  refine ⟨disjoint_iff_inf_le.mpr (by rw [hdis]), ?_⟩
  rw [codisjoint_iff]
  apply Submodule.eq_top_of_finrank_eq
  have hF : Module.finrank ℂ F = 2 * n := weil_period_F_rank r hr _
  have hcF : Module.finrank ℂ (b2_conjSubmodule Λ F) = 2 * n := by
    rw [b2a_finrank_conjSubmodule, hF]
  have h := Submodule.finrank_sup_add_finrank_inf_eq F (b2_conjSubmodule Λ F)
  rw [hdis, hF, hcF] at h
  simp only [finrank_bot, add_zero] at h
  rw [h, Module.finrank_eq_card_basis (weil_period_basis (ι := Fin n ⊕ Fin n))]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Algebraize the same integral graph and trace form at each period-domain point.
Source: van Geemen, LNM 1594, §§5.7–5.11; Birkenhake–Lange, Theorem 4.5.1. -/
def weil_period_fibre (m : ℕ) (q : ℚ) (hq : 0 < q) (τ : wtr_Domain (m + 1)) :
    wtr_Variety (m + 1) :=
  weil_marked_torus (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ))
    (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
      (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
    (weil_period_E (weil_period_diag m q))
    (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
      (weil_period_normalization_sign m q hq) τ)
    weil_period_omega.toAddMonoidHom
    (fun x => LinearMap.congr_fun weil_period_omega_square x)
    (fun x hx => weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩)

example (m : ℕ) (q : ℚ) (hq : 0 < q) (τ : wtr_Domain (m + 1)) :
    IsProjective (weil_period_fibre m q hq τ).X.hom := inferInstance

/-- The integral marking fixes the algebraic fibre dimension in every balanced rank.
Source: Birkenhake–Lange, §1.1. -/
theorem weil_period_fibre_dimension (m : ℕ) (q : ℚ) (hq : 0 < q)
    (τ : wtr_Domain (m + 1)) : dim (weil_period_fibre m q hq τ).X.left = 2 * (m + 1) := by
  have h := weil_marked_torus_rank
    (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))
    (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ))
    (weil_period_weight_one (weil_period_diag m q) (weil_period_normalization m q)
      (weil_period_normalization_ne m q hq) (weil_period_normalization_sign m q hq) τ)
    (weil_period_E (weil_period_diag m q))
    (weil_period_riemann (weil_period_diag m q) (weil_period_normalization m q)
      (weil_period_normalization_sign m q hq) τ)
    weil_period_omega.toAddMonoidHom
    (fun x => LinearMap.congr_fun weil_period_omega_square x)
    (fun x hx => weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩)
  change Module.finrank ℤ (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1))) =
    2 * dim (weil_period_fibre m q hq τ).X.left at h
  rw [weil_period_lattice_rank] at h
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

#print axioms weil_period_riemann
#print axioms weil_period_weight_one
#print axioms weil_period_fibre
#print axioms weil_period_fibre_dimension
end HodgeLean.Foundations.Program
