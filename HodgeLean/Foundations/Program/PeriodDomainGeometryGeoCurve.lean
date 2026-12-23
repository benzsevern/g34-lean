module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoHor

@[expose] public section

/-!
# Admissible curves in the chart at a point

Near a parameter `t`, an admissible curve `γ` stays opposite to `σ γ(t)`, so it is
`s ↦ exp(Y(s)) γ(t)` for its chart coordinates `Y(s)` at `γ(t)`, with `Y(t) = 0`. A function `Θ`
of flags for which `Y ↦ Θ(exp(Y) γ(t))` is differentiable at `0` is then differentiable along `γ`
at `t`, with derivative the differential applied to `Y'(t)`.
-/

noncomputable section

open Module Set Filter Topology
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

/-- Along a curve in the compact dual continuous within `[0, 1]`, being opposite to a fixed flag
holds near any parameter where it holds. -/
theorem PeriodDomainGeometryGeo_eventually_opposite {γ : ℝ → d1b_Flag V}
    (hc : ContinuousOn γ (Icc 0 1)) (hD : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ d1b_CompactDual n Q f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {C : d1b_Flag V} (ho : d1b_IsOpposite n (γ t) C) :
    ∀ᶠ s in 𝓝[Icc 0 1] t, d1b_IsOpposite n (γ s) C := by
  have h₀ := hD t ht
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc'⟩ := h₀.1.separated
  have hO : ∀ p, IsOpen {G : d1b_Flag V | IsCompl (G p) (C (n - p + 1))} := by
    intro p
    have h := (PeriodDomainGeometryGeo_isOpen_isCompl
      ((C (n - p + 1)).map (d1b_euclid V).toLinearMap)).preimage
      (PeriodDomainGeometryGeo_continuous_proj (V := V) p)
    convert h using 1
    ext G
    exact PeriodDomainGeometryGeo_isCompl_iff_proj _ _
  have hin : ∀ p ∈ Finset.Ico a c, ∀ᶠ s in 𝓝[Icc 0 1] t, IsCompl (γ s p) (C (n - p + 1)) :=
    fun p _ ↦ hc t ht ((hO p).mem_nhds (ho p))
  rw [← Filter.eventually_all_finset] at hin
  filter_upwards [hin, self_mem_nhdsWithin] with s hs hsI p
  by_cases hp : p ∈ Finset.Ico a c
  · exact hs p hp
  · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
    rcases hp with hp | hp
    · rw [PeriodDomainGeometryGeo_eq_top_of_le h₀ (hD s hsI) ha hp.le,
        ← PeriodDomainGeometryGeo_eq_top_of_le h₀ h₀ ha hp.le]
      exact ho p
    · rw [PeriodDomainGeometryGeo_eq_bot_of_le h₀ (hD s hsI) hc' hp,
        ← PeriodDomainGeometryGeo_eq_bot_of_le h₀ h₀ hc' hp]
      exact ho p

/-- An admissible curve near `t`, in the chart centred at `γ t`: it is the cell map applied to
its chart coordinates, which vanish at `t`. -/
theorem PeriodDomainGeometryGeo_curve_chart {γ : ℝ → d1b_Flag V}
    (hγ : d1b_IsAdmissible n Q f γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ s in 𝓝[Icc 0 1] t,
      d1b_cell (γ t) (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s) : MatV) = γ s) ∧
      (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ t) : MatV) = 0 := by
  have hDc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ d1b_CompactDual n Q f := fun s hs ↦
    PeriodDomainGeometryGeo_mem_compactDual (hγ.1 s hs)
  set G₀ := γ t
  have h₀ := hDc t ht
  obtain ⟨hC, ho⟩ := PeriodDomainGeometryGeo_conj_mem (hγ.1 t ht)
  set C := d1b_conj G₀
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc'⟩ := h₀.1.separated
  have hcL : G₀ (a + (c - a).toNat) = ⊥ := eq_bot_iff.mpr (hc' ▸ h₀.1.antitone (by omega))
  refine ⟨?_, ?_⟩
  · filter_upwards [PeriodDomainGeometryGeo_eventually_opposite hγ.2.1 hDc ht ho,
      self_mem_nhdsWithin] with s hs hsI
    have hS : γ s ∈ PeriodDomainGeometryGeo_oppSet n Q f C := ⟨hDc s hsI, hs⟩
    have h2 := PeriodDomainGeometryGeo_chartInv_eq hC h₀ ho ha hcL ⟨γ s, hS⟩
    have h3 := PeriodDomainGeometryGeo_cell_chart hC h₀ ho ha hcL ⟨γ s, hS⟩
    show d1b_cell G₀ ((d1b_chartInv Q G₀ C (γ s) : d1b_nilCoord Q C) : MatV) = γ s
    rw [show d1b_chartInv Q G₀ C (γ s) = _ from h2]
    exact h3
  · have h2 := PeriodDomainGeometryGeo_chartInv_eq hC h₀ ho ha hcL ⟨G₀, h₀, ho⟩
    show ((d1b_chartInv Q G₀ C G₀ : d1b_nilCoord Q C) : MatV) = 0
    rw [show d1b_chartInv Q G₀ C G₀ = _ from h2,
      PeriodDomainGeometryGeo_chart_center hC h₀ ho ha hcL]
    rfl

/-- **Chain rule along admissible curves.** If `Y ↦ Θ(exp(Y) γ(t))` has derivative `L` at `0`,
then `s ↦ Θ(γ s)` has derivative `L Y'(t)` within `[0, 1]` at `t`, where `Y` are the chart
coordinates at `γ t`. -/
theorem PeriodDomainGeometryGeo_hasDerivWithinAt_curve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → d1b_Flag V} (hγ : d1b_IsAdmissible n Q f γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (Θ : d1b_Flag V → E) {L : MatV →L[ℝ] E}
    (hΘ : HasFDerivAt (fun Y : MatV ↦ Θ (d1b_cell (γ t) Y)) L 0) :
    HasDerivWithinAt (fun s ↦ Θ (γ s))
      (L (derivWithin (fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s) : MatV))
        (Icc 0 1) t)) (Icc 0 1) t := by
  obtain ⟨hev, h0⟩ := PeriodDomainGeometryGeo_curve_chart hγ ht
  set Y : ℝ → MatV := fun s ↦ (d1b_chartInv Q (γ t) (d1b_conj (γ t)) (γ s) : MatV)
  have hY : HasDerivWithinAt Y (derivWithin Y (Icc 0 1) t) (Icc 0 1) t :=
    ((hγ.2.2 t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hΘ' : HasFDerivAt (fun Y : MatV ↦ Θ (d1b_cell (γ t) Y)) L (Y t) := by
    rw [show Y t = 0 from h0]
    exact hΘ
  have hcomp := hΘ'.comp_hasDerivWithinAt t hY
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with s hs
    simp only [Function.comp_apply, Y, hs]
  · simp only [Function.comp_apply, Y]
    rw [hev.self_of_nhdsWithin ht]

end HodgeLean.Foundations.Program
