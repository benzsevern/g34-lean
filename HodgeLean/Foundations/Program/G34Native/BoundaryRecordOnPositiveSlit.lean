module

public import HodgeLean.Foundations.Program.G34Native.BoundaryRecordFromCharts
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySlitSequence
public import HodgeLean.Papers.G34Boundary

@[expose] public section

/-! # boundary record from local chart normal form

The marked period is needed only on a positive slit. The untwisted map
still extends over a full neighbourhood of the origin. The same derivative
calculation supplies the limit field.
-/
noncomputable section
open Filter Topology Set
open scoped Matrix
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- The positive slit for a single-valued period marking near a boundary.
Source: Schmid, Invent. Math. 22 (1973), §4, local logarithmic coordinates;
G34 v1.5, Proposition 8.5. -/
def boundary_positiveSlit (n : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨{u | ∀ j, 0 < (u j).re}, by
    simpa only [Set.ofPred_forall, Function.comp_apply] using
      isOpen_iInter_of_finite (fun j : Fin n ↦
        isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j)))⟩

/-- C6 on a positive slit: local chart data and the translated derivative
formula fill the record. The target matrices are constructed from
the chart equivalences; the source matrices are the logarithmic scalings.
The filtration fields are the outputs of B5--B6, and the geometric fields
are retained from the family and its marking.
Source: G34 v1.5, Theorem 6.2, Lemma 2.2 and Proposition 8.5. -/
def boundary_record_on_positive_slit_normal_form
    (F : wtr_UniversalFamily 4 1) {S : Type} (fiber : S → wtr_Variety 4)
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (han : AnalyticOnNhd ℂ period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))))
    (hdom : MapsTo period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hisog : ∀ u (hu : u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))),
      ∃ s, wtr_KIsog (fiber s) (F.univ ⟨period u, hdom hu⟩))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j)
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ)) (hF₀ : Module.finrank ℂ F₀ = 4)
    (hTate : F₀ ⊓ LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j)) = ⊥)
    (chart : (F₀ →ₗ[ℂ] (Fin 4 ⊕ Fin 4 → ℂ) ⧸ F₀) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ) (hψ : AnalyticAt ℂ ψ 0)
    (A : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hA : ∀ j, ContinuousAt (A j) 0)
    (hA0 : ∀ j, A j 0 = chart (g34b_tangentMap (g34b_Mlog ι ε c) F₀
      (Pi.single j 1)))
    (e : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ))
    (heq : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      e u (fderiv ℂ period u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1)) =
        A j u + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) :
    g34b_BoundaryPeriodMap F fiber := by
  classical
  let v : ℕ → Fin 17 → ℂ := fun k _ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hv : Tendsto v atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have htail : ∃ N : ℕ, ∀ k ≥ N, v k ∈ W :=
    eventually_atTop.mp (hv.eventually (hW.mem_nhds hW0))
  let N := Nat.find htail
  let u : ℕ → Fin 17 → ℂ := fun k ↦ v (k + N)
  have hu (k : ℕ) : u k ∈ W := Nat.find_spec htail _ (Nat.le_add_left N k)
  have hlim : Tendsto u atTop (𝓝 0) := hv.comp (tendsto_add_atTop_nat N)
  have hpos (k : ℕ) (j : Fin 17) : 0 < (u k j).re := by
    change 0 < 1 / (((k + N : ℕ) : ℝ) + 1)
    positivity
  have hnz : ∀ k j, u k j ≠ 0 := fun k j ↦
    boundary_positive_coordinate_ne_zero (hpos k j)
  have hmem : ∀ k, u k ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)) :=
    fun k ↦ ⟨hu k, fun j ↦ hpos k j⟩
  refine {
    V := W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))
    isOpen_V := hW.inter (boundary_positiveSlit 17).isOpen
    period := period
    analytic := han
    mapsTo := hdom
    isog := hisog
    ι := ι
    ε := ε
    ε_sign := hε
    c := c
    c_pos := hc
    F₀ := F₀
    F₀_finrank := hF₀
    hodgeTate := hTate
    pt := u
    pt_mem := hmem
    chart := chart
    L := fun k ↦ LinearMap.toMatrix' (e (u k)).toLinearMap
    R := fun k ↦ Matrix.diagonal (fun j ↦ 2 * Real.pi * Complex.I * u k j)
    L_unit := fun k ↦ boundary_target_chart_unit (e (u k))
    R_unit := fun k ↦ boundary_source_scaling_unit (u k) (hnz k)
    limit := ?_ }
  have ht := boundary_scaled_matrix_tendsto ψ hψ A hA period
    (fun v ↦ LinearMap.toMatrix' (e v).toLinearMap) hlim
    (fun k j ↦ by simpa only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, u] using heq (u k) (hmem k) j)
  have he : (fun i j ↦ A j 0 i) = LinearMap.toMatrix'
      (chart.toLinearMap ∘ₗ g34b_tangentMap (g34b_Mlog ι ε c) F₀) := by
    ext i j
    exact congrFun (hA0 j) i
  rw [he] at ht
  exact ht

#print axioms boundary_positiveSlit
#print axioms boundary_record_on_positive_slit_normal_form
end HodgeLean.Foundations.Program
