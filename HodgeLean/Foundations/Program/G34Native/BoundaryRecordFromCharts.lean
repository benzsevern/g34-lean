module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDerivativeMatrices
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySlitSequence
public import HodgeLean.Papers.G34Boundary

@[expose] public section

/-! # boundary record from local chart normal form

The inputs retain the pointwise chart equation. Neither a limit nor a
rank or dominance assertion is an input. Instantiation for a geometric
family needs its marked bounded-domain chart comparison.
-/
noncomputable section
open Filter Topology Set
open scoped Matrix
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- C6: local holomorphic chart data and the pointwise translated derivative
formula fill the record. The target matrices are constructed from
the chart equivalences; the source matrices are the logarithmic scalings.
The filtration fields are the outputs of B5--B6, and the geometric fields
are retained from the family and its marking.
Source: G34 v1.5, Theorem 6.2, Lemma 2.2 and Proposition 8.5. -/
def boundary_record_of_chart_normal_form
    (F : wtr_UniversalFamily 4 1) {S : Type} (fiber : S → wtr_Variety 4)
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (han : AnalyticOnNhd ℂ period (W ∩ {u | ∀ j, u j ≠ 0}))
    (hdom : MapsTo period (W ∩ {u | ∀ j, u j ≠ 0})
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hisog : ∀ u (hu : u ∈ W ∩ {u | ∀ j, u j ≠ 0}),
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
    (heq : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0}, ∀ j,
      e u (fderiv ℂ period u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1)) =
        A j u + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) :
    g34b_BoundaryPeriodMap F fiber := by
  let hseq := boundary_positive_sequence W (hW.mem_nhds hW0)
  let u := Classical.choose hseq
  have hu := (Classical.choose_spec hseq).1
  have hlim := (Classical.choose_spec hseq).2.1
  have hpos := (Classical.choose_spec hseq).2.2
  have hnz : ∀ k j, u k j ≠ 0 := fun k j ↦
    boundary_positive_coordinate_ne_zero (hpos k j).2
  have hmem : ∀ k, u k ∈ W ∩ {u | ∀ j, u j ≠ 0} := fun k ↦ ⟨hu k, hnz k⟩
  have hopen : IsOpen {u : Fin 17 → ℂ | ∀ j, u j ≠ 0} := by
    convert! (isOpen_iInter_of_finite fun j : Fin 17 ↦
      isOpen_ne_fun (continuous_apply j) (continuous_const (y := (0 : ℂ)))) using 1
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  refine {
    V := W ∩ {u | ∀ j, u j ≠ 0}
    isOpen_V := hW.inter hopen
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

#print axioms boundary_record_of_chart_normal_form
end HodgeLean.Foundations.Program
