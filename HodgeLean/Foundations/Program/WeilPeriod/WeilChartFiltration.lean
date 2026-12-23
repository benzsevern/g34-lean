module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartProjection
public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartIsotropic
public import HodgeLean.Papers.WeilTransfer

@[expose] public section

noncomputable section
open scoped TensorProduct Matrix ComplexOrder
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Balanced Riemann planes are precisely the retained bounded graph filtrations.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_filtration {n : ℕ} [NeZero n]
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ) (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ)^2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)))
    (hdim : Module.finrank ℂ F = 2*n)
    (hneg : Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (-Complex.I * (Real.sqrt 3 : ℂ))) = n)
    (hpos : Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC
      (Complex.I * (Real.sqrt 3 : ℂ))) = n)
    (hR : b2_IsRiemannForm (weil_period_Lattice (Fin n ⊕ Fin n)) F (weil_period_E d)) :
    ∃ τ : wtr_Domain n, F = weil_period_F r (wtr_toMat n τ) := by
  classical
  let N := F ⊓ Module.End.eigenspace weil_period_omegaC (-Complex.I * (Real.sqrt 3 : ℂ))
  let P := F ⊓ Module.End.eigenspace weil_period_omegaC (Complex.I * (Real.sqrt 3 : ℂ))
  obtain ⟨A, hA, hN⟩ := weil_chart_negative_plane_graph d r hr hnorm N hneg inf_le_right
    (fun x hx hne => hR.positive x hx.1 hne)
  let z : Fin (n^2) → ℂ := fun k => A
    (finProdFinEquiv.symm (Fin.cast (sq n) k)).1
    (finProdFinEquiv.symm (Fin.cast (sq n) k)).2
  have hz : wtr_toMat n z = A := by
    ext i j
    simp only [wtr_toMat, Matrix.of_apply, z, Fin.cast_cast, Fin.cast_refl,
      id_eq, Equiv.symm_apply_apply]
  have hzmem : z ∈ wtr_Domain n := by
    change z ∈ (wtr_Domain n : Set (Fin (n^2) → ℂ))
    rw [wtr_domain_coe]
    change (1 - (wtr_toMat n z)ᴴ * wtr_toMat n z).PosDef
    rwa [hz]
  let τ : wtr_Domain n := ⟨z, hzmem⟩
  let G := Submodule.span ℂ (Set.range fun i : Fin n => weil_period_frame r A (Sum.inr i))
  have hnframe (i : Fin n) : weil_period_frame r A (Sum.inl i) ∈ N := by
    rw [hN]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hple : P ≤ G := by
    intro x hx
    have hxe := Module.End.mem_eigenspace_iff.mp hx.2
    have hiso (i : Fin n) : (weil_period_E d).baseChange ℂ
        (weil_period_eigen r (-1) (Sum.inl i) +
          ∑ j : Fin n, A j i • weil_period_eigen r (-1) (Sum.inr j)) x = 0 :=
      hR.isotropic _ (hnframe i).1 x hx.1
    have heq := weil_chart_opposite_graph_equations d r hr hnorm A x hxe hiso
    rw [weil_chart_positive_graph_reconstruction r hr A x hxe heq]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hgdim : Module.finrank ℂ G = n := by
    have hli := (weil_period_frame_independent r hr A).comp Sum.inr Sum.inr_injective
    simpa only [G, Function.comp_def, Fintype.card_fin] using finrank_span_eq_card hli
  have hpEq : P = G := Submodule.eq_of_le_of_finrank_eq hple (hpos.trans hgdim.symm)
  have hle : weil_period_F r A ≤ F := by
    rw [weil_period_F, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    cases a with
    | inl i => exact (hnframe i).1
    | inr i =>
      have hg : weil_period_frame r A (Sum.inr i) ∈ G := Submodule.subset_span ⟨i, rfl⟩
      rw [← hpEq] at hg
      exact hg.1
  refine ⟨τ, ?_⟩
  change F = weil_period_F r (wtr_toMat n z)
  rw [hz]
  exact (Submodule.eq_of_le_of_finrank_eq hle ((weil_period_F_rank r hr A).trans hdim.symm)).symm

#print axioms weil_chart_filtration
end HodgeLean.Foundations.Program
