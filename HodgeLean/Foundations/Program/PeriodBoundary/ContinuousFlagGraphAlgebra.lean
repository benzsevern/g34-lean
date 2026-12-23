module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryChartFrameTransport

@[expose] public section


noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

/-- Reading the lower coordinates of a normalized linear frame recovers its graph. -/
theorem flag_graph_of_normalized_operator
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {r s : ℕ} (e : (Fin r ⊕ Fin s → ℂ) ≃ₗ[ℂ] H)
    (W : Submodule ℂ H) (hW : Module.finrank ℂ W = r)
    (T : Module.End ℂ H)
    (hmem : ∀ x, T x ∈ W)
    (hfirst : ∀ x i, e.symm (T (e x)) (Sum.inl i) = x (Sum.inl i)) :
    (Submodule.span ℂ (Set.range (boundary_graphFrame
      (Matrix.of (fun k i ↦ e.symm (T (e (Pi.single (Sum.inl i) 1))) (Sum.inr k)))))).map
        e.toLinearMap = W := by
  classical
  let f : Matrix (Fin s) (Fin r) ℂ :=
    Matrix.of (fun k i ↦ e.symm (T (e (Pi.single (Sum.inl i) 1))) (Sum.inr k))
  have hv (i : Fin r) : e (boundary_graphFrame f i) = T (e (Pi.single (Sum.inl i) 1)) := by
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j
    rcases j with j | k
    · change (Pi.single i (1 : ℂ) : Fin r → ℂ) j = _
      rw [hfirst]
      simp only [Pi.single_apply, Sum.inl.injEq]
    · rfl
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change e (boundary_graphFrame f i) ∈ W
    rw [hv]
    exact hmem _
  · rw [LinearEquiv.finrank_map_eq, boundary_graphFrame_finrank, hW]

/-- Coordinates adapted to a specified direct sum detect its second summand. -/
theorem flag_graph_adapted_marking
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (W K : Submodule ℂ H) (h : IsCompl W K) (r : ℕ)
    (hr : Module.finrank ℂ W = r) :
    ∃ (s : ℕ) (e : (Fin r ⊕ Fin s → ℂ) ≃ₗ[ℂ] H),
      ∀ x, (∀ i, e.symm x (Sum.inl i) = 0) ↔ x ∈ K := by
  classical
  subst r
  let e := (LinearEquiv.sumArrowLequivProdArrow
    (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ K)) ℂ ℂ).trans
    (((Module.finBasis ℂ W).equivFun.symm.prodCongr
      (Module.finBasis ℂ K).equivFun.symm).trans (W.prodEquivOfIsCompl K h))
  refine ⟨Module.finrank ℂ K, e, fun x ↦ ?_⟩
  have hx : (fun i ↦ e.symm x (Sum.inl i)) =
      (Module.finBasis ℂ W).equivFun ((W.prodEquivOfIsCompl K h).symm x).1 := rfl
  rw [← funext_iff, hx]
  change ((Module.finBasis ℂ W).equivFun _ = 0) ↔ _
  rw [← map_zero (Module.finBasis ℂ W).equivFun,
    (Module.finBasis ℂ W).equivFun.injective.eq_iff]
  exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero W K h

#print axioms flag_graph_of_normalized_operator
end HodgeLean.Foundations.Program
