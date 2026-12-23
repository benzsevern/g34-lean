module

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodGraphCoordinates

@[expose] public section

noncomputable section
open Filter
open scoped Matrix UpperHalfPlane
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

private theorem periodTailColumn_analyticAt_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {Ψ : E → Fin (n ^ 2) → ℂ} {u : E} (hΨ : AnalyticAt ℂ Ψ u) (j : Fin n) :
    AnalyticAt ℂ (fun x ↦ Matrix.toLin' (wtr_toMat n (Ψ x)) (Pi.single j 1)) u := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  refine analyticAt_pi_iff.mpr ?_
  intro i
  let k := Fin.cast (sq n).symm (finProdFinEquiv (i, j))
  exact (analyticAt_pi_iff.mp hΨ) k

theorem boundary_normalized_period_frame_data_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (W : Set E) (Ψ : E → Fin (n ^ 2) → ℂ)
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))
    (hΨ : AnalyticOnNhd ℂ Ψ W) :
    let t := fun u ↦ e.symm.toContinuousLinearMap.comp
      (boundary_graphInclusion (boundary_periodHomEquiv n (Ψ u)))
    (∀ j : Fin n, AnalyticOnNhd ℂ
      (fun u ↦ ((Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ)).prod
        (Matrix.toLin' (wtr_toMat n (Ψ u)))) (Pi.single j 1)) W) ∧
    ContinuousOn t W ∧
    (∀ u ∈ W, IsUnit (((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp
      e.toContinuousLinearMap).comp (t u))) ∧
    ∀ u ∈ W, LinearMap.range (t u).toLinearMap =
      (Matrix.toLin' (wtr_toMat n (Ψ u))).graph.comap e.toLinearEquiv.toLinearMap := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j u hu
    simp only [Matrix.toLin'_one, LinearMap.prod_apply, LinearMap.id_apply]
    let v : Fin n → ℂ := Pi.single j 1
    have hconstant : AnalyticAt ℂ (fun _ : E ↦ v) u := analyticAt_const
    exact hconstant.prod (periodTailColumn_analyticAt_aux (hΨ u hu) j)
  · intro u hu
    exact (((ContinuousLinearMap.compL ℂ (Fin n → ℂ) ((Fin n → ℂ) × (Fin n → ℂ))
      (Fin n ⊕ Fin n → ℂ) e.symm.toContinuousLinearMap).analyticAt _).comp
        ((boundary_graphInclusion_analytic _).comp
          (((boundary_periodHomEquiv n).toContinuousLinearMap.analyticAt _).comp
            (hΨ u hu)))).continuousAt.continuousWithinAt
  · intro u _
    have h : ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).comp
        e.toContinuousLinearMap).comp
        (e.symm.toContinuousLinearMap.comp
          (boundary_graphInclusion (boundary_periodHomEquiv n (Ψ u)))) = 1 := by
      ext v j
      change (e (e.symm (v, boundary_periodHomEquiv n (Ψ u) v))).1 j = v j
      rw [e.apply_symm_apply]
    rw [h]
    exact isUnit_one
  · intro u _
    change LinearMap.range (e.symm.toLinearEquiv.toLinearMap ∘ₗ
      (LinearMap.id.prod (Matrix.toLin' (wtr_toMat n (Ψ u))))) = _
    rw [Submodule.comap_equiv_eq_map_symm, LinearMap.graph_eq_range_prod, LinearMap.range_comp]
    rfl

theorem marked_slit_inverse_range_of_graph_aux
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (a : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) a))
    (period Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (e : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (hperiod : ∀ t : marked_smoothing_domain W,
      marked_smoothing_plane (s t) a (mark t) =
        (Matrix.toLin' (wtr_toMat 4 (period t))).graph)
    (hgraph : ∀ t : marked_smoothing_domain W,
      (boundary_periodPlane (period t)).map (marked_limit_untwist ι ε c t) =
        (Matrix.toLin' (wtr_toMat 4 (Ψ t))).graph.comap e.toLinearMap) :
    ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) a (mark t)).map
        (e.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range ((Matrix.toLin' (1 : Matrix (Fin 4) (Fin 4) ℂ)).prod
          (Matrix.toLin' (wtr_toMat 4 (Ψ t)))) := by
  intro t
  let split := LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ
  have hsplit : (boundary_periodPlane (period t)).map split.toLinearMap =
      (Matrix.toLin' (wtr_toMat 4 (period t))).graph := by
    rw [← boundary_standardPeriodFrame_range, ← LinearMap.range_comp,
      LinearMap.graph_eq_range_prod]
    exact congrArg (fun f : (Fin 4 → ℂ) →L[ℂ] _ ↦ LinearMap.range f.toLinearMap)
      (boundary_periodSplit_frame 4 (period t))
  rw [hperiod, ← hsplit, Submodule.map_comp, Submodule.map_comp,
    ← Submodule.comap_equiv_eq_map_symm, Submodule.comap_map_eq_of_injective split.injective]
  rw [hgraph, Submodule.map_comap_eq_of_surjective e.surjective,
    Matrix.toLin'_one, LinearMap.graph_eq_range_prod]

theorem marked_diagonal_not_eventually_positive_slit_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    ¬ (∀ᶠ z in UpperHalfPlane.atImInfty,
      marked_diagonal_parameter D z ∈ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))) := by
  intro h
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  let y := max A 1
  have hy : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  let z : ℍ := ⟨⟨1 / 2, y⟩, hy⟩
  have hz := hA z (le_max_left A 1)
  change ∀ j : Fin 17, 0 < (marked_diagonal_parameter D z j).re at hz
  have hc : (z : ℂ) = (1 / 2 : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext
    · change (1 / 2 : ℝ) = ((1 / 2 : ℂ) + (y : ℂ) * Complex.I).re
      norm_num [Complex.div_re, Complex.mul_re]
    · change y = ((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im
      norm_num [Complex.div_im, Complex.mul_im]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / ((1 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) := by
    rw [hc]
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I
  have hneg := hz 0
  change 0 < ((D.radius : ℂ) * Function.Periodic.qParam 1 (z : ℂ)).re at hneg
  rw [Function.Periodic.qParam, harg, Complex.exp_add, Complex.exp_pi_mul_I,
    ← Complex.ofReal_exp, neg_one_mul, mul_neg, ← Complex.ofReal_mul,
    Complex.neg_re, Complex.ofReal_re] at hneg
  exact (not_lt_of_ge (neg_nonpos.mpr (mul_pos D.radius_pos (Real.exp_pos _)).le)) hneg

#print axioms boundary_normalized_period_frame_data_aux
#print axioms marked_slit_inverse_range_of_graph_aux
#print axioms marked_diagonal_not_eventually_positive_slit_aux


end HodgeLean.Foundations.Program.G34Native
