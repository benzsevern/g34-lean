module

public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistedLimitProofs

/-! Implication from a bounded single-valued graph in the marked chart to an analytic extension on
the open smoothing neighbourhood. The diagonal comparison is an implication from an extending split
frame of the full weight-one variation. The same-family frame comparison, the printed logarithm
range comparison and the seventeen derivative columns are not proved in this file. -/

@[expose] public section

noncomputable section
open Filter Topology
open scoped BigOperators Matrix UpperHalfPlane
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Extend the bounded, single-valued untwisted graph in the fixed limit chart.
Source: G34 v1.5, proof of Proposition 8.5; Gunning–Rossi, Chapter I, §C, Theorem 3;
`adim8_hypersurface_extension`. -/
theorem marked_smoothing_extend_untwisted
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hψ : AnalyticOnNhd ℂ ψ (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}))
    (C : ℝ) (hbound : ∀ t ∈ W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}, ‖ψ t‖ ≤ C)
    (hgraph : ∀ t ∈ (marked_smoothing_domain ⟨W, hW⟩ : Set (Fin 17 → ℂ)),
      ((Matrix.toLin' (wtr_toMat 4 (period t))).graph.map
        (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) =
        (Matrix.toLin' (wtr_toMat 4 (ψ t))).graph) :
    ∃ Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
      AnalyticOnNhd ℂ Ψ W ∧
      Set.EqOn Ψ ψ (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}) ∧
      ∀ t ∈ (marked_smoothing_domain ⟨W, hW⟩ : Set (Fin 17 → ℂ)),
        ((Matrix.toLin' (wtr_toMat 4 (period t))).graph.map
          (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
            (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) =
          (Matrix.toLin' (wtr_toMat 4 (Ψ t))).graph :=
  marked_smoothing_extend_untwisted_aux W hW period ι ε c chartCoords ψ hψ C hbound hgraph

example
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hψ : AnalyticOnNhd ℂ ψ (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}))
    (C : ℝ) (hbound : ∀ t ∈ W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}, ‖ψ t‖ ≤ C)
    (hgraph : ∀ t ∈ (marked_smoothing_domain ⟨W, hW⟩ : Set (Fin 17 → ℂ)),
      ((Matrix.toLin' (wtr_toMat 4 (period t))).graph.map
        (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) =
        (Matrix.toLin' (wtr_toMat 4 (ψ t))).graph) :
    ∃ Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
      AnalyticOnNhd ℂ Ψ W ∧
      Set.EqOn Ψ ψ (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}) ∧
      ∀ t ∈ (marked_smoothing_domain ⟨W, hW⟩ : Set (Fin 17 → ℂ)),
        ((Matrix.toLin' (wtr_toMat 4 (period t))).graph.map
          (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
            (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) =
          (Matrix.toLin' (wtr_toMat 4 (Ψ t))).graph :=
  marked_smoothing_extend_untwisted W hW period ι ε c chartCoords ψ hψ C hbound hgraph

/-- Identify the marked graph at zero with the selected eigensummand of the diagonal limit.
Source: G34 v1.5, Lemma 8.3; `boundary_diagonal_limit`,
`boundary_eigenframe_intersection`, and `boundary_diagonal_inf_range`. -/
theorem marked_smoothing_diagonal_limit_plane
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (A : Module.End ℂ (V.L.cFiber (e1_cover z₀))) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace a₁)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → V.L.cFiber (e1_cover z₀))
    (hσ : ∀ k, ContinuousAt (fun t ↦ d1_coord _ (σ k t)) 0)
    (hli : LinearIndependent ℂ (fun k ↦ σ k 0))
    (hleft : ∀ k, σ (Sum.inl k) 0 =
      i (chartCoords.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 (Ψ 0)) (Pi.single k 1))))
    (hright : ∀ k, A (σ (Sum.inr k) 0) = a₂ • σ (Sum.inr k) 0)
    (u : ℍ → Fin 17 → ℂ) (hu : Tendsto u UpperHalfPlane.atImInfty (𝓝 0))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (hN : (LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j))).map
      ((A.eigenspace a₁).subtype ∘ₗ i.toLinearMap) ≤
      LinearMap.range ((e1_N V z₀).baseChange ℂ))
    (hdiag : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V z₀ z 1 =
      Submodule.span ℂ (Set.range fun k ↦ σ k (u z))) :
    (e1_limitHodge V z₀ 1).comap
      ((A.eigenspace a₁).subtype ∘ₗ i.toLinearMap) =
      (Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap ∧
    Module.finrank ℂ ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap
      chartCoords.toLinearMap) = 4 ∧
    ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap) ⊓
      LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j)) = ⊥ :=
  marked_smoothing_diagonal_limit_plane_aux V z₀ hw h0 hΛ A a₁ a₂ hne i chartCoords Ψ σ hσ hli hleft hright u hu ι ε c hN hdiag

example
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (A : Module.End ℂ (V.L.cFiber (e1_cover z₀))) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace a₁)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → V.L.cFiber (e1_cover z₀))
    (hσ : ∀ k, ContinuousAt (fun t ↦ d1_coord _ (σ k t)) 0)
    (hli : LinearIndependent ℂ (fun k ↦ σ k 0))
    (hleft : ∀ k, σ (Sum.inl k) 0 =
      i (chartCoords.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 (Ψ 0)) (Pi.single k 1))))
    (hright : ∀ k, A (σ (Sum.inr k) 0) = a₂ • σ (Sum.inr k) 0)
    (u : ℍ → Fin 17 → ℂ) (hu : Tendsto u UpperHalfPlane.atImInfty (𝓝 0))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (hN : (LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j))).map
      ((A.eigenspace a₁).subtype ∘ₗ i.toLinearMap) ≤
      LinearMap.range ((e1_N V z₀).baseChange ℂ))
    (hdiag : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V z₀ z 1 =
      Submodule.span ℂ (Set.range fun k ↦ σ k (u z))) :
    (e1_limitHodge V z₀ 1).comap
      ((A.eigenspace a₁).subtype ∘ₗ i.toLinearMap) =
      (Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap ∧
    Module.finrank ℂ ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap
      chartCoords.toLinearMap) = 4 ∧
    ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap) ⊓
      LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j)) = ⊥ :=
  marked_smoothing_diagonal_limit_plane V z₀ hw h0 hΛ A a₁ a₂ hne i chartCoords Ψ σ hσ hli hleft hright u hu ι ε c hN hdiag

-- A reciprocal coordinate has no continuous extension even on a ball about zero.
example (r : ℝ) (hr : 0 < r) :
    ¬ ∃ f : (Fin 17 → ℂ) → ℂ,
      ContinuousAt f 0 ∧
      Set.EqOn f (fun t ↦ (t 0)⁻¹)
        (Metric.ball 0 r ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}) := by
  rintro ⟨f, hf, heq⟩
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hf 1 one_pos
  let B : ℝ := |r⁻¹| + |δ⁻¹| + ‖f 0‖ + 2
  have hB : 0 < B := by dsimp [B]; positivity
  have small (a : ℝ) (ha : 0 < a) (h : a⁻¹ < B) : B⁻¹ < a :=
    (inv_lt_comm₀ hB ha).2 h
  have hrB : r⁻¹ < B := by
    dsimp [B]
    linarith [le_abs_self (r⁻¹), abs_nonneg (δ⁻¹), norm_nonneg (f 0)]
  have hδB : δ⁻¹ < B := by
    dsimp [B]
    linarith [le_abs_self (δ⁻¹), abs_nonneg (r⁻¹), norm_nonneg (f 0)]
  let t : Fin 17 → ℂ := fun _ ↦ (B⁻¹ : ℝ)
  have ht : ‖t‖ = B⁻¹ := by
    change ‖fun _ : Fin 17 ↦ ((B⁻¹ : ℝ) : ℂ)‖ = B⁻¹
    rw [pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
  have htnz (j : Fin 17) : t j ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (inv_pos.mpr hB))
  have hball : t ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, ht]
    exact small r hr hrB
  have hd : dist (f t) (f 0) < 1 := hdist (by
    rw [dist_zero_right, ht]
    exact small δ hδ hδB)
  have hft : ‖f t‖ = B := by
    rw [heq ⟨hball, htnz⟩]
    change ‖(((B⁻¹ : ℝ) : ℂ)⁻¹)‖ = B
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB), inv_inv]
  have hle : ‖f t‖ ≤ dist (f t) (f 0) + ‖f 0‖ := by
    calc
      ‖f t‖ = ‖(f t - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ dist (f t) (f 0) + ‖f 0‖ := by rw [dist_eq_norm]; exact norm_add_le _ _
  rw [hft] at hle
  dsimp [B] at hle
  linarith [abs_nonneg (r⁻¹), abs_nonneg (δ⁻¹)]

-- A zero operator retains an independent right column outside the left span.
example (σ : (Fin 4 ⊕ Fin 4) → Fin 8 → ℂ)
    (hli : LinearIndependent ℂ σ) :
    Submodule.span ℂ (Set.range σ) ⊓
        (0 : Module.End ℂ (Fin 8 → ℂ)).eigenspace 0 ≠
      Submodule.span ℂ (Set.range fun k : Fin 4 ↦ σ (Sum.inl k)) := by
  intro heq
  have hEig : σ (Sum.inr 0) ∈ (0 : Module.End ℂ (Fin 8 → ℂ)).eigenspace 0 := by
    rw [Module.End.mem_eigenspace_iff]
    simp
  have hmem : σ (Sum.inr 0) ∈ Submodule.span ℂ (Set.range σ) ⊓
      (0 : Module.End ℂ (Fin 8 → ℂ)).eigenspace 0 :=
    Submodule.mem_inf.mpr ⟨Submodule.subset_span ⟨Sum.inr 0, rfl⟩, hEig⟩
  rw [heq] at hmem
  have hnot : Sum.inr (0 : Fin 4) ∉ Set.range (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 4) := by
    rintro ⟨k, hk⟩
    exact Sum.inl_ne_inr hk
  apply hli.notMem_span_image hnot
  exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, ⟨k, rfl⟩, rfl⟩) hmem

end HodgeLean.Foundations.Program.G34Native
