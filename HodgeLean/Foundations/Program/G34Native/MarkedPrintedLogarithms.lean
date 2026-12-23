module

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedLogarithmsProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistedLimit
public import HodgeLean.Foundations.Program.G34Native.BoundaryMarkedRecordOnPositiveSlit
import HodgeLean.Foundations.Program.G34Native.BoundaryG34RecordFromLimit

/-! Implication from oriented meridian powers and comparison with the actual
coordinate transports on the marked eigensummand to the printed logarithms
and their signed diagonal intertwining and range inclusion. The geometric
transport comparison is an input. The graph comparison and derivative
comparison require separate inputs. -/

@[expose] public section

noncomputable section
open Filter Topology Set
open scoped Matrix UpperHalfPlane TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

/-- Identify the oriented printed increments and compare their sum with the
diagonal logarithm on the marked eigensummand.
Source: G34 v1.5, Lemmas 8.2–8.3 and proof of Proposition 8.5;
`oriented_pow_sub_one_of_sq_zero` and `boundary_diagonal_N`. -/
theorem marked_smoothing_oriented_printed_logarithms
    (V : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ : ℍ)
    (A : Module.End ℂ (V.L.cFiber (boundary_cover 17 (fun _ ↦ z₀))))
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace (2 * hp_embed g34b_ω + 1))
    {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (positive meridian : Fin 17 → G)
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j) (rev : Bool)
    (hpositive : ∀ j, ρ (positive j) = 1 + (g34b_N j).map hp_embed)
    (horiented : ∀ j, meridian j = (if rev then (positive j)⁻¹ else positive j) ^ c j)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap - 1))
    (htransport : ∀ j,
      ((e1_monodromyLog (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ)
        ∘ₗ ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) =
      -(((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) ∘ₗ
        Matrix.toLin' (ρ (meridian j) - 1))) :
    let ε : ℤ := if rev then -1 else 1
    (ε = 1 ∨ ε = -1) ∧ (∀ j, 0 < c j) ∧
      (∀ j, ρ (meridian j) - 1 = g34b_Mlog hp_embed ε c j) ∧
      (LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog hp_embed ε c j))).map
        ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) ≤
        LinearMap.range ((e1_N (boundary_diagonalVHS V hw h0) z₀).baseChange ℂ) ∧
      (∀ x, ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap)
        (Matrix.toLin' (∑ j, g34b_Mlog hp_embed ε c j) x) =
        (-1 : ℂ) • ((e1_N (boundary_diagonalVHS V hw h0) z₀).baseChange ℂ)
          (((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) x)) :=
  marked_smoothing_oriented_printed_logarithms_aux V hw h0 z₀ A i ρ positive meridian c hc rev hpositive horiented hu htransport

section ConsumerChecks

variable
    (V : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ : ℍ)
    (A : Module.End ℂ (V.L.cFiber (boundary_cover 17 (fun _ ↦ z₀))))
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace (2 * hp_embed g34b_ω + 1))
    {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (positive meridian : Fin 17 → G)
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j) (rev : Bool)
    (hpositive : ∀ j, ρ (positive j) = 1 + (g34b_N j).map hp_embed)
    (horiented : ∀ j, meridian j = (if rev then (positive j)⁻¹ else positive j) ^ c j)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap - 1))
    (htransport : ∀ j,
      ((e1_monodromyLog (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).baseChange ℂ)
        ∘ₗ ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) =
      -(((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) ∘ₗ
        Matrix.toLin' (ρ (meridian j) - 1)))

local notation "εmark(" r ")" => (if r then (-1 : ℤ) else 1)

-- Test the supplier's printed increment at multiplicity two in each orientation.
example
    (horientedTwo : ∀ j, meridian j = (if rev then (positive j)⁻¹ else positive j) ^ (2 : ℕ)) :
    (ρ (meridian 5) - 1) (Sum.inl 2) (Sum.inr 2) = if rev then -4 else 4 := by
  have hlogs := marked_smoothing_oriented_printed_logarithms V hw h0 z₀ A i
    ρ positive meridian (fun _ ↦ 2) (fun _ ↦ by norm_num) rev
    hpositive horientedTwo hu htransport
  rw [hlogs.2.2.1 5]
  have h : g34b_N 5 (Sum.inl 2) (Sum.inr 2) = 2 := rfl
  have hmap : (g34b_N 5).map hp_embed (Sum.inl 2) (Sum.inr 2) = (2 : ℂ) := by
    change hp_embed (g34b_N 5 (Sum.inl 2) (Sum.inr 2)) = 2
    rw [h, map_ofNat]
  cases rev <;>
    simp only [g34b_Mlog, Matrix.smul_apply, hmap, smul_eq_mul, Bool.false_eq_true,
      if_false, if_true] <;> norm_num

-- The hodgeTate row consumes the literal diagonal range inclusion.
example
    {Λ : Submodule ℤ ((boundary_diagonalVHS V hw h0).L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T (boundary_diagonalVHS V hw h0) z₀) Λ)
    (a₂ : ℂ) (hne : 2 * hp_embed g34b_ω + 1 ≠ a₂)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → (boundary_diagonalVHS V hw h0).L.cFiber (e1_cover z₀))
    (hσ : ∀ k, ContinuousAt (fun t ↦ d1_coord _ (σ k t)) 0)
    (hli : LinearIndependent ℂ (fun k ↦ σ k 0))
    (hleft : ∀ k, σ (Sum.inl k) 0 =
      (i (chartCoords.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 (Ψ 0)) (Pi.single k 1)))).val)
    (hright : ∀ k, A (σ (Sum.inr k) 0) = a₂ • σ (Sum.inr k) 0)
    (u : ℍ → Fin 17 → ℂ) (htu : Tendsto u UpperHalfPlane.atImInfty (𝓝 0))
    (hdiag : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted (boundary_diagonalVHS V hw h0) z₀ z 1 =
      Submodule.span ℂ (Set.range fun k ↦ σ k (u z))) :
    (e1_limitHodge (boundary_diagonalVHS V hw h0) z₀ 1).comap
      ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) =
      (Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap ∧
    Module.finrank ℂ ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap
      chartCoords.toLinearMap) = 4 ∧
    ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap) ⊓
      LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog hp_embed εmark(rev) c j)) = ⊥ := by
  have hN := (marked_smoothing_oriented_printed_logarithms V hw h0 z₀ A i
    ρ positive meridian c hc rev hpositive horiented hu htransport).2.2.2.1
  exact marked_smoothing_diagonal_limit_plane (boundary_diagonalVHS V hw h0) z₀ hw
    (fun b ↦ h0 (boundary_diagonalDisc 17 b)) hΛ A _ a₂ hne i chartCoords Ψ σ hσ hli hleft hright u htu hp_embed εmark(rev) c hN hdiag

-- The limit row fixes the Prym family and uses the same sign and multiplicity proofs.
set_option maxHeartbeats 400000 in
example
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (han : AnalyticOnNhd ℂ period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))))
    (hdom : MapsTo period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hmarkings : ∀ u (hu : u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))),
      ∃ s, ∃ e : HQ (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X 1 ≃ₗ[ℚ]
          HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X 1,
        (∀ x, e ((weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).W.J x) =
          (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).W.J (e x)) ∧
        (b60c_F (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩)).map
          (e.toLinearMap.baseChange ℂ) = b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s) ∧
        exteriorPower.map 2 e.toLinearMap
          (polarizationVec (torusCohomology_cupProductOf
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X)
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).pol) =
          polarizationVec (torusCohomology_cupProductOf (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).X) (markedPrintedGeometricPrymFamily.toPrymFamily.fiber s).pol)
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ)) (hF₀ : Module.finrank ℂ F₀ = 4)
    (hTate : F₀ ⊓ LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog hp_embed εmark(rev) c j)) = ⊥)
    (chart : (F₀ →ₗ[ℂ] (Fin 4 ⊕ Fin 4 → ℂ) ⧸ F₀) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ) (hψ : AnalyticOnNhd ℂ ψ W)
    (columns : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hA0 : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed εmark(rev) c) F₀
      (Pi.single j 1)))
    (χ θ : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ)
    (hχ : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), DifferentiableAt ℂ (χ u) (period u))
    (hθ : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      DifferentiableAt ℂ (θ u) (χ u (period u)))
    (hleft : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((θ u) ∘ (χ u)) =ᶠ[𝓝 (period u)] id)
    (hright : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)),
      ((χ u) ∘ (θ u)) =ᶠ[𝓝 (χ u (period u))] id)
    (act : (Fin 17 → ℂ) → Fin 17 → ℂ × (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ)
    (hact : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      HasFDerivAt (act u j)
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (4 ^ 2) → ℂ)).smulRight (columns j u) +
          ContinuousLinearMap.snd ℂ ℂ (Fin (4 ^ 2) → ℂ)) (0, ψ u))
    (hid : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      (fun s ↦ χ u (period (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))
        =ᶠ[𝓝 0] (fun s ↦ act u j
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) :
    g34b_BoundaryPeriodMap boundary_g34_universalFamily markedPrintedGeometricPrymFamily.toPrymFamily.fiber := by
  have hlogs := marked_smoothing_oriented_printed_logarithms V hw h0 z₀ A i
    ρ positive meridian c hc rev hpositive horiented hu htransport
  exact boundary_g34_record_on_positive_slit_marked_identity
    markedPrintedGeometricPrymFamily.toPrymFamily.fiber W hW hW0 period han hdom hmarkings
    hp_embed εmark(rev) hlogs.1 c hlogs.2.1 F₀ hF₀ hTate chart ψ hψ columns hcolumns hA0 χ θ hχ hθ hleft hright
    act hact hid

-- The rational-limit record checks the negative sign in the signed projection.
set_option maxHeartbeats 400000 in
example
    {S : Type} (fiber : S → wtr_Variety 4)
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (han : AnalyticOnNhd ℂ period (W ∩ {u | ∀ j, u j ≠ 0}))
    (hdom : MapsTo period (W ∩ {u | ∀ j, u j ≠ 0})
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hmarkings : ∀ u (hu : u ∈ W ∩ {u | ∀ j, u j ≠ 0}),
      ∃ s, ∃ e : HQ (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X 1 ≃ₗ[ℚ]
          HQ (fiber s).X 1,
        (∀ x, e ((weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).W.J x) =
          (fiber s).W.J (e x)) ∧
        (b60c_F (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩)).map
          (e.toLinearMap.baseChange ℂ) = b60c_F (fiber s) ∧
        exteriorPower.map 2 e.toLinearMap
          (polarizationVec (torusCohomology_cupProductOf
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).X)
            (weil_period_fibre 3 1 (by norm_num) ⟨period u, hdom hu⟩).pol) =
          polarizationVec (torusCohomology_cupProductOf (fiber s).X) (fiber s).pol)
    (Λ : Submodule ℤ ((boundary_diagonalVHS V hw h0).L.fiber (e1_cover z₀)))
    (hΛ : e1_IsIntegralLattice (e1_T (boundary_diagonalVHS V hw h0) z₀) Λ)
    (hi : Function.Injective ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap))
    (D : Module.End ℂ ((boundary_diagonalVHS V hw h0).L.cFiber (e1_cover z₀))) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (hrange : LinearMap.range ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) =
      D.eigenspace a₁)
    (σ : Fin 4 ⊕ Fin 4 → (boundary_diagonalVHS V hw h0).L.cFiber (e1_cover z₀))
    (hli : LinearIndependent ℂ σ)
    (hleftEigen : ∀ j, D (σ (Sum.inl j)) = a₁ • σ (Sum.inl j))
    (hrightEigen : ∀ j, D (σ (Sum.inr j)) = a₂ • σ (Sum.inr j))
    (hframe : Submodule.span ℂ (Set.range σ) = e1_limitHodge (boundary_diagonalVHS V hw h0) z₀ 1)
    (chart :
      (((e1_limitHodge (boundary_diagonalVHS V hw h0) z₀ 1).comap
          ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap)) →ₗ[ℂ]
        (Fin 4 ⊕ Fin 4 → ℂ) ⧸ ((e1_limitHodge (boundary_diagonalVHS V hw h0) z₀ 1).comap
          ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap))) ≃ₗ[ℂ]
      (Fin (4 ^ 2) → ℂ))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ) (hψ : AnalyticOnNhd ℂ ψ W)
    (columns : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hcolumns : ∀ j, ContinuousAt (columns j) 0)
    (hA0 : ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed εmark(rev) c)
      ((e1_limitHodge (boundary_diagonalVHS V hw h0) z₀ 1).comap
        ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap)) (Pi.single j 1)))
    (χ θ : (Fin 17 → ℂ) → (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ)
    (hχ : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0}, DifferentiableAt ℂ (χ u) (period u))
    (hθ : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0},
      DifferentiableAt ℂ (θ u) (χ u (period u)))
    (hleft : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0},
      ((θ u) ∘ (χ u)) =ᶠ[𝓝 (period u)] id)
    (hright : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0},
      ((χ u) ∘ (θ u)) =ᶠ[𝓝 (χ u (period u))] id)
    (act : (Fin 17 → ℂ) → Fin 17 → ℂ × (Fin (4 ^ 2) → ℂ) → Fin (4 ^ 2) → ℂ)
    (hact : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0}, ∀ j,
      HasFDerivAt (act u j)
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (4 ^ 2) → ℂ)).smulRight (columns j u) +
          ContinuousLinearMap.snd ℂ ℂ (Fin (4 ^ 2) → ℂ)) (0, ψ u))
    (hid : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0}, ∀ j,
      (fun s ↦ χ u (period (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))
        =ᶠ[𝓝 0] (fun s ↦ act u j
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) :
    g34b_BoundaryPeriodMap boundary_g34_universalFamily fiber := by
  have hlogs := marked_smoothing_oriented_printed_logarithms V hw h0 z₀ A i
    ρ positive meridian c hc rev hpositive horiented hu htransport
  exact boundary_g34_record_from_rational_limit fiber W hW hW0 period han hdom hmarkings
    hp_embed εmark(rev) hlogs.1 c hlogs.2.1 (boundary_diagonalVHS V hw h0) z₀ hw
    (fun b ↦ h0 (boundary_diagonalDisc 17 b)) Λ hΛ
    ((A.eigenspace (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap) hi
    (a := (-1 : ℂ)) (hmark := hlogs.2.2.2.2)
    D a₁ a₂ hne hrange σ hli hleftEigen hrightEigen hframe
    chart ψ hψ columns hcolumns hA0 χ θ hχ hθ hleft hright act hact hid

end ConsumerChecks

end HodgeLean.Foundations.Program.G34Native
