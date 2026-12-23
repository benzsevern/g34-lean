module

public import HodgeLean.Foundations.Program.G34Native.BoundaryG34MarkedRecord
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySelectedLimit

@[expose] public section

/-! # The retained O1 record with its limit fields from the full rational VHS

This adapter retains the whole rational variation before selecting a complex
embedding summand. It does not construct the printed degeneration or its
marking comparisons.
-/
noncomputable section
set_option maxRecDepth 4000
open Filter Topology Set
open scoped Matrix UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- B5--B6 and the marked unit C constructor supply the record over
O1's retained family. The rank and range-intersection fields are derived
from the full rational diagonal variation and the retained embedding
marking, rather than supplied as boundary-record fields.
Source: G34 v1.5, Lemmas 8.1--8.4, Theorem 6.2 and Proposition 8.5;
Schmid, Invent. Math. 22 (1973), Theorem 6.16. -/
def boundary_g34_record_from_rational_limit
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
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (c : Fin 17 → ℕ) (hc : ∀ j, 0 < c j)
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (Λ : Submodule ℤ (V.L.fiber (e1_cover z₀)))
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] V.L.cFiber (e1_cover z₀))
    (hi : Function.Injective i) (a : ℂ)
    (hmark : ∀ x, i (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j) x) =
      a • ((e1_N V z₀).baseChange ℂ) (i x))
    (D : Module.End ℂ (V.L.cFiber (e1_cover z₀))) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (hrange : LinearMap.range i = D.eigenspace a₁)
    (σ : Fin 4 ⊕ Fin 4 → V.L.cFiber (e1_cover z₀))
    (hli : LinearIndependent ℂ σ)
    (hleftEigen : ∀ j, D (σ (Sum.inl j)) = a₁ • σ (Sum.inl j))
    (hrightEigen : ∀ j, D (σ (Sum.inr j)) = a₂ • σ (Sum.inr j))
    (hframe : Submodule.span ℂ (Set.range σ) = e1_limitHodge V z₀ 1)
    (chart : (((e1_limitHodge V z₀ 1).comap i) →ₗ[ℂ] (Fin 4 ⊕ Fin 4 → ℂ) ⧸ ((e1_limitHodge V z₀ 1).comap i)) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ) (hψ : AnalyticOnNhd ℂ ψ W)
    (A : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hA : ∀ j, ContinuousAt (A j) 0)
    (hA0 : ∀ j, A j 0 = chart (g34b_tangentMap (g34b_Mlog ι ε c) ((e1_limitHodge V z₀ 1).comap i)
      (Pi.single j 1)))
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
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (4 ^ 2) → ℂ)).smulRight (A j u) +
          ContinuousLinearMap.snd ℂ ℂ (Fin (4 ^ 2) → ℂ)) (0, ψ u))
    (hid : ∀ u ∈ W ∩ {u | ∀ j, u j ≠ 0}, ∀ j,
      (fun s ↦ χ u (period (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))
        =ᶠ[𝓝 0] (fun s ↦ act u j
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) :
    g34b_BoundaryPeriodMap boundary_g34_universalFamily fiber := by
  obtain ⟨hF, hTate⟩ := boundary_g34_limit_fields V z₀ hw h0 hΛ ι ε c i hi a hmark
    D a₁ a₂ hne hrange σ hli hleftEigen hrightEigen hframe
  exact boundary_g34_record_of_marked_chart_identity fiber W hW hW0 period han hdom
    hmarkings ι ε hε c hc _ hF hTate chart ψ hψ A hA hA0
    χ θ hχ hθ hleft hright act hact hid

#print axioms boundary_g34_record_from_rational_limit
end HodgeLean.Foundations.Program
