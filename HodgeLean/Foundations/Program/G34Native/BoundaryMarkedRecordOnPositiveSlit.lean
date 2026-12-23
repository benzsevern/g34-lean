module

public import HodgeLean.Foundations.Program.G34Native.BoundaryInverseIdentityOnPositiveSlit
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodIsogeny
public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily

@[expose] public section

/-! # The boundary record over O1 on a marked positive slit

The bounded period marking is retained only on the positive slit, while
the untwisted frame extends through the boundary. Rational Hodge markings
supply isogenies at those same specified periods.
-/
noncomputable section
set_option maxRecDepth 4000
open Filter Topology Set
open scoped Matrix
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The O1 cohomological markings supply the isogeny field at the
same period coordinates. The derivative limit is supplied by unit C's
inverse-chart constructor.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5;
Birkenhake--Lange, §1.2; van Geemen, §§5.7--5.11. -/
def boundary_g34_record_on_positive_slit_marked_identity
    {S : Type} (fiber : S → wtr_Variety 4)
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W) (hW0 : (0 : Fin 17 → ℂ) ∈ W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (han : AnalyticOnNhd ℂ period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))))
    (hdom : MapsTo period (W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)))
      (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)))
    (hmarkings : ∀ u (hu : u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ))),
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
    (F₀ : Submodule ℂ (Fin 4 ⊕ Fin 4 → ℂ)) (hF₀ : Module.finrank ℂ F₀ = 4)
    (hTate : F₀ ⊓ LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j)) = ⊥)
    (chart : (F₀ →ₗ[ℂ] (Fin 4 ⊕ Fin 4 → ℂ) ⧸ F₀) ≃ₗ[ℂ] (Fin (4 ^ 2) → ℂ))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ) (hψ : AnalyticOnNhd ℂ ψ W)
    (A : Fin 17 → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hA : ∀ j, ContinuousAt (A j) 0)
    (hA0 : ∀ j, A j 0 = chart (g34b_tangentMap (g34b_Mlog ι ε c) F₀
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
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (4 ^ 2) → ℂ)).smulRight (A j u) +
          ContinuousLinearMap.snd ℂ ℂ (Fin (4 ^ 2) → ℂ)) (0, ψ u))
    (hid : ∀ u ∈ W ∩ (boundary_positiveSlit 17 : Set (Fin 17 → ℂ)), ∀ j,
      (fun s ↦ χ u (period (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))
        =ᶠ[𝓝 0] (fun s ↦ act u j
          (s, ψ (boundary_logMotion (2 * Real.pi * Complex.I) u j s)))) :
    g34b_BoundaryPeriodMap boundary_g34_universalFamily fiber := by
  apply boundary_record_on_positive_slit_inverse_identity boundary_g34_universalFamily fiber
    W hW hW0 period han hdom ?_ ι ε hε c hc F₀ hF₀ hTate chart ψ hψ A hA hA0
    χ θ hχ hθ hleft hright act hact hid
  intro u hu
  obtain ⟨s, e, hJ, hF, hpol⟩ := hmarkings u hu
  refine ⟨s, ?_⟩
  rw [boundary_g34_universalFamily_fibres]
  exact boundary_isogeny_at_marked_period _ _ e hJ hF hpol

#print axioms boundary_g34_record_on_positive_slit_marked_identity
end HodgeLean.Foundations.Program
