module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedPeriod

@[expose] public section

/-! # Deck equivariance in the retained inverse-transport marking -/
noncomputable section
open CategoryTheory Manifold
open scoped TensorProduct ContDiff
namespace HodgeLean.Foundations.Program

variable {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [SimplyConnectedSpace C]

/-- The reference loop obtained from a specified deck transformation and reference point.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_deckLoop (q : C(C, B)) (D : C(C, C)) (hD : ∀ c, q (D c) = q c)
    (c₀ : C) : Path (q c₀) (q c₀) :=
  ((PathConnectedSpace.somePath c₀ (D c₀)).map q.continuous).cast rfl (hD c₀).symm

/-- Monodromy of that same reference loop, on the original rational reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
def boundary_deckMonodromy (L : d1_LocalSystem B) (q : C(C, B))
    (D : C(C, C)) (hD : ∀ c, q (D c) = q c) (c₀ : C) :
    L.fiber (q c₀) ≃ₗ[ℚ] L.fiber (q c₀) :=
  L.transport (Path.Homotopic.Quotient.mk (boundary_deckLoop q D hD c₀))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]

private theorem map_transport_heq (V : d1_PolarizedVHS E B) (p : ℤ)
    {b b' a : B} (h : b' = b)
    (c' : Path.Homotopic.Quotient b' a) (c : Path.Homotopic.Quotient b a) (hc : HEq c' c) :
    (V.F p b').map (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c')).toLinearMap =
      (V.F p b).map (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c)).toLinearMap := by
  subst h
  cases eq_of_heq hc
  rfl

/-- The actual lifted Hodge filtration transforms by inverse reference monodromy.
This fixes the direction of the untwist: E1 uses the positive exponential of its logarithm.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12); inverse-transport marking.
-/
theorem boundary_liftedPeriod_deck (V : d1_PolarizedVHS E B) (q : C(C, B))
    (D : C(C, C)) (hD : ∀ c, q (D c) = q c) (c₀ c : C) (p : ℤ) :
    boundary_liftedPeriod V q c₀ (D c) p =
      (boundary_liftedPeriod V q c₀ c p).map
        ((boundary_deckMonodromy V.L q D hD c₀).symm.toLinearMap.baseChange ℂ) := by
  let γ := PathConnectedSpace.somePath (D c) c₀
  let ρ := PathConnectedSpace.somePath c c₀
  let κ := PathConnectedSpace.somePath c₀ (D c₀)
  let c₁ := (Path.Homotopic.Quotient.mk (γ.map q.continuous)).trans
    (Path.Homotopic.Quotient.mk (boundary_deckLoop q D hD c₀))
  let c₂ := Path.Homotopic.Quotient.mk (ρ.map q.continuous)
  have hheq : HEq c₁ c₂ := by
    have h1 : HEq c₁ (Path.Homotopic.Quotient.mk ((γ.trans κ).map q.continuous)) := by
      rw [show c₁ = Path.Homotopic.Quotient.mk
        ((γ.map q.continuous).trans (boundary_deckLoop q D hD c₀)) from
          (Path.Homotopic.Quotient.mk_trans _ _).symm]
      refine Path.Homotopic.hpath_hext fun t ↦ ?_
      simp only [Path.trans_apply, Path.map_coe, Function.comp_apply,
        boundary_deckLoop, Path.cast_coe]
      split_ifs <;> rfl
    have h2 : Path.Homotopic.Quotient.mk ((γ.trans κ).map q.continuous) =
        Path.Homotopic.Quotient.mk ((ρ.map D.continuous).map q.continuous) :=
      Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map q)
    have h3 : HEq (Path.Homotopic.Quotient.mk ((ρ.map D.continuous).map q.continuous)) c₂ :=
      Path.Homotopic.hpath_hext fun t ↦ by
        simp only [Path.map_coe, Function.comp_apply]
        exact hD (ρ t)
    exact h1.trans (h2 ▸ h3)
  have hmain : (boundary_liftedPeriod V q c₀ (D c) p).map
      ((boundary_deckMonodromy V.L q D hD c₀).toLinearMap.baseChange ℂ) =
        boundary_liftedPeriod V q c₀ c p := by
    have hc : ∀ x, V.L.transport c₁ x = boundary_deckMonodromy V.L q D hD c₀
        (boundary_coverMarking V.L q c₀ (D c) x) :=
      fun x ↦ V.L.d1per_transport_trans _ _ x
    rw [boundary_liftedPeriod, ← Submodule.map_comp]
    have hcomp : (boundary_deckMonodromy V.L q D hD c₀).toLinearMap.baseChange ℂ ∘ₗ
        (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking V.L q c₀ (D c))).toLinearMap =
        (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c₁)).toLinearMap := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a u => simp [hc]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hcomp, map_transport_heq V p (hD c) c₁ c₂ hheq]
    rfl
  rw [← hmain, ← Submodule.map_comp]
  have hid : (boundary_deckMonodromy V.L q D hD c₀).symm.toLinearMap.baseChange ℂ ∘ₗ
      (boundary_deckMonodromy V.L q D hD c₀).toLinearMap.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    simp
  rw [hid, Submodule.map_id]

end HodgeLean.Foundations.Program
