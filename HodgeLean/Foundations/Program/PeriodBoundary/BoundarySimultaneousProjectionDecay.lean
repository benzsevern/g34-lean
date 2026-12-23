module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousMarking
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNilpotentProjectionLocalBound

@[expose] public section


/-! # Actual simultaneous untwist decay in the ambient projection topology -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Small actual normalized chart coordinates control the simultaneous
untwist projection through the original fixed central marking.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneous_projection_small_chart_bound {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) (p : ℤ) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ∀ (i : Fin n) (v : ℍ),
      d1b_cell (boundary_lifted V z₀ z₀)
          (boundary_coordinateChart V z₀ z i g ((v : ℂ) - (z i : ℂ)) : _) =
        d1b_act g (boundary_coordinateUntwist V z₀ z i ((v : ℂ) - (z i : ℂ))) →
      ‖boundary_coordinateChart V z₀ z i g ((v : ℂ) - (z i : ℂ))‖ < r →
          ‖d1b_proj (boundary_untwisted V z₀ (Function.update z i v) p) -
            d1b_proj (boundary_untwisted V z₀ z p)‖ ≤
          2 * ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
              (boundary_simultaneousForward V z₀ z g)‖ *
            ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
              (boundary_simultaneousBackward V z₀ z g)‖ *
            L * ‖boundary_coordinateChart V z₀ z i g ((v : ℂ) - (z i : ℂ))‖ := by
  have h₀ := boundary_lifted_mem_periodDomain V z₀ z₀
  have hC := d1b_conj_mem V.weight (V.Q (boundary_cover n z₀))
    (d1_hodgeNumbers V (boundary_cover n z₀)) h₀
  obtain ⟨r, L, hr, hL, hproj⟩ :=
    boundary_nilpotent_projection_marked_local_bound (boundary_lifted V z₀ z₀ p)
  refine ⟨r, L, hr, hL, ?_⟩
  intro z g hgz i v hrec hY
  let u : ℂ := (v : ℂ) - (z i : ℂ)
  let Y := boundary_coordinateChart V z₀ z i g u
  let M := boundary_simultaneousMarking V z₀ z hT g
  have hnil : IsNilpotent ((d1b_endCoord (V.L.fiber (boundary_cover n z₀))).symm Y.val) := by
    obtain ⟨X, hX, hXY⟩ := Y.property
    change (d1b_endCoord (V.L.fiber (boundary_cover n z₀))) X = Y.val at hXY
    rw [← hXY, LinearEquiv.symm_apply_apply]
    exact PeriodDomainGeometryGeo_isNilpotent_of_raises _ hC.1.1 X hX.2
  have hslice : boundary_untwisted V z₀ (Function.update z i v) p =
      (d1b_cell (boundary_lifted V z₀ z₀) Y.val p).map M.toLinearMap :=
    boundary_coordinateChart_simultaneous V z₀ z hT i v g hrec p
  have hcentre : (boundary_lifted V z₀ z₀ p).map M.toLinearMap =
      boundary_untwisted V z₀ z p :=
    boundary_simultaneousMarking_centre V z₀ z hT g hgz p
  have h := hproj M Y.val hnil hY
  change ‖d1b_proj ((d1b_cell (boundary_lifted V z₀ z₀) Y.val p).map M.toLinearMap) -
    d1b_proj ((boundary_lifted V z₀ z₀ p).map M.toLinearMap)‖ ≤ _ at h
  have h' : ‖d1b_proj (boundary_untwisted V z₀ (Function.update z i v) p) -
      d1b_proj (boundary_untwisted V z₀ z p)‖ ≤
      2 * ‖PeriodDomainGeometryGeo_theta _ M.toLinearMap‖ *
        ‖PeriodDomainGeometryGeo_theta _ M.symm.toLinearMap‖ * L * ‖Y‖ := by
    simpa only [← hslice, hcentre, Submodule.norm_coe] using h
  simpa only [M, boundary_simultaneousMarking_forward, boundary_simultaneousMarking_backward] using h'

#print axioms boundary_simultaneous_projection_small_chart_bound


set_option maxHeartbeats 400000 in
/-- Coordinate-slice variations of the actual simultaneous untwist have
exponentially small reference projection gaps, with an explicit factor for
the fixed central marking and its inverse. No new graph chart is chosen.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneous_projection_coordinate_decay {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) (p : ℤ) :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < K ∧ ∀ z : Fin n → ℍ,
      ∃ g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀),
        e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g ∧
        d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ ∧
        ∀ (i : Fin n), 1 ≤ (z i).im → 8 ≤ c * (z i).im → ∀ v : ℍ,
          |((v : ℂ) - (z i : ℂ)).im| < c * (z i).im / 4 →
          ‖d1b_proj (boundary_untwisted V z₀ (Function.update z i v) p) -
            d1b_proj (boundary_untwisted V z₀ z p)‖ ≤
          K * ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
              (boundary_simultaneousForward V z₀ z g)‖ *
            ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
              (boundary_simultaneousBackward V z₀ z g)‖ *
            Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖(v : ℂ) - (z i : ℂ)‖ := by
  obtain ⟨r, L, hr, hL, hproj⟩ := boundary_simultaneous_projection_small_chart_bound V z₀ hT p
  obtain ⟨c, hc, hhalf, hb⟩ := boundary_coordinateChart_controlled_variation hn V z₀ hT r hr
  refine ⟨c, 16 * L * r, hc, hhalf, mul_pos (mul_pos (by norm_num) hL) hr, ?_⟩
  intro z
  refine Exists.imp (fun g hg ↦ ?_) (hb z)
  refine ⟨hg.1, hg.2.1, ?_⟩
  intro i hy hheight v hv
  let u : ℂ := (v : ℂ) - (z i : ℂ)
  let Y := boundary_coordinateChart V z₀ z i g u
  have hctrl := hg.2.2 i hy hheight u hv
  have h := hproj z g hg.2.1 i v hctrl.2.1 hctrl.1
  calc
    _ ≤ _ := h
    _ ≤ (2 * ‖PeriodDomainGeometryGeo_theta _ (boundary_simultaneousForward V z₀ z g)‖ *
        ‖PeriodDomainGeometryGeo_theta _ (boundary_simultaneousBackward V z₀ z g)‖ * L) *
        (8 * r * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖u‖) :=
      mul_le_mul_of_nonneg_left hctrl.2.2 (by positivity)
    _ = _ := by ring

#print axioms boundary_simultaneous_projection_coordinate_decay
end HodgeLean.Foundations.Program
