module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cPolygonReparam
public import HodgeLean.Foundations.Library.Families.TentMovePortLoopPaths

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cPolygonReparam.lean` to general tent data

Each declaration restates the B6 declaration of the same suffix (`b6m_` replaced by `tm_`) over
`tentPlane b t r` with `tentAdmissible b r` in place of `b6t_plane b t` with `b ∈ b6_chart`; the
proofs are the B6 proofs with the radius and disjointness read from `tentAdmissible`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TentMovePort

open HodgeLean.Foundations.Program

open Manifold Filter Topology Set Metric
open scoped Manifold ContDiff
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Port of `b6m_polygon_matched_parameters`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_polygon_matched_parameters` (`HurwitzFamilyMarkedB62cPolygonReparam.lean:96`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_polygon_matched_parameters {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = tentSphere b t r (f x))
    (L : b3Rest_Poly ℂ C)
    (hfin : ∀ j z, z ∈ segment ℝ (L.A j) (L.B j) →
      f ((chartAt ℂ (L.x j)).symm z) ≠ OnePoint.infty)
    (hkd : ∀ j z, z ∈ segment ℝ (L.A j) (L.B j) →
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k (e ((chartAt ℂ (L.x j)).symm z)) ≠ 0) :
    ∃ σ : ℤ → ℝ → ℝ, (∀ j, σ (j + L.N) = σ j) ∧ ∀ j,
      ContDiff ℝ 1 (σ j) ∧ (∀ s, σ j s ∈ Icc 0 1) ∧ σ j 0 = 0 ∧ σ j 1 = 1 ∧
      b3A_IsGoodPath (E := ℂ)
        (fun s ↦ (chartAt ℂ (L.x j)).symm (L.A j + σ j s • (L.B j - L.A j)))
        (L.w j) (L.w (j + 1)) ∧
      b3A_IsGoodPath (E := ℂ)
        (fun s ↦ e ((chartAt ℂ (L.x j)).symm (L.A j + σ j s • (L.B j - L.A j))))
        (e (L.w j)) (e (L.w (j + 1))) ∧
      (∀ s, σ j s ∈ Ioo 0 1 →
        (∀ i, b4cov_chart0 (f ((chartAt ℂ (L.x j)).symm
            (L.A j + σ j s • (L.B j - L.A j)))) ≠ b i ∧
          dist (b4cov_chart0 (f ((chartAt ℂ (L.x j)).symm
            (L.A j + σ j s • (L.B j - L.A j))))) (b i) ≠ r) →
        0 < deriv (σ j) s) := by
  have hw1 (j : ℤ) : L.w (j + L.N + 1) = L.w (j + 1) := by
    rw [show j + L.N + 1 = (j + 1) + L.N by ring, L.w_add]
  have hA (j : ℤ) : L.A (j + L.N) = L.A j := by
    simp only [b3Rest_Poly.A, L.x_add, L.w_add]
  have hB (j : ℤ) : L.B (j + L.N) = L.B j := by
    simp only [b3Rest_Poly.B, L.x_add, hw1]
  refine b3Rest_exists_periodic_choice L.N (fun j σ ↦
    ContDiff ℝ 1 σ ∧ (∀ s, σ s ∈ Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      b3A_IsGoodPath (E := ℂ)
        (fun s ↦ (chartAt ℂ (L.x j)).symm (L.A j + σ s • (L.B j - L.A j)))
        (L.w j) (L.w (j + 1)) ∧
      b3A_IsGoodPath (E := ℂ)
        (fun s ↦ e ((chartAt ℂ (L.x j)).symm (L.A j + σ s • (L.B j - L.A j))))
        (e (L.w j)) (e (L.w (j + 1))) ∧
      (∀ s, σ s ∈ Ioo 0 1 →
        (∀ i, b4cov_chart0 (f ((chartAt ℂ (L.x j)).symm
            (L.A j + σ s • (L.B j - L.A j)))) ≠ b i ∧
          dist (b4cov_chart0 (f ((chartAt ℂ (L.x j)).symm
            (L.A j + σ s • (L.B j - L.A j))))) (b i) ≠ r) →
        0 < deriv σ s))
    (fun j σ ↦ by simp only [L.x_add, L.w_add, hw1, hA, hB]) ?_
  intro j
  let φ := chartAt ℂ (L.x j)
  have hsub : segment ℝ (L.A j) (L.B j) ⊆ φ.target :=
    ((convex_ball _ _).segment_subset (L.mem_w j).2 (L.mem_w' j).2).trans (L.ball_sub j)
  have hi : ∀ z ∈ segment ℝ (L.A j) (L.A j + (L.B j - L.A j)),
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ.symm z := by
    intro z hz
    have ht := hsub (by simpa only [add_sub_cancel] using hz)
    exact (contMDiffOn_chart_symm (n := ω) _ ht).contMDiffAt (φ.open_target.mem_nhds ht)
  obtain ⟨σ, hd, hr, h0, h1, hg, hge, hpos⟩ := tm_filling_holomorphic_segment b t hb f k hf hk
    e he (L.A j) (L.B j - L.A j) φ.symm hi
    (by simpa only [add_sub_cancel] using hfin j)
    (by simpa only [add_sub_cancel] using hkd j)
  have ha : φ.symm (L.A j) = L.w j := φ.left_inv (L.mem_w j).1
  have hb' : φ.symm (L.B j) = L.w (j + 1) := φ.left_inv (L.mem_w' j).1
  refine ⟨σ, hd, hr, h0, h1, ?_, ?_, hpos⟩
  · simpa only [add_sub_cancel, ha, hb'] using hg
  · simpa only [add_sub_cancel, ha, hb'] using hge


end HodgeLean.Foundations.Library.Families.TentMovePort
