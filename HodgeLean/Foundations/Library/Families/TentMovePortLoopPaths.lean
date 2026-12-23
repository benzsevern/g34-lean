module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLoopPaths
public import HodgeLean.Foundations.Library.Families.TentMovePortLocalCharts

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cLoopPaths.lean` to general tent data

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

/-- Port of `b6m_exists_matched_polygon_paths`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_exists_matched_polygon_paths` (`HurwitzFamilyMarkedB62cLoopPaths.lean:104`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_exists_matched_polygon_paths {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    [T2Space C] [T2Space D] [CompactSpace C] [CompactSpace D]
    [ConnectedSpace C] [ConnectedSpace D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (hfn : ∃ x y, f x ≠ f y) (hkn : ∃ x y, k x ≠ k y)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = tentSphere b t r (f x))
    {P : ℝ → C} (hper : Function.Periodic P 1) (K : b3Rest_Cover ℂ P) :
    ∃ L : b3Rest_Poly ℂ C, L.Follows P ∧ ∃ γ : ℤ → ℝ → C,
      (∀ j, γ (j + L.N) = γ j) ∧ ∀ j,
      b3A_IsGoodPath (E := ℂ) (γ j) (L.w j) (L.w (j + 1)) ∧
      b3A_IsGoodPath (E := ℂ) (e ∘ γ j) (e (L.w j)) (e (L.w (j + 1))) ∧
      (∀ s, γ j s ∈ (chartAt ℂ (L.x j)).source ∧
        chartAt ℂ (L.x j) (γ j s) ∈ ball (chartAt ℂ (L.x j) (L.x j)) (L.r j)) ∧
      (Set.range (γ j) \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
        ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}).Finite := by
  obtain ⟨S, hS, hpaths⟩ := tm_filling_good_paths_off_finite b t hb f k hf hk hfn hkn e he
  obtain ⟨L, hLf, hLavoid, hLr⟩ := b6m_exists_polygon_vertices_off_finite hper K S hS
  have hex (j : ℤ) : ∃ γ : ℝ → C,
      b3A_IsGoodPath (E := ℂ) γ (L.w j) (L.w (j + 1)) ∧
      b3A_IsGoodPath (E := ℂ) (e ∘ γ) (e (L.w j)) (e (L.w (j + 1))) ∧
      (∀ s, γ s ∈ (chartAt ℂ (L.x j)).source ∧
        chartAt ℂ (L.x j) (γ s) ∈ ball (chartAt ℂ (L.x j) (L.x j)) (L.r j)) ∧
      (Set.range γ \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
        ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}).Finite := by
    obtain ⟨ho, hc⟩ := b6m_chart_ball_open_preconnected (L.x j) (L.r j) (L.ball_sub j)
    obtain ⟨γ, hγ, hγt, hγr, hbad⟩ := hpaths _ ho hc (L.w j) ⟨L.mem_w j, hLavoid j⟩
      (L.w (j + 1)) ⟨L.mem_w' j, hLavoid (j + 1)⟩
    exact ⟨γ, hγ, hγt, (fun s ↦ (hγr s).1), hbad⟩
  have hw1 (j : ℤ) : L.w (j + L.N + 1) = L.w (j + 1) := by
    rw [show j + L.N + 1 = (j + 1) + L.N by ring, L.w_add]
  refine ⟨L, hLf, ?_⟩
  exact b3Rest_exists_periodic_choice L.N _
    (fun j γ ↦ by simp only [L.w_add, hw1, L.x_add, hLr]) hex


end HodgeLean.Foundations.Library.Families.TentMovePort
