module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cMatchedLoops
public import HodgeLean.Foundations.Library.Families.TentMovePortPolygonReparam

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cMatchedLoops.lean` to general tent data

Each declaration restates the B6 declaration of the same suffix (`b6m_` replaced by `tm_`) over
`tentPlane b t r` with `tentAdmissible b r` in place of `b6t_plane b t` with `b ∈ b6_chart`; the
proofs are the B6 proofs with the radius and disjointness read from `tentAdmissible`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TentMovePort

open HodgeLean.Foundations.Program

open Manifold Filter Topology Set Metric
open scoped Manifold ContDiff
attribute [local instance] b3Forms_isManifold_real
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Port of `b6m_exists_matched_smoothLoop`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_exists_matched_smoothLoop` (`HurwitzFamilyMarkedB62cMatchedLoops.lean:57`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_exists_matched_smoothLoop {C D : Type}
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
    (Γ : b3_SmoothLoop ℂ C) :
    ∃ P : b3_SmoothLoop ℂ C, ∃ Q : b3_SmoothLoop ℂ D,
      (∀ s, Q.1 s = e (P.1 s)) ∧ b3_period ℂ C P = b3_period ℂ C Γ ∧
      (Set.range P.1 \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
        ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}).Finite := by
  obtain ⟨N, hN, x, ρ, hx, hρ, hball, hmem⟩ :=
    b3Rest_exists_chartCover (E := ℂ) Γ.1 Γ.2.2.continuous Γ.2.1
  let K : b3Rest_Cover ℂ Γ.1 := ⟨N, hN, x, ρ, hx, hρ, hball, hmem⟩
  obtain ⟨L, hLf, γ, hγper, hγ⟩ :=
    tm_exists_matched_polygon_paths b t hb f k hf hk hfn hkn e he Γ.2.1 K
  obtain ⟨P, Q, hP, hQ⟩ := b6m_glue_matched_paths e L.N L.w γ hγper
    (fun j ↦ (hγ j).1) (fun j ↦ (hγ j).2.1)
  obtain ⟨hat, hPm⟩ := b6m_glued_path_chart_control L γ (fun j ↦ (hγ j).1)
    (fun j ↦ (hγ j).2.2.1) P.1 hP
  have hLI {α : C → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
      (hα : b3Forms_IsSmooth α) (hdα : b3Forms_d α = 0) :
      b3Forms_lineIntegral α P.1 0 1 = b3Forms_lineIntegral α Γ.1 0 1 :=
    (b6m_lineIntegral_eq_polygon L P.1 P.2.2 hat hPm hα hdα).trans
      (b3Rest_Poly.lineIntegral_loop hLf Γ.2.2 Γ.2.1 hα hdα)
  refine ⟨P, Q, hQ, ?_, b6m_periodic_gluing_exceptional_finite L.N L.pos γ hγper _
    (fun j ↦ (hγ j).2.2.2) P.1 hP⟩
  funext θ
  have him : b3Forms_d (b3Forms_imForm θ) = 0 := by
    rw [b3Forms_imForm_eq]
    exact b3Forms_d_reForm (by simp : Module.finrank ℂ ℂ = 1) _
  rw [b3Forms_period_eq, b3Forms_period_eq]
  rw [hLI (b3Forms_isSmooth_reForm θ) (b3Forms_d_reForm (by simp) θ),
    hLI (b3Forms_isSmooth_imForm θ) him]

/-- Port of `b6m_exists_regular_matched_smoothLoop`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_exists_regular_matched_smoothLoop` (`HurwitzFamilyMarkedB62cMatchedLoops.lean:97`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_exists_regular_matched_smoothLoop {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    [T2Space C] [T2Space D] [CompactSpace C] [CompactSpace D]
    [ConnectedSpace C] [ConnectedSpace D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r) (ht : t ∈ tentPolydisc b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (hfn : ∃ x y, f x ≠ f y) (hkn : ∃ x y, k x ≠ k y)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = tentSphere b t r (f x))
    (Γ : b3_SmoothLoop ℂ C) :
    ∃ P : b3_SmoothLoop ℂ C, ∃ Q : b3_SmoothLoop ℂ D, ∃ S : Set C, S.Finite ∧
      (∀ s, Q.1 s = e (P.1 s)) ∧ b3_period ℂ C P = b3_period ℂ C Γ ∧
      ∀ x ∈ Set.range P.1 \ S, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x ∧
        ∀ v w : ℂ, SignType.sign (b3_orient ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x w)) = SignType.sign (b3_orient ℂ v w) := by
  classical
  obtain ⟨P, Q, hQ, hP, hbad⟩ := tm_exists_matched_smoothLoop b t hb f k hf hk hfn hkn e he Γ
  let F : Set C := Set.range P.1 \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
    ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}
  let A : Set C := {x | mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x = 0}
  let B : Set D := {y | mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k y = 0}
  have hA : A.Finite := b4cov_critical_finite (by simp) f hf hfn
  have hB : B.Finite := b4cov_critical_finite (by simp) k hk hkn
  refine ⟨P, Q, F ∪ A ∪ e ⁻¹' B,
    (hbad.union hA).union (Set.Finite.preimage e.injective.injOn hB), hQ, hP, ?_⟩
  intro x hx
  have hreg : ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
      ∀ i, z ≠ b i ∧ dist z (b i) ≠ r := by
    by_contra h
    exact hx.2 (Or.inl (Or.inl ⟨hx.1, h⟩))
  obtain ⟨z, hz, hzr⟩ := hreg
  exact tm_filling_comparison_regular b t hb ht f k hf hk e he x z hz.symm hzr
    (fun h ↦ hx.2 (Or.inl (Or.inr h))) (fun h ↦ hx.2 (Or.inr h))


end HodgeLean.Foundations.Library.Families.TentMovePort
