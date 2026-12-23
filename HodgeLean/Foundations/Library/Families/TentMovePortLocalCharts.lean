module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLocalCharts
public import HodgeLean.Foundations.Library.Families.TentMovePortAnalyticPaths

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cLocalCharts.lean` to general tent data

Each declaration restates the B6 declaration of the same suffix (`b6m_` replaced by `tm_`) over
`tentPlane b t r` with `tentAdmissible b r` in place of `b6t_plane b t` with `b ∈ b6_chart`; the
proofs are the B6 proofs with the radius and disjointness read from `tentAdmissible`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TentMovePort

open HodgeLean.Foundations.Program

open Manifold Filter Topology Set
open scoped Manifold ContDiff
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Port of `b6m_filling_local_good_paths`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_filling_local_good_paths` (`HurwitzFamilyMarkedB62cLocalCharts.lean:105`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_filling_local_good_paths {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = tentSphere b t r (f x))
    (x : C) (a : ℂ) (hxa : f x = (a : OnePoint ℂ))
    (U : Set C) (hU : U ∈ 𝓝 x)
    (hfd : ∀ y ∈ U, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y ≠ 0)
    (hkd : ∀ y ∈ U, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k (e y) ≠ 0) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ γ : ℝ → C,
      b3A_IsGoodPath (E := ℂ) γ x y ∧
      b3A_IsGoodPath (E := ℂ) (e ∘ γ) (e x) (e y) ∧ (∀ s, γ s ∈ U) ∧
      (Set.range γ \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
        ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}).Finite := by
  obtain ⟨ρ, hρ, ι, hia, him, hchart⟩ := b6m_filling_local_chart f hf x a hxa U hU hfd
  refine ⟨ι '' Metric.ball a ρ, him, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  have hseg : segment ℝ a (a + (z - a)) ⊆ Metric.ball a ρ :=
    (convex_ball a ρ).segment_subset (Metric.mem_ball_self hρ) (by simpa using hz)
  obtain ⟨γ, hγ, hγt, hγr, hbad⟩ := tm_filling_good_segment b t hb f k hk e he a (z - a) ι
    (fun w hw ↦ (hchart w (hseg hw)).1)
    (fun w hw ↦ (hchart w (hseg hw)).2.1)
    (fun w hw ↦ hkd (ι w) (hchart w (hseg hw)).2.2)
  refine ⟨γ, ?_, ?_, ?_, hbad⟩
  · simpa [hia] using hγ
  · simpa [hia] using hγt
  · intro s
    obtain ⟨w, hw, hws⟩ := hγr s
    rw [← hws]
    exact (hchart w (hseg hw)).2.2

/-- Port of `b6m_filling_good_paths_on`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_filling_good_paths_on` (`HurwitzFamilyMarkedB62cLocalCharts.lean:139`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_filling_good_paths_on {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = tentSphere b t r (f x))
    (U : Set C) (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hfinite : ∀ x ∈ U, ∃ a : ℂ, f x = (a : OnePoint ℂ))
    (hfd : ∀ x ∈ U, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x ≠ 0)
    (hkd : ∀ x ∈ U, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k (e x) ≠ 0)
    {x y : C} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ γ : ℝ → C, b3A_IsGoodPath (E := ℂ) γ x y ∧
      b3A_IsGoodPath (E := ℂ) (e ∘ γ) (e x) (e y) ∧ (∀ s, γ s ∈ U) ∧
      (Set.range γ \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
        ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}).Finite := by
  refine hUc.induction₂ (fun x y ↦ ∃ γ : ℝ → C, b3A_IsGoodPath (E := ℂ) γ x y ∧
    b3A_IsGoodPath (E := ℂ) (e ∘ γ) (e x) (e y) ∧ (∀ s, γ s ∈ U) ∧
    (Set.range γ \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
      ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}).Finite) ?_ ?_ ?_ hx hy
  · intro z hz
    obtain ⟨a, ha⟩ := hfinite z hz
    obtain ⟨V, hV, hpaths⟩ := tm_filling_local_good_paths b t hb f k hf hk e he
      z a ha U (hUo.mem_nhds hz) hfd hkd
    exact nhdsWithin_le_nhds (Filter.eventually_of_mem hV hpaths)
  · rintro p q r _ _ _ ⟨γ, hγ, hγt, hγU, hγbad⟩ ⟨δ, hδ, hδt, hδU, hδbad⟩
    refine ⟨fun s ↦ if s ≤ 1 / 2 then γ (2 * s) else δ (2 * s - 1),
      hγ.trans hδ, ?_, ?_, ?_⟩
    · simpa only [Function.comp_def, apply_ite] using hγt.trans hδt
    · intro s
      dsimp only
      split_ifs
      · exact hγU _
      · exact hδU _
    · apply (hγbad.union hδbad).subset
      rintro z ⟨⟨s, rfl⟩, hs⟩
      dsimp only at hs ⊢
      split_ifs at hs ⊢
      · exact Or.inl ⟨⟨2 * s, rfl⟩, hs⟩
      · exact Or.inr ⟨⟨2 * s - 1, rfl⟩, hs⟩
  · rintro p q _ _ ⟨γ, hγ, hγt, hγU, hγbad⟩
    refine ⟨fun s ↦ γ (1 - s), hγ.symm, hγt.symm, (fun s ↦ hγU (1 - s)), ?_⟩
    apply hγbad.subset
    rintro z ⟨⟨s, rfl⟩, hs⟩
    exact ⟨⟨1 - s, rfl⟩, hs⟩

/-- Port of `b6m_filling_good_paths_off_finite`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_filling_good_paths_off_finite` (`HurwitzFamilyMarkedB62cLocalCharts.lean:186`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_filling_good_paths_off_finite {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    [T2Space C] [T2Space D] [CompactSpace C] [CompactSpace D]
    [ConnectedSpace C] [ConnectedSpace D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (hfn : ∃ x y, f x ≠ f y) (hkn : ∃ x y, k x ≠ k y)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = tentSphere b t r (f x)) :
    ∃ S : Set C, S.Finite ∧ ∀ W : Set C, IsOpen W → IsPreconnected W →
      ∀ x ∈ W \ S, ∀ y ∈ W \ S, ∃ γ : ℝ → C,
      b3A_IsGoodPath (E := ℂ) γ x y ∧
      b3A_IsGoodPath (E := ℂ) (e ∘ γ) (e x) (e y) ∧ (∀ s, γ s ∈ W \ S) ∧
      (Set.range γ \ {x | ∃ z : ℂ, (z : OnePoint ℂ) = f x ∧
        ∀ i, z ≠ b i ∧ dist z (b i) ≠ r}).Finite := by
  let A : Set C := {x | mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x = 0}
  let B : Set D := {y | mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k y = 0}
  let S : Set C := A ∪ e ⁻¹' B ∪ f ⁻¹' {OnePoint.infty}
  have hA : A.Finite := b4cov_critical_finite (by simp) f hf hfn
  have hB : B.Finite := b4cov_critical_finite (by simp) k hk hkn
  have hS : S.Finite := (hA.union (Set.Finite.preimage e.injective.injOn hB)).union
    (b4cov_fiber_finite (by simp) f hf hfn OnePoint.infty)
  refine ⟨S, hS, fun W hWo hWc x hx y hy ↦ ?_⟩
  have hconn : IsPreconnected (W \ S) :=
    b4cov_isPreconnected_diff_finite hWo hWc hS
      (fun x _ ↦ b4cov_goodPoint (by simp : Module.finrank ℂ ℂ = 1) x)
  apply tm_filling_good_paths_on b t hb f k hf hk e he (W \ S)
    (hWo.sdiff hS.isClosed) hconn
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx hy
  · have hinf : f z ≠ OnePoint.infty := fun h ↦ hz.2 (Or.inr h)
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hinf
    exact ⟨a, ha.symm⟩
  · exact fun h ↦ hz.2 (Or.inl (Or.inl h))
  · exact fun h ↦ hz.2 (Or.inl (Or.inr h))


end HodgeLean.Foundations.Library.Families.TentMovePort
