module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingDatumDefs
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesPlumbingDefs


public import HodgeLean.Foundations.Program.HurwitzFamilyMovingRootWindowProofs

import HodgeLean.Foundations.Program.RelativeFrameAssembly
import HodgeLean.Foundations.Program.RelativeFrameFamilyMovingTopology

/-! Implications from a proper Hurwitz atlas and a stationary trivialisation give
a continuous moving window. A continuous root satisfying the local power identity
is analytic in total-space charts. These general constructions supply the inner-chart
data for plumbing. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Manifold
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyMovingRootWindow

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-- A continuous moving power window with compatible fibre charts.
This construction applies to general proper Hurwitz atlases, and G34 uses the local model on its printed window.
Source: G34 v1.5 §8.1, proof of Lemma 8.2 (local model, TeX lines 475–480, checked against source). -/
theorem plumbing_moving_root_continuous_window [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r) (hDr : D.r = ρ)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k))
    (hann : ∀ k, (D.P.chart (D.ann k)).source ⊆ connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (3 * ρ))) (ram k).val ∧
      ∀ y ∈ (D.P.chart (D.ann k)).source,
        f c y = ((D.c k + D.P.chart (D.ann k) y ^ D.deg k : ℂ) : OnePoint ℂ))
    (hsrc : ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2))
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2)
    (k : Fin D.m) :
    ∃ U' : Set B, IsOpen U' ∧ c ∈ U' ∧ ∃ (W : Set X) (wT : X → ℂ), IsOpen W ∧
      ContinuousOn wT W ∧
      (∀ x ∈ W,
        σ x = ((p (β (π x)) (idx k) + wT x ^ D.deg k : ℂ) : OnePoint ℂ)) ∧
      ∀ t : V, t.val ∈ U' → ∃ w : OpenPartialHomeomorph (C t) ℂ,
        w ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t) ∧
        (∀ y, y ∈ w.source ↔ (e t y).val ∈ W) ∧
        (∀ y ∈ w.source, w y = wT (e t y).val) ∧
        {v : ℂ | ‖v ^ D.deg k + (p (β t) (idx k) - p (β c) (idx k))‖ ≤ 2 * D.r} ⊆ w.target ∧
        w.symm '' rf4_innerDisc (D.deg k) D.r (p (β t) (idx k) - p (β c) (idx k)) =
          plumbingFibreMap (e := e) Φ hΦπ t '' connectedComponentIn
            (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ))) (ram k).val ∧
        ∀ a ∈ b63r_annulus (D.deg k) D.r,
          (Φ (t, (D.P.chart (D.ann k)).symm a)).val ∈ W :=
  HurwitzFamilyMovingRootWindowProofs.plumbing_moving_root_continuous_window_aux A hβ hπ c hρ hsep D ram idx
    hDr hram hann hsrc hV hcV hsmall Φ hΦπ hΦσ k

example : (1 : ℂ) ^ 2 + 1 / 4 = 5 / 4 := by norm_num

/-- A continuous root in a moving power model is analytic in total-space charts.
This construction applies to general proper Hurwitz atlases, and G34 uses the local model on its printed window.
Source: G34 v1.5 §8.1, proof of Lemma 8.2 (local model, TeX lines 475–480, checked against source). -/
theorem analytic_moving_power_coordinate [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (j : Fin r) {n : ℕ} (hn : 0 < n) {W : Set X} (hW : IsOpen W)
    (wT : X → ℂ) (hwT : ContinuousOn wT W)
    (hσ : ∀ x ∈ W,
      σ x = ((p (β (π x)) j + wT x ^ n : ℂ) : OnePoint ℂ)) :
    ∀ φ ∈ A.chart.atlas, AnalyticOn ℂ (wT ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' W) :=
  HurwitzFamilyMovingRootWindowProofs.analytic_moving_power_coordinate_aux A j hn hW wT hwT hσ

example : (1 / 4 : ℂ) + (1 : ℂ) ^ 2 ≠ (1 / 4 : ℂ) + (0 : ℂ) ^ 2 := by norm_num

#print axioms plumbing_moving_root_continuous_window
#print axioms analytic_moving_power_coordinate

end HodgeLean.Foundations.Program.HurwitzFamilyMovingRootWindow
