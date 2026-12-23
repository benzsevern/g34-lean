module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingDatumDefs
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesPlumbingDefs
public import HodgeLean.Foundations.Program.HurwitzFamilyMovingRootWindowProofs

import HodgeLean.Foundations.Program.HurwitzFamilyOuterDataProofs
import HodgeLean.Foundations.Program.RelativeFrameAssembly
import HodgeLean.Foundations.Program.RelativeFrameFamilyMovingTopology

import HodgeLean.Foundations.Program.HurwitzFamilyMovingRootWindow

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Manifold
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyMovingRootProofs

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

theorem plumbing_moving_root_window_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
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
      (∀ φ ∈ A.chart.atlas, AnalyticOn ℂ (wT ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' W)) ∧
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
          (Φ (t, (D.P.chart (D.ann k)).symm a)).val ∈ W := by
  obtain ⟨U, hU, hcU, W, wT, hW, hwT, hσ, hcharts⟩ :=
    HurwitzFamilyMovingRootWindow.plumbing_moving_root_continuous_window A hβ hπ c hρ hsep D ram idx
      hDr hram hann hsrc hV hcV hsmall Φ hΦπ hΦσ k
  exact ⟨U, hU, hcU, W, wT, hW, hwT,
    HurwitzFamilyMovingRootWindow.analytic_moving_power_coordinate A (idx k) (D.hdeg k) hW wT hwT hσ,
    hσ, hcharts⟩

theorem plumbing_moving_root_aligned_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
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
      (∀ φ ∈ A.chart.atlas, AnalyticOn ℂ (wT ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' W)) ∧
      ∀ t : V, t.val ∈ U' → ∃ w : OpenPartialHomeomorph (C t) ℂ,
        w ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t) ∧
        (∀ y, y ∈ w.source ↔ (e t y).val ∈ W) ∧
        (∀ y ∈ w.source, w y = wT (e t y).val) ∧
        {v : ℂ | ‖v ^ D.deg k + (p (β t) (idx k) - p (β c) (idx k))‖ ≤ 2 * D.r} ⊆ w.target ∧
        w.symm '' rf4_innerDisc (D.deg k) D.r (p (β t) (idx k) - p (β c) (idx k)) =
          plumbingFibreMap (e := e) Φ hΦπ t '' connectedComponentIn
            (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ))) (ram k).val ∧
        ∀ a ∈ b63r_annulus (D.deg k) D.r,
          (Φ (t, (D.P.chart (D.ann k)).symm a)).val ∈ W ∧
          wT (Φ (t, (D.P.chart (D.ann k)).symm a)).val =
            rf4_rootMap (D.deg k) (p (β t) (idx k) - p (β c) (idx k)) a := by
  obtain ⟨U, hU, hcU, W, wT, hW, hwT, hhol, hσ, hcharts⟩ :=
    plumbing_moving_root_window_aux A hβ hπ c hρ hsep D ram idx hDr hram hann hsrc
      hV hcV hsmall Φ hΦπ hΦσ k
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (hβ.isOpenMap (U ∩ V) (hU.inter hV)) (β c)
      ⟨c, ⟨hcU, hcV⟩, rfl⟩
  let N := β ⁻¹' Metric.ball (β c) δ
  have hN : IsOpen N := Metric.isOpen_ball.preimage hβ.continuous
  have hcN : c ∈ N := Metric.mem_ball_self hδ
  have hNUV : N ⊆ U ∩ V := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hball hx
    exact hβ.injective heq ▸ hy
  have himage : β '' N = Metric.ball (β c) δ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro z hz
      obtain ⟨x, _, rfl⟩ := hball hz
      exact ⟨x, hz, rfl⟩
  let H := (hβ.isEmbedding.homeomorphImage N).trans (Homeomorph.setCongr himage)
  letI : ConnectedSpace ↥(Metric.ball (β c) δ) :=
    isConnected_iff_connectedSpace.mp (Metric.isConnected_ball hδ)
  letI : ConnectedSpace N := H.symm.surjective.connectedSpace H.symm.continuous
  let n := D.deg k
  let ε (t : B) := p (β t) (idx k) - p (β c) (idx k)
  let S := b63r_annulus n D.r
  let φ := D.P.chart (D.ann k)
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (rf8_annulus_isConnected (D.hdeg k) D.hr)
  have hn : 0 < n := D.hdeg k
  have htarget : S ⊆ φ.target := by
    change b63r_annulus (D.deg k) D.r ⊆ (D.P.chart (D.ann k)).target
    rw [← D.hann k]
    exact subset_closure.trans (D.P.contained _)
  let toV (t : N) : V := ⟨t.val, (hNUV t.property).2⟩
  let x (q : N × S) : X := (Φ (toV q.1, φ.symm q.2.val)).val
  have hxW (q : N × S) : x q ∈ W := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hcharts (toV q.1) (hNUV q.1.property).1
    exact h q.2.val q.2.property
  have hx : Continuous x := continuous_subtype_val.comp (Φ.continuous.comp
    ((continuous_subtype_val.subtype_mk (fun t : N ↦ (hNUV t.property).2)).prodMap
      (φ.continuousOn_symm.comp_continuous continuous_subtype_val (fun a ↦ htarget a.property))))
  have hu : Continuous (wT ∘ x) := hwT.comp_continuous hx hxW
  have hε : Continuous (fun q : N × S ↦ ε q.1.val) := by
    have hcoord : Continuous (fun q : N × S ↦ β q.1.val) :=
      (hβ.continuous.comp continuous_subtype_val).comp continuous_fst
    have hposition : Continuous (fun q : N × S ↦ p (β q.1.val)) :=
      A.branch_analytic.continuousOn.comp_continuous hcoord (fun q ↦ ⟨q.1.val, rfl⟩)
    exact ((continuous_apply (idx k)).comp hposition).sub continuous_const
  have ha0 (q : N × S) : q.2.val ≠ 0 := by
    intro h
    have hq := q.2.property.1
    rw [h, norm_zero, zero_pow hn.ne'] at hq
    exact (not_lt_of_ge D.hr.le) hq
  have hsmall' (q : N × S) : ‖ε q.1.val‖ < ‖q.2.val‖ ^ n := by
    have hq := hsmall q.1.val (toV q.1).property (idx k)
    have ha := q.2.property.1
    rw [hDr] at ha
    exact hq.trans ((half_lt_self hρ).trans ha)
  let v (q : N × S) := rf4_rootMap n (ε q.1.val) q.2.val
  have hv : Continuous v := rf7_rootMap_continuous n (D.hdeg k) _ _ hε
    (continuous_subtype_val.comp continuous_snd) ha0 hsmall'
  have hvpow (q : N × S) : v q ^ n = q.2.val ^ n - ε q.1.val :=
    rf7_rootMap_pow n (D.hdeg k) _ _ (ha0 q)
  have hv0 (q : N × S) : v q ≠ 0 := by
    intro he
    have hp := hvpow q
    rw [he, zero_pow hn.ne'] at hp
    have heq := sub_eq_zero.mp hp.symm
    have hlt := hsmall' q
    rw [← norm_pow, heq] at hlt
    exact (lt_irrefl _ hlt)
  have hp (q : N × S) : (wT ∘ x) q ^ n = v q ^ n := by
    have hy := φ.map_target (htarget q.2.property)
    have hf := (hann k).2 (φ.symm q.2.val) hy
    rw [φ.right_inv (htarget q.2.property), (hram k).2] at hf
    have hs := hσ (x q) (hxW q)
    have he := OnePoint.coe_injective
      (hs.symm.trans ((hΦσ (toV q.1, φ.symm q.2.val) (hsrc _ hy)).trans hf))
    change p (β (π (x q))) (idx k) + wT (x q) ^ n =
      p (β c) (idx k) + q.2.val ^ n at he
    rw [hvpow]
    dsimp only [Function.comp_apply, ε]
    rw [show π (x q) = q.1.val from hΦπ _] at he
    linear_combination he
  obtain ⟨ζ, hζ, hal⟩ := rf8_root_alignment n hn (wT ∘ x) v hu hv hv0 hp
  have hζ0 : ζ ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hζ
    exact zero_ne_one hζ
  have hζinv : ζ⁻¹ ^ n = 1 := by rw [inv_pow, hζ, inv_one]
  refine ⟨N, hN, hcN, W, fun x ↦ ζ⁻¹ * wT x, hW, continuousOn_const.mul hwT,
    ?_, ?_⟩
  · intro ψ hψ
    exact analyticOn_const.mul (hhol ψ hψ)
  · intro t ht
    obtain ⟨w, hwm, hws, hwe, hwt, hwi, hwa⟩ := hcharts t (hNUV ht).1
    have hS : IsOpen w.source := w.open_source
    letI : Nonempty (C t) := ⟨plumbingFibreMap (e := e) Φ hΦπ t (ram k).val⟩
    have hg : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y ↦ ζ⁻¹ * w y) w.source :=
      (contMDiffOn_const.mul (contMDiffOn_of_mem_maximalAtlas hwm))
    obtain ⟨w', hws', hwt', hwe', hwm'⟩ :=
      rf8_chart_of_injOn w.source hS _ hg
        (fun a ha b hb hab ↦ w.injOn ha hb (mul_left_cancel₀ (inv_ne_zero hζ0) hab))
    have hpow (z : ℂ) : (ζ * z) ^ n = z ^ n := by rw [mul_pow, hζ, one_mul]
    have hscaled (z : ℂ) (hz : ζ * z ∈ w.target) : z ∈ w'.target := by
      rw [hwt']
      refine ⟨w.symm (ζ * z), w.map_target hz, ?_⟩
      change ζ⁻¹ * w (w.symm (ζ * z)) = z
      rw [w.right_inv hz, ← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
    have hsymm (z : ℂ) (hz : ζ * z ∈ w.target) : w'.symm z = w.symm (ζ * z) := by
      have hy := w.map_target hz
      have he := hwe' _ hy
      change w' (w.symm (ζ * z)) = ζ⁻¹ * w (w.symm (ζ * z)) at he
      rw [w.right_inv hz, ← mul_assoc, inv_mul_cancel₀ hζ0, one_mul] at he
      exact (congrArg w'.symm he.symm).trans (w'.left_inv (hws'.symm ▸ hy))
    refine ⟨w', hwm', fun y ↦ by rw [hws']; exact hws y, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [hws'] at hy
      rw [hwe' y hy, hwe y hy]
    · intro z hz
      apply hscaled z
      apply hwt
      change ‖(ζ * z) ^ n + ε t.val‖ ≤ 2 * D.r
      rwa [hpow]
    · rw [← hwi]
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : ζ * z ∈ rf4_innerDisc n D.r (ε t.val) := by
          change ‖(ζ * z) ^ n + ε t.val‖ < 2 * D.r
          rwa [hpow]
        have hmem : ζ * z ∈ w.target := hwt
          ((show ‖(ζ * z) ^ n + ε t.val‖ < 2 * D.r from hz').le)
        exact ⟨ζ * z, hz', (hsymm z hmem).symm⟩
      · rintro _ ⟨z, hz, rfl⟩
        let z' := ζ⁻¹ * z
        have he : ζ * z' = z := by
          rw [show z' = ζ⁻¹ * z from rfl, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
        have hz' : z' ∈ rf4_innerDisc n D.r (ε t.val) := by
          change ‖(ζ⁻¹ * z) ^ n + ε t.val‖ < 2 * D.r
          rwa [mul_pow, hζinv, one_mul]
        refine ⟨z', hz', ?_⟩
        have hmem : ζ * z' ∈ w.target := by
          rw [he]
          exact hwt ((show ‖z ^ n + ε t.val‖ < 2 * D.r from hz).le)
        rw [hsymm z' hmem, he]
    · intro a ha
      refine ⟨hwa a ha, ?_⟩
      have hh := hal (⟨t.val, ht⟩, ⟨a, ha⟩)
      change wT (Φ (t, φ.symm a)).val = ζ * rf4_rootMap n (ε t.val) a at hh
      change ζ⁻¹ * wT (Φ (t, φ.symm a)).val = rf4_rootMap n (ε t.val) a
      rw [hh, ← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]


#print axioms plumbing_moving_root_window_aux
#print axioms plumbing_moving_root_aligned_aux

end HodgeLean.Foundations.Program.HurwitzFamilyMovingRootProofs
