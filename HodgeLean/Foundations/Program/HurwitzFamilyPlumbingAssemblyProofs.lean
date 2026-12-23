module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssemblyDefs
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesPlumbingDefs

import HodgeLean.Foundations.Program.HurwitzFamilyOuterData
import HodgeLean.Foundations.Program.HurwitzFamilyOuterDataProofs
import HodgeLean.Foundations.Program.RelativeFrameAssemblyProofs
import HodgeLean.Foundations.Program.RelativeFrameFamilyCentre
import HodgeLean.Foundations.Program.RelativeFrameFamilyCovering
import HodgeLean.Foundations.Program.RiemannRochProofs.Part03Part1

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssemblyProofs

open HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssembly

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

private theorem cover_holomorphic (A : HurwitzFamilyAtlas E β π C e r f σ p) (b : B) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b) := by
  letI := A.chart
  haveI := A.manifold
  have he : f b = fun x ↦ σ (e b x).val := funext fun x ↦ (A.sphere_fibre b x).symm
  rw [he]
  exact A.sphere_holomorphic.comp (A.holomorphic_fibre b)

private theorem cover_open [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (b : B) : IsOpenMap (f b) := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  let g := f b
  let φ := extChartAt 𝓘(ℂ, ℂ) x
  let ψ := extChartAt 𝓘(ℂ, ℂ) (g x)
  let F := writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x g
  have hc := A.cover_continuous b
  have ha : AnalyticAt ℂ F (φ x) :=
    b4cov_analyticOnNhd g (cover_holomorphic A b) x _ (b4cov_mem_good g x)
  have hlocal : 𝓝 (F (φ x)) ≤ map F (𝓝 (φ x)) := by
    apply ha.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro h
    have hconst := b4cov_eventually_of_written g hc x h
    have hfin := HurwitzFamilyOuterDataProofs.cover_fibre_finite A b (g x)
    have havoid : (g ⁻¹' {g x} \ {x})ᶜ ∈ 𝓝 x :=
      hfin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    have hne : (𝓝[≠] x).NeBot := rf7_punctured_nhds_neBot x
    have hfalse : ∀ᶠ y in 𝓝[≠] x, False := by
      filter_upwards [nhdsWithin_le_nhds hconst, nhdsWithin_le_nhds havoid,
        self_mem_nhdsWithin] with y hy hn hne
      exact hn ⟨hy, hne⟩
    exact hne.ne (eventually_false_iff_eq_bot.mp hfalse)
  have h := map_mono (m := ψ.symm) hlocal
  change map ψ.symm (𝓝 (F (φ x))) ≤ map ψ.symm (map F (𝓝 (φ x))) at h
  have hcoord : F (φ x) = ψ (g x) := by
    dsimp only [F, φ, ψ]
    rw [b4cov_written_apply, extChartAt_to_inv]
  rw [hcoord, map_map] at h
  have hψ := map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℂ, ℂ)) (g x)
  rw [modelWithCornersSelf_coe, range_id, nhdsWithin_univ] at hψ
  rw [← b4cov_map_nhds_eq g hc x] at h
  exact hψ ▸ h

/-- The reference disc preimage at a branch value. -/
private def referenceDisc {c : B} (g : C c → OnePoint ℂ) (a : ℂ) (R : ℝ) : Set (C c) :=
  g ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball a R)

private theorem referenceDisc_eq {c : B} (g : C c → OnePoint ℂ) (a : ℂ) (R : ℝ) :
    referenceDisc g a R = g ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball a R) := rfl

private theorem referenceDisc_component [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (j : Fin r) (x : C c) (hx : f c x = (p (β c) j : OnePoint ℂ)) :
    ∃ (n : ℕ) (u : OpenPartialHomeomorph (C c) ℂ), 1 ≤ n ∧
      u.source = connectedComponentIn (referenceDisc (f c) (p (β c) j) (3 * ρ)) x ∧
      u.target = {z | ‖z‖ ^ n < 3 * ρ} ∧
      (∀ y ∈ u.source, f c y = ((p (β c) j + u y ^ n : ℂ) : OnePoint ℂ)) ∧
      connectedComponentIn (referenceDisc (f c) (p (β c) j) (2 * ρ)) x =
        u.symm '' {z | ‖z‖ ^ n < 2 * ρ} := by
  obtain ⟨n, u, hn, -, hs, ht, hp⟩ :=
    A.disc_root_of_covering c hρ hsep x j hx (A.disc_covering c hρ hsep j)
  refine ⟨n, u, hn, hs, ht, hp, ?_⟩
  let T : Set ℂ := {z | ‖z‖ ^ n < 2 * ρ}
  have hT : T ⊆ u.target := by
    rw [ht]
    exact fun z hz ↦ (show ‖z‖ ^ n < 2 * ρ from hz).trans (by linarith)
  have hval (z : ℂ) (hz : z ∈ T) :
      f c (u.symm z) = ((p (β c) j + z ^ n : ℂ) : OnePoint ℂ) := by
    rw [hp _ (u.map_target (hT hz)), u.right_inv (hT hz)]
  have hsub : u.symm '' T ⊆ referenceDisc (f c) (p (β c) j) (2 * ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, Metric.mem_ball.mpr ?_, (hval z hz).symm⟩
    rwa [dist_eq_norm, add_sub_cancel_left, norm_pow]
  have hx2 : x ∈ referenceDisc (f c) (p (β c) j) (2 * ρ) :=
    ⟨_, Metric.mem_ball_self (by positivity), hx.symm⟩
  have h23 : referenceDisc (f c) (p (β c) j) (2 * ρ) ⊆
      referenceDisc (f c) (p (β c) j) (3 * ρ) :=
    preimage_mono (image_mono (Metric.ball_subset_ball (by linarith)))
  have hmem (y : C c) (hy : y ∈ connectedComponentIn
      (referenceDisc (f c) (p (β c) j) (2 * ρ)) x) : y ∈ u.symm '' T := by
    have hys : y ∈ u.source := hs.symm ▸ connectedComponentIn_mono x h23 hy
    obtain ⟨z, hz, he⟩ := connectedComponentIn_subset _ _ hy
    have he' := OnePoint.coe_injective (he.trans (hp y hys))
    rw [he', Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow] at hz
    exact ⟨u y, hz, u.left_inv hys⟩
  have hconn : IsPreconnected T := by
    have he : T = {z : ℂ | ‖(0 : ℂ) + z ^ n - 0‖ < 2 * ρ} := by
      ext z
      simp only [T, mem_setOf_eq, zero_add, sub_zero, norm_pow]
    rw [he]
    have hzero : ‖(0 : ℂ) - 0‖ < 2 * ρ := by
      rw [sub_zero, norm_zero]
      positivity
    apply ((rf7_power_domain_star 0 0 (2 * ρ) hzero n).isPathConnected ?_).isConnected.isPreconnected
    simpa only [mem_setOf_eq, zero_add, sub_zero, zero_pow (by omega : n ≠ 0), norm_zero] using
      (show 0 < 2 * ρ by positivity)
  have himage : IsPreconnected (u.symm '' T) :=
    hconn.image _ (u.continuousOn_symm.mono hT)
  exact subset_antisymm hmem
    (himage.subset_connectedComponentIn (hmem x (mem_connectedComponentIn hx2)) hsub)

private theorem lift_unramified_coordinate {G Y : Type} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [TopologicalSpace Y] [ChartedSpace G Y]
    {g : Y → ℂ} {q : ℂ → OnePoint ℂ} {x : Y}
    (hg : ContinuousAt g x) (hq : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q (g x))
    {S : Set ℂ} (hS : S ∈ 𝓝 (g x)) (hi : InjOn q S)
    (hcomp : ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, ℂ) ω (q ∘ g) x) :
    ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, ℂ) ω g x := by
  obtain ⟨v, hv, -, hvq, -, hvs⟩ :=
    RiemannRochTop_injective_holomorphic_coordinates q (g x) hq S hS hi
  apply (hvs.comp x hcomp).congr_of_eventuallyEq
  filter_upwards [hg (v.open_source.mem_nhds hv), hg hvq] with y hy hqy
  exact ((congrArg v.symm hqy.symm).trans (v.left_inv hy)).symm

private theorem lift_unramified {G Y Z : Type} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [TopologicalSpace Y] [ChartedSpace G Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) ω Z]
    {g : Y → Z} {q : Z → OnePoint ℂ} {x : Y}
    (hg : ContinuousAt g x) (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q)
    {S : Set Z} (hS : S ∈ 𝓝 (g x)) (hi : InjOn q S)
    (hcomp : ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, ℂ) ω (q ∘ g) x) :
    ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, ℂ) ω g x := by
  let v := chartAt ℂ (g x)
  have hx : g x ∈ v.source := mem_chart_source ℂ (g x)
  have ht := v.map_source hx
  have hm : v ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω Z :=
    IsManifold.chart_mem_maximalAtlas (g x)
  have hv := contMDiffAt_of_mem_maximalAtlas hm hx
  have hvs := contMDiffAt_symm_of_mem_maximalAtlas hm ht
  have he : v.symm ∘ (v ∘ g) =ᶠ[𝓝 x] g := by
    filter_upwards [hg (v.open_source.mem_nhds hx)] with y hy
    exact v.left_inv hy
  have hpre : v.symm ⁻¹' S ∈ 𝓝 (v (g x)) :=
    hvs.continuousAt.preimage_mem_nhds (by rwa [v.left_inv hx])
  have hlocal : v.target ∩ v.symm ⁻¹' S ∈ 𝓝 (v (g x)) :=
    inter_mem (v.open_target.mem_nhds ht) hpre
  have hcoord : ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, ℂ) ω (v ∘ g) x := by
    apply lift_unramified_coordinate (q := q ∘ v.symm) (hv.continuousAt.comp hg)
      (hq.contMDiffAt.comp _ hvs) hlocal
    · exact fun _ ha _ hb hab ↦ v.symm.injOn ha.1 hb.1 (hi ha.2 hb.2 hab)
    · exact hcomp.congr_of_eventuallyEq (he.mono fun _ hy ↦ congrArg q hy)
  exact (hvs.comp x hcoord).congr_of_eventuallyEq he.symm

theorem outer_stationary_aux [TopologicalSpace B] (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ}
    (hρ : 0 < ρ) (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (hsrc : ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2))
    {V : Set B} (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2)
    (t : V) (i : Fin D.P.n) :
    (plumbingFibreMap (e := e) Φ hΦπ t).symm.toOpenPartialHomeomorph ≫ₕ D.P.chart i ∈
      IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t) := by
  let h := plumbingFibreMap (e := e) Φ hΦπ t
  let a := D.P.chart i
  let u := h.symm.toOpenPartialHomeomorph ≫ₕ a
  have hfix (y : C c) (hy : y ∈ a.source) : f t (h y) = f c y := by
    rw [← A.sphere_fibre t, plumbingFibreMap_val]
    exact hΦσ (t, y) (hsrc i hy)
  have hnc (y : C c) (hy : y ∈ a.source) :
      f t (h y) ∉ range (fun j ↦ (p (β t) j : OnePoint ℂ)) := by
    rintro ⟨j, hj⟩
    have hdist := hsrc i hy j (p (β t) j) ((hfix y hy).symm.trans hj.symm)
    rw [dist_eq_norm] at hdist
    exact (not_lt_of_ge (hsmall t t.property j).le) hdist
  change u ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t)
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro y hy
    have hya : h.symm y ∈ a.source := hy.2
    obtain ⟨S, hS, hi⟩ := (A.outerRegion_isOpen_injOn c (by positivity : 0 ≤ ρ / 2)).2
      (h.symm y) (hsrc i hya)
    have hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f c ∘ h.symm) y := by
      apply (cover_holomorphic A t).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [h.symm.continuous.continuousAt (a.open_source.mem_nhds hya)] with z hz
      exact (hfix (h.symm z) hz).symm.trans (congrArg (f t) (h.apply_symm_apply z))
    have hh := lift_unramified h.symm.continuous.continuousAt (cover_holomorphic A c) hS hi hf
    exact ((contMDiffAt_of_mem_maximalAtlas (D.P.analytic i) hya).comp y hh).contMDiffWithinAt
  · intro z hz
    have hza : z ∈ a.target := hz.1
    have hy := a.map_target hza
    obtain ⟨S, hS, hi⟩ := A.unramified t (h (a.symm z)) (hnc _ hy)
    have ha := (contMDiffOn_symm_of_mem_maximalAtlas (D.P.analytic i)).contMDiffAt
      (a.open_target.mem_nhds hza)
    have hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f t ∘ h ∘ a.symm) z := by
      apply ((cover_holomorphic A c).contMDiffAt.comp z ha).congr_of_eventuallyEq
      filter_upwards [a.open_target.mem_nhds hza] with w hw
      exact hfix (a.symm w) (a.map_target hw)
    exact (lift_unramified (h.continuous.continuousAt.comp ha.continuousAt)
      (cover_holomorphic A t) hS hi hf).contMDiffWithinAt

theorem outer_analytic_aux [TopologicalSpace B] (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (hβ : Topology.IsOpenEmbedding β) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (hsrc : ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2))
    {V : Set B} (hV : IsOpen V) (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2)
    (i : Fin D.P.n) :
    ∀ φ ∈ A.chart.atlas, AnalyticOn ℂ
      (familyPlumbingOuterCoordinate Φ (D.P.chart i) ∘ φ.symm)
      (φ.target ∩ φ.symm ⁻¹' familyPlumbingOuterSource Φ (D.P.chart i)) := by
  letI := A.chart
  haveI := A.manifold
  let a := D.P.chart i
  let S := familyPlumbingOuterSource Φ a
  let g := familyPlumbingOuterCoordinate Φ a
  have hπ : Continuous π := by
    apply hβ.isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro x
    let v := chartAt (E × ℂ) x
    have hx : x ∈ v.source := mem_chart_source (E × ℂ) x
    apply (continuousAt_fst.comp (v.continuousOn.continuousAt
      (v.open_source.mem_nhds hx))).congr
    filter_upwards [v.open_source.mem_nhds hx] with y hy
    exact A.fibred v (chart_mem_atlas (E × ℂ) x) y hy
  let inc : {x : X // π x ∈ V} → X := Subtype.val
  have hopen := (hV.preimage hπ).isOpenMap_subtype_val.comp Φ.isOpenMap
  have hS : IsOpen S := by
    convert hopen _ (a.open_source.preimage continuous_snd) using 1
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      exact ⟨Φ.symm ⟨x, hx⟩, hxa, congrArg Subtype.val (Φ.apply_symm_apply ⟨x, hx⟩)⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(Φ q).property, ?_⟩
      change (Φ.symm (Φ q)).2 ∈ a.source
      rwa [Φ.symm_apply_apply]
  have hg (x : X) (hx : x ∈ S) : ContinuousAt g x := by
    obtain ⟨hxV, hxa⟩ := hx
    let y : {x : X // π x ∈ V} := ⟨x, hxV⟩
    let proj : {x : X // π x ∈ V} → C c := fun w ↦ (Φ.symm w).2
    have hproj : Continuous proj := continuous_snd.comp Φ.symm.continuous
    have ha : ContinuousAt a (proj y) :=
      a.continuousOn.continuousAt (a.open_source.mem_nhds hxa)
    have he : (g ∘ inc) = (a ∘ proj) :=
      funext fun w ↦ familyPlumbingOuterCoordinate_apply Φ a w.val w.property
    have hc : ContinuousAt (g ∘ inc) y := by
      rw [he]
      exact ContinuousAt.comp (f := proj) ha hproj.continuousAt
    exact ((hV.preimage hπ).isOpenEmbedding_subtypeVal.continuousAt_iff).mp hc
  have hσg (x : X) (hx : x ∈ S) : f c (a.symm (g x)) = σ x := by
    obtain ⟨hxV, hxa⟩ := hx
    have he : g x = a (Φ.symm ⟨x, hxV⟩).2 :=
      familyPlumbingOuterCoordinate_apply Φ a x hxV
    rw [he, a.left_inv hxa]
    have h := hΦσ (Φ.symm ⟨x, hxV⟩) (hsrc i hxa)
    rw [Φ.apply_symm_apply] at h
    exact h.symm
  intro φ hφ z hz
  have hm : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × ℂ) ω X :=
    IsManifold.subset_maximalAtlas hφ
  have hφs := contMDiffAt_symm_of_mem_maximalAtlas hm hz.1
  let y := φ.symm z
  have hy : y ∈ S := hz.2
  obtain ⟨hyV, hya⟩ := hy
  have hy' : y ∈ S := ⟨hyV, hya⟩
  have he : g y = a (Φ.symm ⟨y, hyV⟩).2 :=
    familyPlumbingOuterCoordinate_apply Φ a y hyV
  have ht : g y ∈ a.target := he.symm ▸ a.map_source hya
  have has := contMDiffAt_symm_of_mem_maximalAtlas (D.P.analytic i) ht
  have hyref : a.symm (g y) ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) := by
    rw [he, a.left_inv hya]
    exact hsrc i hya
  obtain ⟨T, hT, hi⟩ := (A.outerRegion_isOpen_injOn c (by positivity : 0 ≤ ρ / 2)).2
    _ hyref
  have hcomp : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ω
      ((f c ∘ a.symm) ∘ (g ∘ φ.symm)) z := by
    apply (A.sphere_holomorphic.contMDiffAt.comp z hφs).congr_of_eventuallyEq
    filter_upwards [hφs.continuousAt (hS.mem_nhds hy')] with w hw
    exact hσg (φ.symm w) hw
  have hlocal : a.target ∩ a.symm ⁻¹' T ∈ 𝓝 (g y) :=
    inter_mem (a.open_target.mem_nhds ht) (has.continuousAt.preimage_mem_nhds hT)
  exact (lift_unramified_coordinate ((hg y hy').comp hφs.continuousAt)
    ((cover_holomorphic A c).contMDiffAt.comp _ has) hlocal
    (fun _ hb _ hc he ↦ a.symm.injOn hb.1 hc.1 (hi hb.2 hc.2 he))
    hcomp).contDiffAt.analyticAt.analyticWithinAt

theorem inner_disjoint_aux [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k)) :
    Pairwise fun k k' : Fin D.m ↦ Disjoint
      (connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ)))
        (ram k).val)
      (connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k') (2 * ρ)))
        (ram k').val) := by
  intro k l hkl
  by_cases he : idx k = idx l
  · rw [(hram k).2, (hram l).2, ← he]
    apply disjoint_left.mpr
    intro y hy hz
    have hcomp := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hz).symm
    have hz2 : (ram l).val ∈ referenceDisc (f c) (p (β c) (idx k)) (2 * ρ) :=
      ⟨_, Metric.mem_ball_self (by positivity), (by rw [he]; exact (hram l).1.symm)⟩
    have hzK : (ram l).val ∈ connectedComponentIn
        (referenceDisc (f c) (p (β c) (idx k)) (2 * ρ)) (ram k).val :=
      hcomp.symm ▸ mem_connectedComponentIn hz2
    obtain ⟨n, u, hn, hs, _, hp, _⟩ :=
      referenceDisc_component A c hρ hsep (idx k) (ram k).val (hram k).1
    have hlx : (ram l).val ∈ u.source := by
      rw [hs]
      exact connectedComponentIn_mono _ (preimage_mono (image_mono
        (Metric.ball_subset_ball (by linarith)))) hzK
    have hkx : (ram k).val ∈ u.source := by
      rw [hs]
      exact mem_connectedComponentIn ⟨_, Metric.mem_ball_self (by positivity), (hram k).1.symm⟩
    have zero_at (q : Fin D.m) (hq : idx q = idx k) (hx : (ram q).val ∈ u.source) :
        u (ram q).val = 0 := by
      have h := OnePoint.coe_injective ((hp _ hx).symm.trans (hq ▸ (hram q).1))
      exact (pow_eq_zero_iff (by omega : n ≠ 0)).mp (add_left_cancel (h.trans (add_zero _).symm))
    exact hkl (ram.injective (Subtype.ext (u.injOn hkx hlx
      ((zero_at k rfl hkx).trans (zero_at l he.symm hlx).symm))))
  · apply disjoint_left.mpr
    intro y hy hyl
    obtain ⟨z, hz, hzy⟩ := connectedComponentIn_subset _ _ hy
    obtain ⟨w, hw, hwy⟩ := connectedComponentIn_subset _ _ hyl
    have hzw := OnePoint.coe_injective (hzy.trans hwy.symm)
    rw [← hzw] at hw
    have hdist : 6 * ρ < dist (D.c k) (D.c l) := by
      rw [(hram k).2, (hram l).2, dist_eq_norm]
      exact hsep (idx k) (idx l) he
    have hzk : dist z (D.c k) < 2 * ρ := Metric.mem_ball.mp hz
    have hzl : dist z (D.c l) < 2 * ρ := Metric.mem_ball.mp hw
    have ht : dist (D.c k) (D.c l) ≤ dist z (D.c k) + dist z (D.c l) := by
      rw [dist_comm z (D.c k)]
      exact dist_triangle (D.c k) z (D.c l)
    linarith

theorem inner_cover_aux [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k))
    (y : C c) :
    y ∈ outerRegion f (fun b ↦ p (β b)) c ρ ∨ ∃ k, y ∈
      connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ)))
        (ram k).val := by
  classical
  by_cases hy : y ∈ outerRegion f (fun b ↦ p (β b)) c ρ
  · exact Or.inl hy
  · change ¬ (∀ (j : Fin r) (z : ℂ), f c y = (z : OnePoint ℂ) →
      ρ < dist z (p (β c) j)) at hy
    push_neg at hy
    obtain ⟨j, z, he, hz⟩ := hy
    let a := p (β c) j
    let S := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball a (2 * ρ)
    have hyS : f c y ∈ S := ⟨z, Metric.mem_ball.mpr (by linarith), he.symm⟩
    letI : LocallyPathConnectedSpace (C c) := ChartedSpace.locallyPathConnectedSpace ℂ (C c)
    have himage := rf7_component_image_eq (f c) (A.cover_continuous c) (cover_open A c)
      (A.cover_continuous c).isClosedMap S (OnePoint.isOpenMap_coe _ Metric.isOpen_ball)
      ((Metric.isConnected_ball (by positivity : 0 < 2 * ρ)).image _
        OnePoint.continuous_coe.continuousOn) y hyS
    obtain ⟨x, hx, hxa⟩ := himage.ge (show (a : OnePoint ℂ) ∈ S from
      ⟨a, Metric.mem_ball_self (by positivity), rfl⟩)
    let k := ram.symm ⟨x, j, hxa⟩
    have hk : (ram k).val = x := congrArg Subtype.val (ram.apply_symm_apply ⟨x, j, hxa⟩)
    have hj : idx k = j := A.branch_injective c
      (OnePoint.coe_injective ((hram k).1.symm.trans ((congrArg (f c) hk).trans hxa)))
    refine Or.inr ⟨k, ?_⟩
    rw [(hram k).2, hj, hk]
    change y ∈ connectedComponentIn (f c ⁻¹' S) x
    rw [← connectedComponentIn_eq hx]
    exact mem_connectedComponentIn hyS

theorem inner_overlap_aux [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r) (hDr : D.r = ρ)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k))
    (hann : ∀ k, (D.P.chart (D.ann k)).source ⊆ connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (3 * ρ))) (ram k).val ∧
      ∀ y ∈ (D.P.chart (D.ann k)).source,
        f c y = ((D.c k + D.P.chart (D.ann k) y ^ D.deg k : ℂ) : OnePoint ℂ))
    (k : Fin D.m) :
    outerRegion f (fun b ↦ p (β b)) c ρ ∩
        connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ)))
          (ram k).val =
      (D.P.chart (D.ann k)).symm '' b63r_annulus (D.deg k) D.r := by
  let a := D.c k
  let x := (ram k).val
  let P := f c
  let K₂ := connectedComponentIn (referenceDisc P a (2 * ρ)) x
  let K₃ := connectedComponentIn (referenceDisc P a (3 * ρ)) x
  let v := D.P.chart (D.ann k)
  let S := b63r_annulus (D.deg k) ρ
  have hr := referenceDisc_component A c hρ hsep (idx k) x (hram k).1
  rw [← (hram k).2] at hr
  obtain ⟨n, u, hn, hu, ht, hp, h₂⟩ := hr
  have h₂' : K₂ = u.symm '' {z : ℂ | ‖z‖ ^ n < 2 * ρ} := h₂
  have hu₂ : {z : ℂ | ‖z‖ ^ n < 2 * ρ} ⊆ u.target := by
    rw [ht]
    exact fun z hz ↦ (show ‖z‖ ^ n < 2 * ρ from hz).trans (by linarith)
  have hpowDist (d : ℕ) (z : ℂ) : dist (a + z ^ d) a = ‖z‖ ^ d := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_pow]
  let L := outerRegion f (fun b ↦ p (β b)) c ρ ∩ K₂
  have ha : a = p (β c) (idx k) := (hram k).2
  have houter (y : C c) (z : ℂ) (hy : P y = (z : OnePoint ℂ)) (hz : dist z a < 2 * ρ) :
      y ∈ outerRegion f (fun b ↦ p (β b)) c ρ ↔ ρ < dist z a := by
    constructor
    · intro hyO
      rw [ha]
      exact hyO (idx k) z hy
    · intro hd j w hw
      have he := OnePoint.coe_injective (hw.symm.trans hy)
      change ρ < dist w (p (β c) j)
      rw [he]
      by_cases hj : j = idx k
      · rw [hj, ← ha]
        exact hd
      · have hsep' := hsep (idx k) j (Ne.symm hj)
        rw [← ha, ← dist_eq_norm] at hsep'
        have htriangle := dist_triangle a z (p (β c) j)
        rw [dist_comm a z] at htriangle
        linarith
  have hL : L = u.symm '' b63r_annulus n ρ := by
    change _ ∩ K₂ = _
    rw [h₂']
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      have hval := hp _ (u.map_target (hu₂ hz))
      rw [u.right_inv (hu₂ hz)] at hval
      have hd : dist (a + z ^ n) a < 2 * ρ := (hpowDist n z).symm ▸ hz
      exact ⟨z, ⟨(hpowDist n z) ▸ (houter _ _ hval hd).mp hy, hz⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hval := hp _ (u.map_target (hu₂ hz.2))
      rw [u.right_inv (hu₂ hz.2)] at hval
      exact ⟨(houter _ _ hval ((hpowDist n z).symm ▸ hz.2)).mpr
        ((hpowDist n z).symm ▸ hz.1), z, hz.2, rfl⟩
  have hconn : IsPreconnected L := by
    rw [hL]
    exact (rf8_annulus_isConnected hn hρ).isPreconnected.image _
      (u.continuousOn_symm.mono (fun _ hz ↦ hu₂ hz.2))
  have hpiece : D.P.piece (D.ann k) = S := by rw [D.hann, hDr]
  have hvT : closure S ⊆ v.target := hpiece ▸ D.P.contained (D.ann k)
  have hvS := subset_closure.trans hvT
  have hvpow (z : ℂ) (hz : z ∈ v.target) :
      P (v.symm z) = ((a + z ^ D.deg k : ℂ) : OnePoint ℂ) := by
    change f c (v.symm z) = ((D.c k + z ^ D.deg k : ℂ) : OnePoint ℂ)
    have he : f c (v.symm z) = ((D.c k + v (v.symm z) ^ D.deg k : ℂ) : OnePoint ℂ) :=
      (hann k).2 _ (v.map_target hz)
    rwa [v.right_inv hz] at he
  have hK₂cut : K₃ ∩ referenceDisc P a (2 * ρ) ⊆ K₂ := by
    rintro y ⟨hy, z, hz, he⟩
    have hys : y ∈ u.source := hu.symm ▸ hy
    have hval := OnePoint.coe_injective (he.trans (hp y hys))
    rw [hval, Metric.mem_ball, hpowDist] at hz
    exact h₂'.symm ▸ ⟨u y, hz, u.left_inv hys⟩
  have hleft : v.symm '' S ⊆ L := by
    rintro _ ⟨z, hz, rfl⟩
    have hval := hvpow z (hvS hz)
    have hd : dist (a + z ^ D.deg k) a < 2 * ρ := (hpowDist _ _).symm ▸ hz.2
    exact ⟨(houter _ _ hval hd).mpr ((hpowDist _ _).symm ▸ hz.1),
      hK₂cut ⟨(hann k).1 (v.map_target (hvS hz)), _, Metric.mem_ball.mpr hd, hval.symm⟩⟩
  have hclosed : IsClosed (v.symm '' closure S) :=
    ((hpiece ▸ D.P.compact (D.ann k)).image_of_continuousOn
      (v.continuousOn_symm.mono hvT)).isClosed
  have hopen : IsOpen (v.symm '' S) :=
    v.symm.isOpen_image_of_subset_source (rf4_annulus_isOpen _ _) hvS
  have hrelative : L ∩ (v.symm '' closure S) ⊆ v.symm '' S := by
    rintro y ⟨⟨hyO, hyK⟩, z, hz, rfl⟩
    have hval := hvpow z (hvT hz)
    obtain ⟨w, hw, he⟩ := connectedComponentIn_subset _ _ hyK
    have hwz := OnePoint.coe_injective (he.trans hval)
    have hd := Metric.mem_ball.mp hw
    rw [hwz, hpowDist] at hd
    have hl := (houter _ _ hval ((hpowDist _ _).symm ▸ hd)).mp hyO
    rw [hpowDist] at hl
    exact ⟨z, ⟨hl, hd⟩, rfl⟩
  have hcover : L ⊆ (v.symm '' S) ∪ (v.symm '' closure S)ᶜ := by
    intro y hy
    by_cases hz : y ∈ v.symm '' closure S
    · exact Or.inl (hrelative ⟨hy, hz⟩)
    · exact Or.inr hz
  have hd : Disjoint (v.symm '' S) (v.symm '' closure S)ᶜ :=
    disjoint_left.mpr fun _ hy hz ↦ hz (image_mono subset_closure hy)
  obtain ⟨z, hz⟩ := (rf8_annulus_isConnected (D.hdeg k) hρ).nonempty
  have hnonempty : (L ∩ (v.symm '' S)).Nonempty :=
    ⟨v.symm z, hleft ⟨z, hz, rfl⟩, z, hz, rfl⟩
  rw [hDr]
  exact subset_antisymm
    (hconn.subset_left_of_subset_union hopen hclosed.isOpen_compl hd hcover hnonempty) hleft

end HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssemblyProofs
