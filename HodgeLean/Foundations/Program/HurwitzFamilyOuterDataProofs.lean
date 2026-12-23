module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyAtlas
public import HodgeLean.Foundations.Program.HurwitzPrymCovLocal
public import HodgeLean.Foundations.Program.RiemannRochProofs.Part02Part2
public import HodgeLean.Foundations.Program.RelativeFrameFamilyFilled

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyOuterDataProofs

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

theorem ramification_finite_aux [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) :
    {x : C c | ∃ j, f c x = (p (β c) j : OnePoint ℂ)}.Finite := by
  classical
  letI := A.chart
  have hSeq : {x : C c | ∃ j, f c x = (p (β c) j : OnePoint ℂ)} =
      f c ⁻¹' Set.range (fun j ↦ (p (β c) j : OnePoint ℂ)) := by
    ext x
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, hj.symm⟩
  have hSc : IsCompact {x : C c | ∃ j, f c x = (p (β c) j : OnePoint ℂ)} := by
    rw [hSeq]
    exact ((Set.finite_range _).isClosed.preimage (A.cover_continuous c)).isCompact
  have hloc : ∀ x ∈ {x : C c | ∃ j, f c x = (p (β c) j : OnePoint ℂ)}, ∃ W ∈ 𝓝 x,
      ∀ y ∈ W, y ∈ {x : C c | ∃ j, f c x = (p (β c) j : OnePoint ℂ)} → y = x := by
    rintro x ⟨j, hj⟩
    have hy : σ (e c x).val = (p (β (π (e c x).val)) j : OnePoint ℂ) := by
      rw [A.sphere_fibre, (e c x).property, hj]
    obtain ⟨φ, hφ, hxφ, n, hn, heq⟩ := A.power_chart (e c x).val j hy
    let W₁ : Set (C c) := (fun z ↦ (e c z).val) ⁻¹' φ.source
    let W₂ : Set (C c) :=
      f c ⁻¹' (Set.range (fun j' : {j' // j' ≠ j} ↦ (p (β c) j'.val : OnePoint ℂ)))ᶜ
    have hW₁ : IsOpen W₁ :=
      φ.open_source.preimage (continuous_subtype_val.comp (e c).continuous)
    have hW₂ : IsOpen W₂ :=
      (Set.finite_range _).isClosed.isOpen_compl.preimage (A.cover_continuous c)
    have hxW₂ : x ∈ W₂ := by
      rintro ⟨j', hj'⟩
      exact j'.2 (A.branch_injective c (OnePoint.coe_injective (hj'.trans hj)))
    refine ⟨W₁ ∩ W₂, (hW₁.inter hW₂).mem_nhds ⟨hxφ, hxW₂⟩, ?_⟩
    rintro y ⟨hyφ, hyW₂⟩ ⟨j'', hj''⟩
    have hjj : j'' = j := by
      by_contra h
      exact hyW₂ ⟨⟨j'', h⟩, hj''.symm⟩
    subst hjj
    have hw (z : C c) (hz : (e c z).val ∈ φ.source)
        (hzj : f c z = (p (β c) j'' : OnePoint ℂ)) : φ (e c z).val = (β c, 0) := by
      have h1 := heq (e c z).val hz
      rw [A.sphere_fibre, (e c z).property, hzj] at h1
      have h2 : (φ (e c z).val).2 ^ n = 0 := by
        have h3 := OnePoint.coe_injective h1
        linear_combination -h3
      refine Prod.ext ?_ ?_
      · rw [A.fibred φ hφ _ hz, (e c z).property]
      · exact (pow_eq_zero_iff hn.ne').1 h2
    have hxy := φ.injOn hyφ hxφ ((hw y hyφ hj'').trans (hw x hxφ hj).symm)
    exact (e c).injective (Subtype.ext hxy)
  choose! W hW hWS using hloc
  obtain ⟨t, htS, hSt⟩ := hSc.elim_nhds_subcover W hW
  refine t.finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hSt hy)
  rw [hWS x (htS x hxt) y hyx hy]
  exact hxt

/-- **A locally injective holomorphic map of Riemann surfaces is a local homeomorphism** at the
points where it is locally injective (inverse function theorem in the charts). Source: Forster, GTM
81, §2 Cor. 2.5 (a holomorphic map is injective near a point iff it is unbranched there; citation
not checked against the text); `RiemannRochTop_injective_analytic_local_homeomorph`,
`b4cov_analyticOnNhd`. -/
theorem isLocalHomeomorphOn_of_injOn {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    (g : X → Y) (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g) (S : Set X)
    (hS : ∀ x ∈ S, ∃ s ∈ 𝓝 x, Set.InjOn g s) : IsLocalHomeomorphOn g S := by
  refine IsLocalHomeomorphOn.mk g _ fun x hx ↦ ?_
  obtain ⟨s, hs, hinj⟩ := hS x hx
  let w := writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x g
  have ha : AnalyticAt ℂ w (extChartAt 𝓘(ℂ, ℂ) x x) :=
    b4cov_analyticOnNhd g hg x _ (b4cov_mem_good (E' := ℂ) g x)
  have hw : ∀ z, w z = extChartAt 𝓘(ℂ, ℂ) (g x) (g ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) :=
    fun z ↦ b4cov_written_apply g x z
  let t : Set ℂ := b4cov_good ℂ ℂ g x ∩ (extChartAt 𝓘(ℂ, ℂ) x).symm ⁻¹' s
  have ht : t ∈ 𝓝 (extChartAt 𝓘(ℂ, ℂ) x x) := by
    refine Filter.inter_mem (b4cov_good_nhds g hg.continuous x) ?_
    exact (continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  have hti : Set.InjOn w t := by
    intro a ha' b hb' hab
    rw [hw, hw] at hab
    have h1 := (extChartAt 𝓘(ℂ, ℂ) (g x)).injOn ha'.1.2 hb'.1.2 hab
    have h2 := hinj ha'.2 hb'.2 h1
    calc a = extChartAt 𝓘(ℂ, ℂ) x ((extChartAt 𝓘(ℂ, ℂ) x).symm a) :=
          ((extChartAt 𝓘(ℂ, ℂ) x).right_inv ha'.1.1).symm
      _ = extChartAt 𝓘(ℂ, ℂ) x ((extChartAt 𝓘(ℂ, ℂ) x).symm b) := by rw [h2]
      _ = b := (extChartAt 𝓘(ℂ, ℂ) x).right_inv hb'.1.1
  obtain ⟨d, hd, hdw⟩ := RiemannRochTop_injective_analytic_local_homeomorph w _ ha t ht hti
  have hW : IsOpen ((chartAt ℂ x).source ∩ g ⁻¹' (chartAt ℂ (g x)).source) :=
    (chartAt ℂ x).open_source.inter (hg.continuous.isOpen_preimage _ (chartAt ℂ (g x)).open_source)
  let u : OpenPartialHomeomorph X Y :=
    (((chartAt ℂ x).trans d).trans (chartAt ℂ (g x)).symm).restrOpen _ hW
  have hφ : ∀ y, chartAt ℂ x y = extChartAt 𝓘(ℂ, ℂ) x y := fun y ↦ by
    simp
  have hφ' : ∀ y, chartAt ℂ (g x) y = extChartAt 𝓘(ℂ, ℂ) (g x) y := fun y ↦ by
    simp
  have hψ : ∀ z, (chartAt ℂ (g x)).symm z = (extChartAt 𝓘(ℂ, ℂ) (g x)).symm z := fun z ↦ by
    simp
  refine ⟨u, ?_, fun y hy ↦ ?_⟩
  · refine ⟨⟨⟨mem_chart_source ℂ x, ?_⟩, ?_⟩, mem_chart_source ℂ x, ?_⟩
    · show chartAt ℂ x x ∈ d.source
      rw [hφ]
      exact hd
    · show d (chartAt ℂ x x) ∈ (chartAt ℂ (g x)).target
      rw [hφ, hdw, hw, extChartAt_to_inv, ← hφ']
      exact (chartAt ℂ (g x)).map_source (mem_chart_source ℂ (g x))
    · exact mem_chart_source ℂ (g x)
  · have hy' := hy.2
    change g y = (chartAt ℂ (g x)).symm (d (chartAt ℂ x y))
    rw [hφ, hdw, hψ]
    exact b4cov_eq_symm_written g x y (by rw [extChartAt_source]; exact hy'.1)
      (by rw [extChartAt_source]; exact hy'.2)

theorem disc_covering_aux [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) (j : Fin r) :
    IsCoveringMapOn (f c) ((((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) (3 * ρ)) \
      {((p (β c) j : ℂ) : OnePoint ℂ)}) := by
  let _ := A.chart
  have _ := A.manifold
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f c) := by
    have h : f c = fun x ↦ σ (e c x).val := funext fun x ↦ (A.sphere_fibre c x).symm
    rw [h]
    exact A.sphere_holomorphic.comp (A.holomorphic_fibre c)
  refine IsCoveringMapOn.of_isLocalHomeomorphOn (A.cover_continuous c) ?_
  refine isLocalHomeomorphOn_of_injOn (f c) hhol _ fun x hx ↦ A.unramified c x ?_
  rintro ⟨k, hk⟩
  obtain ⟨⟨z, hz, hzx⟩, hne⟩ := hx
  have hzk : z = p (β c) k := OnePoint.coe_injective (hzx.trans hk.symm)
  by_cases hkj : k = j
  · subst hkj
    exact hne (hk.symm.trans rfl)
  · have h1 := hsep k j hkj
    rw [Metric.mem_ball, hzk, dist_eq_norm] at hz
    linarith

/-- **Finite fibres of the cover map of a compact fibre.** Over a branch value the fibre lies in the
finite set of `ramification_finite_aux`; elsewhere each of its points has a neighbourhood on which
the cover map is injective (`unramified`), and the fibre is compact. Source:
`HurwitzFamilyAtlas.unramified`; Mathlib `IsCompact.elim_nhds_subcover`; Forster, GTM 81, §4.23
(fibres of a proper nonconstant holomorphic map are finite; citation not checked against the text).
-/
theorem cover_fibre_finite [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) (z : OnePoint ℂ) :
    (f c ⁻¹' {z}).Finite := by
  classical
  by_cases hz : z ∈ Set.range (fun j ↦ (p (β c) j : OnePoint ℂ))
  · obtain ⟨j, rfl⟩ := hz
    exact (ramification_finite_aux A c).subset fun y hy ↦ ⟨j, hy⟩
  · have hc : IsCompact (f c ⁻¹' {z}) :=
      (isClosed_singleton.preimage (A.cover_continuous c)).isCompact
    have hloc : ∀ x ∈ f c ⁻¹' {z}, ∃ W ∈ 𝓝 x, ∀ y ∈ W, y ∈ f c ⁻¹' {z} → y = x := by
      intro x hx
      have hx' : f c x = z := hx
      have hxr : f c x ∉ Set.range (fun j ↦ (p (β c) j : OnePoint ℂ)) := by
        rw [hx']
        exact hz
      obtain ⟨s, hs, hinj⟩ := A.unramified c x hxr
      refine ⟨s, hs, fun y hy hyz ↦ hinj hy (mem_of_mem_nhds hs) ?_⟩
      have hyz' : f c y = z := hyz
      rw [hyz', hx']
    choose! W hW hWS using hloc
    obtain ⟨t, htS, hSt⟩ := hc.elim_nhds_subcover W hW
    refine t.finite_toSet.subset fun y hy ↦ ?_
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hSt hy)
    rw [hWS x (htS x hxt) y hyx hy]
    exact hxt

theorem disc_root_of_covering_aux [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) (x : C c) (j : Fin r)
    (hx : f c x = (p (β c) j : OnePoint ℂ))
    (hcov : IsCoveringMapOn (f c) ((((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) (3 * ρ)) \
      {((p (β c) j : ℂ) : OnePoint ℂ)})) :
    ∃ (n : ℕ) (u : OpenPartialHomeomorph (C c) ℂ), 1 ≤ n ∧
      u ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C c) ∧
      u.source = connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) (3 * ρ))) x ∧
      u.target = {w : ℂ | ‖w‖ ^ n < 3 * ρ} ∧
      ∀ y ∈ u.source, f c y = ((p (β c) j + u y ^ n : ℂ) : OnePoint ℂ) := by
  classical
  letI := A.chart
  haveI := A.manifold
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f c) := by
    have h : f c = fun x ↦ σ (e c x).val := funext fun x ↦ (A.sphere_fibre c x).symm
    rw [h]
    exact A.sphere_holomorphic.comp (A.holomorphic_fibre c)
  have hfc : Continuous (f c) := A.cover_continuous c
  have hfin : ∀ z, (f c ⁻¹' {z}).Finite := cover_fibre_finite A c
  let z0 : ℂ := p (β c) j
  let R : ℝ := 3 * ρ
  have hR : 0 < R := by positivity
  let S : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball z0 R
  let T : Set (OnePoint ℂ) := S \ {(z0 : OnePoint ℂ)}
  have hS : IsOpen S := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  let U : TopologicalSpace.Opens (C c) := ⟨f c ⁻¹' S, hS.preimage hfc⟩
  have hxS : f c x ∈ S := by
    rw [hx]
    exact ⟨z0, Metric.mem_ball_self hR, rfl⟩
  let x' : U := ⟨x, hxS⟩
  letI : LocallyPathConnectedSpace (C c) := ChartedSpace.locallyPathConnectedSpace ℂ (C c)
  letI : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  let D : TopologicalSpace.Opens U := ⟨connectedComponent x', isOpen_connectedComponent⟩
  let xD : D := ⟨x', mem_connectedComponent⟩
  letI : Nonempty D := ⟨xD⟩
  letI : ConnectedSpace D := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let a : D → C c := fun d ↦ d.val.val
  have ha : Continuous a := continuous_subtype_val.comp continuous_subtype_val
  have hai : Function.Injective a := Subtype.val_injective.comp Subtype.val_injective
  let Q : D → S := fun d ↦ ⟨f c (a d), d.val.2⟩
  have hQ : Continuous Q := (hfc.comp ha).subtype_mk _
  have hQcov : IsCoveringMapOn Q ((Subtype.val : S → OnePoint ℂ) ⁻¹' T) :=
    rf7_covering_on_component (f c) hfc hfc.isClosedMap hfin S T hS hcov x hxS
  let Eh : Metric.ball z0 R ≃ₜ S :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (Metric.ball z0 R)
  let pp : D → Metric.ball z0 R := Eh.symm ∘ Q
  let q : D → ℂ := fun d ↦ (pp d).val
  have hp : Continuous pp := Eh.symm.continuous.comp hQ
  have hq : Continuous q := continuous_subtype_val.comp hp
  have hproj (d : D) : f c (a d) = (q d : OnePoint ℂ) := by
    have hh := congrArg Subtype.val (Eh.apply_symm_apply (Q d))
    exact hh.symm
  have htarget : Eh ⁻¹' ((Subtype.val : S → OnePoint ℂ) ⁻¹' T) =
      (Subtype.val : Metric.ball z0 R → ℂ) ⁻¹' (Metric.ball z0 R \ {z0}) := by
    ext z
    change ((Eh z).val ∈ S ∧ (Eh z).val ≠ (z0 : OnePoint ℂ)) ↔
      z.val ∈ Metric.ball z0 R ∧ z.val ≠ z0
    have he : (Eh z).val = (z.val : OnePoint ℂ) := rfl
    rw [he]
    exact ⟨fun h ↦ ⟨z.2, fun hz ↦ h.2 (congrArg (fun v : ℂ ↦ (v : OnePoint ℂ)) hz)⟩,
      fun h ↦ ⟨(Eh z).2, fun hz ↦ h.2 (OnePoint.coe_injective hz)⟩⟩
  have hpcov : IsCoveringMapOn pp
      ((Subtype.val : Metric.ball z0 R → ℂ) ⁻¹' (Metric.ball z0 R \ {z0})) := by
    rw [← htarget]
    exact hQcov.homeomorph_comp Eh.symm
  have hqcov : IsCoveringMapOn q (Metric.ball z0 R \ {z0}) :=
    rf7_covering_comp_subtype (Metric.ball z0 R) (Metric.ball z0 R \ {z0})
      (Metric.isOpen_ball.sdiff isClosed_singleton) Set.sdiff_subset pp hp hpcov
  have hQclosed : IsClosedMap Q :=
    (hfc.isClosedMap.restrictPreimage S).comp
      (isClosed_connectedComponent (x := x')).isClosedEmbedding_subtypeVal.isClosedMap
  have hpclosed : IsClosedMap pp := Eh.symm.isClosedMap.comp hQclosed
  have hqfin (z : ℂ) : (q ⁻¹' {z}).Finite := by
    have hh : (a ⁻¹' (f c ⁻¹' {(z : OnePoint ℂ)})).Finite :=
      Set.Finite.preimage hai.injOn (hfin (z : OnePoint ℂ))
    apply hh.subset
    intro d hd
    change f c (a d) = (z : OnePoint ℂ)
    rw [hproj, show q d = z from hd]
  have hpproper : IsProperMap pp := by
    apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    refine ⟨hp, hpclosed, fun z ↦ ?_⟩
    apply Set.Finite.isCompact
    apply (hqfin z.val).subset
    intro d hd
    exact congrArg Subtype.val hd
  haveI : ∀ d : D, (𝓝[≠] d).NeBot := rf7_punctured_nhds_neBot
  obtain ⟨d₀, hd₀⟩ := (dense_univ.sdiff_finite (hqfin z0)).nonempty
  have hnz : ∃ d : D, q d ≠ z0 := ⟨d₀, hd₀.2⟩
  obtain ⟨k, hk, v, hv, hvR, hvP⟩ := rf7_disc_cover_coordinate q hq z0 R hR
    (fun d ↦ (pp d).2) hqfin hnz hqcov
  letI : Nonempty (rf7_nonzeroLocus q hq z0) := ⟨⟨d₀, hd₀.2⟩⟩
  have hqx : q xD = z0 := OnePoint.coe_injective ((hproj xD).symm.trans hx)
  have hsingle (d : D) (hd : q d = z0) : d = xD :=
    rf7_unique_centre_of_coordinate a ha hai q hq (f c) hfc z0 (hfin _) hproj R hR k hk
      v hv hvR hvP d xD hd hqx
  obtain ⟨uD, huDS, huDT, huDx, huDP⟩ := rf7_fill_disc_coordinate q hq z0 R hR pp hpproper
    (fun _ ↦ rfl) xD hqx hsingle k hk v hv hvR hvP
  have haHol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω a :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  have hfaHol := hhol.comp haHol
  have hchart : b4cov_chart0 ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (OnePoint ℂ) := by
    rw [← b4cov_chartAt_coe z0]
    exact IsManifold.chart_mem_maximalAtlas _
  have hqHol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q := by
    intro d
    have hdsrc : f c (a d) ∈ b4cov_chart0.source := by
      rw [hproj, b4cov_chart0_source]
      exact ⟨q d, rfl⟩
    have hh := ((contMDiffOn_of_mem_maximalAtlas hchart).contMDiffAt
      (b4cov_chart0.open_source.mem_nhds hdsrc)).comp d (hfaHol d)
    have heq : (fun d : D ↦ b4cov_chart0 (f c (a d))) = q := by
      funext d
      rw [hproj, b4cov_chart0_coe]
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun d : D ↦ b4cov_chart0 (f c (a d))) d at hh
    rw [heq] at hh
    exact hh
  have huDcont : Continuous uD := by
    rw [← continuousOn_univ, ← huDS]
    exact uD.continuousOn
  have huDzero : {d : D | uD d = 0}.Finite := by
    apply (Set.finite_singleton xD).subset
    intro d hd
    apply hsingle
    rw [huDP d, hd, zero_pow hk.ne', add_zero]
  have huDpow : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun d : D ↦ uD d ^ k) := by
    have heq : (fun d : D ↦ uD d ^ k) = fun d ↦ q d - z0 := by
      funext d
      rw [huDP d]
      ring
    rw [heq]
    exact hqHol.sub contMDiff_const
  have huDHol := rf7_contMDiff_root_of_finite_zero uD huDcont k hk huDpow huDzero
  have haopen : Topology.IsOpenEmbedding a :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp D.isOpen.isOpenEmbedding_subtypeVal
  let aE := haopen.toOpenPartialHomeomorph a
  let u : OpenPartialHomeomorph (C c) ℂ := aE.symm.trans uD
  have haR : Set.range a = connectedComponentIn (f c ⁻¹' S) x := by
    rw [connectedComponentIn_eq_image (show x ∈ f c ⁻¹' S from hxS)]
    ext y
    exact ⟨fun ⟨d, hd⟩ ↦ ⟨d.val, d.2, hd⟩, fun ⟨d, hd, hy⟩ ↦ ⟨⟨d, hd⟩, hy⟩⟩
  have huS : u.source = connectedComponentIn (f c ⁻¹' S) x := by
    change aE.target ∩ aE.symm ⁻¹' uD.source = _
    rw [huDS, Set.preimage_univ, Set.inter_univ]
    simpa only [aE, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using haR
  have huT : u.target = {w : ℂ | ‖w‖ ^ k < R} := by
    change uD.target ∩ uD.symm ⁻¹' aE.source = _
    change uD.target ∩ uD.symm ⁻¹' Set.univ = _
    rw [Set.preimage_univ, Set.inter_univ, huDT]
  have hua (d : D) : u (a d) = uD d := by
    change uD (aE.symm (a d)) = uD d
    rw [haopen.toOpenPartialHomeomorph_left_inv a]
  have huP (y : C c) (hy : y ∈ u.source) : f c y = ((z0 + u y ^ k : ℂ) : OnePoint ℂ) := by
    rw [huS, ← haR] at hy
    obtain ⟨d, rfl⟩ := hy
    rw [hproj, hua, huDP d]
  have huHol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u u.source := by
    have hcomp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun d : D ↦ u (a d)) := by
      have heq : (fun d : D ↦ u (a d)) = uD := funext hua
      rw [heq]
      exact huDHol
    intro y hy
    rw [huS, ← haR] at hy
    obtain ⟨d, rfl⟩ := hy
    have hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun v : U ↦ u v.val) d.val :=
      contMDiffAt_subtype_iff.mp (hcomp d)
    exact (contMDiffAt_subtype_iff.mp hh).contMDiffWithinAt
  let K : TopologicalSpace.Opens (C c) := ⟨connectedComponent x, isOpen_connectedComponent⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hrK : Set.range a ⊆ connectedComponent x :=
    (isConnected_range ha).isPreconnected.subset_connectedComponent ⟨xD, rfl⟩
  let W : TopologicalSpace.Opens ℂ := ⟨u.target, u.open_target⟩
  have hsymm (z : W) : u.symm z.val ∈ Set.range a := by
    rw [haR, ← huS]
    exact u.map_target z.2
  let inv : W → K := fun z ↦ ⟨u.symm z.val, hrK (hsymm z)⟩
  have hinv : Continuous inv :=
    (continuousOn_iff_continuous_domRestrict.mp u.continuousOn_symm).subtype_mk _
  have hinji : Function.Injective inv := by
    intro z z' h
    have heq : u.symm z.val = u.symm z'.val := congrArg (fun y : K ↦ y.val) h
    exact Subtype.ext (u.symm.injOn z.2 z'.2 heq)
  have hpowerHol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : W ↦ ((z0 + z.val ^ k : ℂ) : OnePoint ℂ)) :=
    b4cov_coe_contMDiff.comp
      ((contDiff_const.add (contDiff_id.pow k)).contMDiff.comp contMDiff_subtype_val)
  have hinvP (z : W) : f c (inv z).val = ((z0 + z.val ^ k : ℂ) : OnePoint ℂ) := by
    have hh := huP (u.symm z.val) (u.map_target z.2)
    rw [u.right_inv z.2] at hh
    exact hh
  have hnc : ∃ y y' : K, f c y.val ≠ f c y'.val := by
    refine ⟨⟨x, mem_connectedComponent⟩, ⟨a d₀, hrK ⟨d₀, rfl⟩⟩, ?_⟩
    change f c x ≠ f c (a d₀)
    rw [hx, hproj]
    exact fun h ↦ hd₀.2 (OnePoint.coe_injective h).symm
  have hinvHol := b6m_contMDiff_of_injective_comp inv hinv hinji
    (fun z : W ↦ ((z0 + z.val ^ k : ℂ) : OnePoint ℂ)) (fun y : K ↦ f c y.val) hpowerHol
    (hhol.comp contMDiff_subtype_val) hnc hinvP
  have huInvHol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u.symm u.target := by
    intro z hz
    have hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : W ↦ u.symm w.val) ⟨z, hz⟩ :=
      (contMDiff_subtype_val.comp hinvHol) ⟨z, hz⟩
    exact (contMDiffAt_subtype_iff.mp hh).contMDiffWithinAt
  exact ⟨k, u, hk, u.mem_maximalAtlas_of_contMDiffOn huHol huInvHol, huS, huT, huP⟩

#print axioms ramification_finite_aux
#print axioms disc_covering_aux
#print axioms disc_root_of_covering_aux

end HodgeLean.Foundations.Program.HurwitzFamilyOuterDataProofs
