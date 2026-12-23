module

public import HodgeLean.Foundations.Library.Families.RelativeTorusLieChartsDefs

/-! # Assembly of local exponential charts along the zero section

Implication from local holomorphic inverse charts for the literal fibre exponentials.
-/

@[expose] public section

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts

private theorem image_domRestrict_eq {X Y : Type*} {s : Set X} {f : X → Y}
    (W : Set s) :
    s.domRestrict f '' W = f '' (Subtype.val '' W) := by
  rw [image_image]
  rfl

/-- Local holomorphic inverse charts of the actual fibre exponential assemble along the
zero section. Choose a product of a base neighbourhood and a ball at each zero. On any
one fibre these balls are nested, so injectivity on each chart implies injectivity on their
union.
Source: Mathlib fc4f59e, OpenPartialHomeomorph.Basic, ofContinuousOpenRestrict,
and Topology.MetricSpace.Pseudo.Defs, ball_subset_ball (checked against source). -/
theorem hasExponentialChart_of_localCharts
    {E V B T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace T]
    {G : B → Type} [∀ b, AddGroup (G b)]
    {exp : ∀ b, V →+ G b} {incl : ∀ b, G b → T} {base : T → B}
    (C : AnalyticLieCharts E V exp incl base)
    (hlocal : letI := C.charts
      ∀ b : B, ∃ e : OpenPartialHomeomorph (B × V) T,
        (b, 0) ∈ e.source ∧
        (∀ p ∈ e.source, e p = incl p.1 (exp p.1 p.2)) ∧
        ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, E × V) ω e e.source ∧
        ContMDiffOn 𝓘(ℂ, E × V) (𝓘(ℂ, E).prod 𝓘(ℂ, V)) ω e.symm e.target) :
    HasExponentialChart C := by
  classical
  let _ := C.charts
  let f (p : B × V) := incl p.1 (exp p.1 p.2)
  choose e hz he hforward hback using hlocal
  have hrect (b : B) : ∃ (U : Set B) (r : ℝ), IsOpen U ∧ b ∈ U ∧ 0 < r ∧
      U ×ˢ ball (0 : V) r ⊆ (e b).source := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ((e b).open_source.mem_nhds (hz b))
    obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.mp hv
    exact ⟨interior u, r, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, hr,
      (Set.prod_mono interior_subset hrv).trans huv⟩
  choose U r hU hb hr hsub using hrect
  let R (b : B) : Set (B × V) := U b ×ˢ ball 0 (r b)
  let W := ⋃ b, R b
  have hR (b : B) : IsOpen (R b) := (hU b).prod isOpen_ball
  have hW : IsOpen W := isOpen_iUnion hR
  have hRW (b : B) : R b ⊆ W := subset_iUnion R b
  have hzero (b : B) : (b, 0) ∈ W := hRW b ⟨hb b, mem_ball_self (hr b)⟩
  have hagree (b : B) : EqOn (e b) f (R b) := fun _ hp ↦ he b _ (hsub b hp)
  have hinj : InjOn f W := by
    intro p hp q hq hpq
    obtain ⟨b, hp⟩ := mem_iUnion.mp hp
    obtain ⟨c, hq⟩ := mem_iUnion.mp hq
    have hbase : p.1 = q.1 := (C.incl_over p.1 _).symm.trans
      ((congrArg base hpq).trans (C.incl_over q.1 _))
    rcases le_total (r b) (r c) with h | h
    · have hp' : p ∈ R c := ⟨hbase.symm ▸ hq.1, ball_subset_ball h hp.2⟩
      exact (e c).injOn (hsub c hp') (hsub c hq)
        ((hagree c hp').trans (hpq.trans (hagree c hq).symm))
    · have hq' : q ∈ R b := ⟨hbase ▸ hp.1, ball_subset_ball h hq.2⟩
      exact (e b).injOn (hsub b hp) (hsub b hq')
        ((hagree b hp).trans (hpq.trans (hagree b hq').symm))
  have himage (b : B) {s : Set (B × V)} (hs : IsOpen s) (h : s ⊆ R b) :
      IsOpen (f '' s) := by
    rw [← ((hagree b).mono h).image_eq]
    exact (e b).isOpen_image_of_subset_source hs (h.trans (hsub b))
  have hopen : IsOpenMap (W.domRestrict f) := by
    intro s hs
    rw [image_domRestrict_eq]
    have hs' : IsOpen (Subtype.val '' s : Set (B × V)) := hW.isOpenMap_subtype_val s hs
    have hcov : Subtype.val '' s = ⋃ b, (Subtype.val '' s) ∩ R b := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨b, hb⟩ := mem_iUnion.mp x.property
        exact mem_iUnion.mpr ⟨b, ⟨⟨x, hx, rfl⟩, hb⟩⟩
      · intro hp
        obtain ⟨b, hb⟩ := mem_iUnion.mp hp
        exact hb.1
    rw [hcov, image_iUnion]
    exact isOpen_iUnion fun b ↦ himage b (hs'.inter (hR b)) inter_subset_right
  have hF : ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, E × V) ω f W := by
    intro p hp
    obtain ⟨b, hb⟩ := mem_iUnion.mp hp
    exact (((hforward b p (hsub b hb)).contMDiffAt
      ((e b).open_source.mem_nhds (hsub b hb))).congr_of_eventuallyEq
        (mem_of_superset ((hR b).mem_nhds hb) fun q hq ↦ (hagree b hq).symm)).contMDiffWithinAt
  let P : PartialEquiv (B × V) T := {
    toFun := f
    invFun := fun y ↦ if hy : y ∈ f '' W then hy.choose else C.identityChart.symm y
    source := W
    target := f '' W
    map_source' := fun p hp ↦ mem_image_of_mem _ hp
    map_target' := fun y hy ↦ by
      change (if h : y ∈ f '' W then h.choose else C.identityChart.symm y) ∈ W
      rw [dite_eq_left hy]
      exact hy.choose_spec.1
    left_inv' := fun p hp ↦ by
      change (if h : f p ∈ f '' W then h.choose else C.identityChart.symm (f p)) = p
      rw [dite_eq_left (mem_image_of_mem f hp)]
      exact hinj (mem_image_of_mem f hp).choose_spec.1 hp (mem_image_of_mem f hp).choose_spec.2
    right_inv' := fun y hy ↦ by
      change f (if h : y ∈ f '' W then h.choose else C.identityChart.symm y) = y
      rw [dite_eq_left hy]
      exact hy.choose_spec.2 }
  let F := OpenPartialHomeomorph.ofContinuousOpenRestrict P hF.continuousOn hopen hW
  refine ⟨F, hzero, fun _ _ ↦ rfl, hF, ?_⟩
  intro y hy
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨b, hb⟩ := mem_iUnion.mp hp
  have hmem : f p ∈ (e b).target := by
    rw [← hagree b hb]
    exact (e b).map_source (hsub b hb)
  have hEq : F.symm =ᶠ[𝓝 (f p)] (e b).symm := by
    filter_upwards [(himage b (hR b) subset_rfl).mem_nhds (mem_image_of_mem f hb)] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    change F.symm (F q) = (e b).symm (f q)
    rw [F.left_inv (hRW b hq), ← hagree b hq, (e b).left_inv (hsub b hq)]
  exact (((hback b _ hmem).contMDiffAt
    ((e b).open_target.mem_nhds hmem)).congr_of_eventuallyEq hEq).contMDiffWithinAt

#print axioms hasExponentialChart_of_localCharts

end HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts
