module

public import HodgeLean.Foundations.Library.Families.RelativeExponentialChartAssembly
public import HodgeLean.Foundations.Library.Families.RelativeExponentialGerm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local inverse charts for the normalized relative exponential
-/

@[expose] public section

noncomputable section

open Filter Manifold Set
open scoped ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts

variable {E V B T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace T]
  {G : B → Type} [∀ b, AddGroup (G b)]
  {exp : ∀ b, V →+ G b} {incl : ∀ b, G b → T} {base : T → B}
  (C : AnalyticLieCharts E V exp incl base)

private def fibreCoordinate (b : B) (v : V) : V :=
  (C.identityChart.symm (incl b (exp b v))).2

private theorem fibreCoordinate_zero (b : B) : fibreCoordinate C b 0 = 0 := by
  unfold fibreCoordinate
  rw [map_zero, ← C.chart_zero b, C.identityChart.left_inv (C.zero_mem b)]

private theorem fibreInChart (b : B) :
    ∀ᶠ v in 𝓝 (0 : V), incl b (exp b v) ∈ C.identityChart.target := by
  apply (C.fibre_continuous b).continuousAt.tendsto.eventually
  change C.identityChart.target ∈ 𝓝 (incl b (exp b 0))
  rw [map_zero, ← C.chart_zero b]
  exact C.identityChart.open_target.mem_nhds (C.identityChart.map_source (C.zero_mem b))

private theorem fibreChart_eq (b : B) (v : V)
    (h : incl b (exp b v) ∈ C.identityChart.target) :
    (b, fibreCoordinate C b v) ∈ C.identityChart.source ∧
    C.identityChart (b, fibreCoordinate C b v) = incl b (exp b v) := by
  let y := incl b (exp b v)
  have hs := C.identityChart.map_target h
  have he := C.identityChart.right_inv h
  have hb : (C.identityChart.symm y).1 = b := by
    rw [← C.chart_over _ hs, he]
    exact C.incl_over b _
  have hp : (b, fibreCoordinate C b v) = C.identityChart.symm y :=
    Prod.ext hb.symm rfl
  rw [hp]
  exact ⟨hs, he⟩

private theorem smulVelocity_tendsto_zero (v : V) :
    Tendsto (fun t : ℂ ↦ t • v) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun t : ℂ ↦ t • v) :=
    continuous_id.smul (continuous_const (y := v))
  have ht := hc.tendsto (0 : ℂ)
  rw [zero_smul] at ht
  exact ht

private theorem fibreLaw_eventually (b : B) :
    ∀ᶠ p : V × V in 𝓝 (0, 0),
      fibreCoordinate C b (p.1 + p.2) =
        C.localLaw (b, (fibreCoordinate C b p.1, fibreCoordinate C b p.2)) := by
  let φ := fibreCoordinate C b
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt φ 0 := (C.vertical_normalization b).continuousAt
    have ht := hc.tendsto
    rw [show φ 0 = 0 from fibreCoordinate_zero C b] at ht
    exact ht
  have hleft : Tendsto (Prod.fst : V × V → V) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.tendsto ((0 : V), (0 : V))
  have hright : Tendsto (Prod.snd : V × V → V) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.tendsto ((0 : V), (0 : V))
  have hpair : Tendsto (fun p : V × V ↦ (b, (φ p.1, φ p.2))) (𝓝 (0, 0)) (𝓝 (b, (0, 0))) :=
    tendsto_const_nhds.prodMk_nhds ((hφ.comp hleft).prodMk_nhds (hφ.comp hright))
  have hadd : Tendsto (fun p : V × V ↦ p.1 + p.2) (𝓝 (0, 0)) (𝓝 0) := by
    simpa only [add_zero] using hleft.add hright
  filter_upwards [hpair.eventually (C.localLaw_eq b),
    (continuous_fst.tendsto ((0 : V), (0 : V))).eventually (fibreInChart C b),
    (continuous_snd.tendsto ((0 : V), (0 : V))).eventually (fibreInChart C b),
    hadd.eventually (fibreInChart C b)] with p hp hx hy hsum
  obtain ⟨_, _, hl, x, y, hx', hy', hxy⟩ := hp
  have hxexp : x = exp b p.1 := C.incl_injective b (hx'.symm.trans (fibreChart_eq C b _ hx).2)
  have hyexp : y = exp b p.2 := C.incl_injective b (hy'.symm.trans (fibreChart_eq C b _ hy).2)
  have hsum' := fibreChart_eq C b _ hsum
  rw [hxexp, hyexp, ← map_add] at hxy
  exact congrArg Prod.snd (C.identityChart.injOn hsum'.1 hl (hsum'.2.trans hxy.symm))

private def secondArgument : V →L[ℂ] E × (V × V) :=
  (ContinuousLinearMap.inr ℂ E (V × V)).comp (ContinuousLinearMap.inr ℂ V V)

private def lawDerivative (law : E × (V × V) → V) (p : E × V) : V →L[ℂ] V :=
  (fderiv ℂ law (p.1, (p.2, 0))).comp secondArgument

private theorem lawDerivative_analytic {law : E × (V × V) → V} {a : E}
    [FiniteDimensional ℂ V] (h : AnalyticAt ℂ law (a, (0, 0))) :
    AnalyticAt ℂ (lawDerivative law) (a, 0) := by
  let _ := FiniteDimensional.completeSpace ℂ V
  let pre : ((E × (V × V)) →L[ℂ] V) →L[ℂ] V →L[ℂ] V :=
    ContinuousLinearMap.apply ℂ _ secondArgument
      ∘L ContinuousLinearMap.compL ℂ V (E × (V × V)) V
  have hi : AnalyticAt ℂ (fun p : E × V ↦ (p.1, (p.2, (0 : V)))) (a, 0) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hj : AnalyticAt ℂ (fun p : E × V ↦ fderiv ℂ law (p.1, (p.2, 0))) (a, 0) :=
    h.fderiv.comp (f := fun p : E × V ↦ (p.1, (p.2, (0 : V)))) hi
  exact (pre.analyticAt _).comp hj

private theorem fibreCurve_hasDerivAt [FiniteDimensional ℂ V] {b : B} {a : E} {law : E × (V × V) → V}
    (hlaw : ∀ x y, law (a, (x, y)) = C.localLaw (b, (x, y)))
    (hAn : AnalyticAt ℂ law (a, (0, 0))) (v : V) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun u : ℂ ↦ fibreCoordinate C b (u • v))
        (lawDerivative law (a, fibreCoordinate C b (t • v)) v) t := by
  let _ := FiniteDimensional.completeSpace ℂ V
  let φ := fibreCoordinate C b
  obtain ⟨U, hU, W, hW, hw⟩ := mem_nhds_prod_iff.mp (fibreLaw_eventually C b)
  have ht := smulVelocity_tendsto_zero v
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt φ 0 := (C.vertical_normalization b).continuousAt
    have ht := hc.tendsto
    rw [show φ 0 = 0 from fibreCoordinate_zero C b] at ht
    exact ht
  have hs : Tendsto (fun t : ℂ ↦ (a, (φ (t • v), (0 : V)))) (𝓝 0) (𝓝 (a, (0, 0))) :=
    tendsto_const_nhds.prodMk_nhds ((hφ.comp ht).prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually hU, hs.eventually hAn.eventually_analyticAt] with t ht₁ ha
  let u := t • v
  have hs₁ := hasFDerivAt_prodMk_right (𝕜 := ℂ) (φ u) (0 : V)
  have hs₂ := hasFDerivAt_prodMk_right (𝕜 := ℂ) a (φ u, (0 : V))
  have hslice : HasFDerivAt (fun z : V ↦ law (a, (φ u, z)))
      (lawDerivative law (a, φ u)) 0 :=
    ha.differentiableAt.hasFDerivAt.comp 0 (hs₂.comp 0 hs₁)
  have htranslate : HasFDerivAt (fun w : V ↦ w - u) (ContinuousLinearMap.id ℂ V) u :=
    (hasFDerivAt_id u).sub_const u
  have hφ0 : HasFDerivAt φ (ContinuousLinearMap.id ℂ V) (u - u) := by
    rw [sub_self]
    exact C.vertical_normalization b
  have hφshift : HasFDerivAt (fun w : V ↦ φ (w - u)) (ContinuousLinearMap.id ℂ V) u := by
    change HasFDerivAt (φ ∘ (fun w : V ↦ w - u)) (ContinuousLinearMap.id ℂ V) u
    have h := hφ0.comp (f := fun w : V ↦ w - u) u htranslate
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hφder : HasFDerivAt φ (lawDerivative law (a, φ u)) u := by
    have hi : HasFDerivAt (fun z : V ↦ law (a, (φ u, z))) (lawDerivative law (a, φ u))
        (φ (u - u)) := by
      rw [sub_self, show φ 0 = 0 from fibreCoordinate_zero C b]
      exact hslice
    have h := hi.comp (f := fun w : V ↦ φ (w - u)) u hφshift
    have heq : φ =ᶠ[𝓝 u] fun w ↦ law (a, (φ u, φ (w - u))) := by
      have htW : Tendsto (fun w : V ↦ w - u) (𝓝 u) (𝓝 0) := by
        simpa only [sub_self] using htranslate.continuousAt.tendsto
      filter_upwards [htW.eventually hW] with w hw'
      have hL := hw (show (u, w - u) ∈ U ×ˢ W from ⟨ht₁, hw'⟩)
      change φ (u + (w - u)) = C.localLaw (b, (φ u, φ (w - u))) at hL
      have he : u + (w - u) = w := by abel
      rw [he] at hL
      exact hL.trans (hlaw _ _).symm
    simpa only [ContinuousLinearMap.comp_id] using h.congr_of_eventuallyEq heq
  exact hφder.comp_hasDerivAt t (by simpa only [one_smul] using (hasDerivAt_id t).smul_const v)

private theorem jointCoordinate [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ, E) ω B] (b₀ : B) :
    let c := chartAt E b₀
    let a := c b₀
    let φ (p : E × V) := fibreCoordinate C (c.symm p.1) p.2
    AnalyticAt ℂ φ (a, 0) ∧
      ∀ᶠ p in 𝓝 (a, 0), (c.symm p.1, φ p) ∈ C.identityChart.source ∧
        C.identityChart (c.symm p.1, φ p) = incl (c.symm p.1) (exp (c.symm p.1) p.2) := by
  dsimp only
  let c := chartAt E b₀
  let a := c b₀
  let φ (p : E × V) := fibreCoordinate C (c.symm p.1) p.2
  let law (p : E × (V × V)) := C.localLaw (c.symm p.1, p.2)
  have hc : a ∈ c.target := c.map_source (mem_chart_source E b₀)
  have hca : c.symm a = b₀ := c.left_inv (mem_chart_source E b₀)
  have hcOn : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm c.target :=
    contMDiffOn_chart_symm
  have hLawAt (p : E) (hp : p ∈ c.target) : AnalyticAt ℂ law (p, (0, 0)) := by
    have hcAn := (hcOn p hp).contMDiffAt (c.open_target.mem_nhds hp)
    have hcd : ContMDiffAt 𝓘(ℂ, E × (V × V))
        (𝓘(ℂ, E).prod (𝓘(ℂ, V).prod 𝓘(ℂ, V))) ω
        (fun z : E × (V × V) ↦ (c.symm z.1, z.2)) (p, (0, 0)) := by
      let I := 𝓘(ℂ, E × (V × V))
      let fst : (E × (V × V)) →L[ℂ] E := ContinuousLinearMap.fst ℂ E (V × V)
      let snd : (E × (V × V)) →L[ℂ] (V × V) := ContinuousLinearMap.snd ℂ E (V × V)
      let left := (ContinuousLinearMap.fst ℂ V V).comp snd
      let right := (ContinuousLinearMap.snd ℂ V V).comp snd
      have hfst : ContMDiffAt I 𝓘(ℂ, E) ω fst (p, (0, 0)) :=
        fst.contDiff.contMDiff.contMDiffAt
      have hleft : ContMDiffAt I 𝓘(ℂ, V) ω left (p, (0, 0)) :=
        left.contDiff.contMDiff.contMDiffAt
      have hright : ContMDiffAt I 𝓘(ℂ, V) ω right (p, (0, 0)) :=
        right.contDiff.contMDiff.contMDiffAt
      exact (hcAn.comp (f := fst) (p, (0, 0)) hfst).prodMk (hleft.prodMk hright)
    exact ((C.localLaw_analytic (c.symm p)).comp
      (f := fun z : E × (V × V) ↦ (c.symm z.1, z.2)) (p, (0, 0)) hcd).contDiffAt.analyticAt
  have hLaw := hLawAt a hc
  have hcAn := (hcOn a hc).contMDiffAt (c.open_target.mem_nhds hc)
  let R (p : E) (v x : V) :=
    (c.symm p, x) ∈ C.identityChart.source ∧
      C.identityChart (c.symm p, x) = incl (c.symm p) (exp (c.symm p) v)
  have hD := lawDerivative_analytic hLaw
  have hdbl : ∀ᶠ q : E × V in 𝓝 (a, 0), ∀ v, R q.1 v q.2 →
      R q.1 (v + v) (law (q.1, (q.2, q.2))) := by
    have ht : Tendsto (fun q : E × V ↦ (c.symm q.1, (q.2, q.2))) (𝓝 (a, 0)) (𝓝 (b₀, (0, 0))) := by
      rw [← hca]
      have hp : Tendsto (Prod.fst : E × V → E) (𝓝 (a, 0)) (𝓝 a) :=
        continuous_fst.tendsto (a, (0 : V))
      have hv : Tendsto (Prod.snd : E × V → V) (𝓝 (a, 0)) (𝓝 0) :=
        continuous_snd.tendsto (a, (0 : V))
      exact (hcAn.continuousAt.tendsto.comp hp).prodMk_nhds (hv.prodMk_nhds hv)
    filter_upwards [ht.eventually (C.localLaw_eq b₀)] with q hq v hv
    obtain ⟨_, _, hs, x, y, hx, hy, hxy⟩ := hq
    have hx' := C.incl_injective _ (hx.symm.trans hv.2)
    have hy' := C.incl_injective _ (hy.symm.trans hv.2)
    refine ⟨hs, ?_⟩
    exact hxy.trans (by rw [hx', hy', map_add])
  apply RelativeExponentialGerm.analyticAt_of_flow_and_doubling (D := lawDerivative law) (law := law)
    (φ := φ) (R := R) hD hLaw
  · exact fun p ↦ fibreCoordinate_zero C (c.symm p)
  · filter_upwards [c.open_target.mem_nhds hc] with p hp
    exact fun v ↦ fibreCurve_hasDerivAt C (b := c.symm p) (a := p) (law := law) (fun _ _ ↦ rfl) (hLawAt p hp) v
  · intro p v
    have ht := smulVelocity_tendsto_zero v
    exact (ht.eventually (fibreInChart C (c.symm p))).mono fun t ht' ↦ fibreChart_eq C _ _ ht'
  · intro p v x hx
    exact (congrArg Prod.snd ((C.identityChart.left_inv hx.1).symm.trans
      (congrArg C.identityChart.symm hx.2))).symm
  · exact hdbl

private theorem basedCoordinate_derivative [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    {a : E} {φ : E × V → V} (hφ : AnalyticAt ℂ φ (a, 0))
    (hzero : ∀ x, φ (x, 0) = 0)
    (hvert : HasFDerivAt (fun v ↦ φ (a, v)) (ContinuousLinearMap.id ℂ V) 0) :
    HasFDerivAt (fun p : E × V ↦ (p.1, φ p)) (ContinuousLinearMap.id ℂ (E × V)) (a, 0) := by
  let d := fderiv ℂ φ (a, 0)
  have hd : HasFDerivAt φ d (a, 0) := hφ.differentiableAt.hasFDerivAt
  have hleft := hd.comp a (hasFDerivAt_prodMk_left (𝕜 := ℂ) a (0 : V))
  have hzero' : HasFDerivAt (fun x : E ↦ φ (x, 0)) (0 : E →L[ℂ] V) a :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : V) a).congr_of_eventuallyEq (Eventually.of_forall hzero)
  have hleft' := hleft.unique hzero'
  have hright := hd.comp (0 : V) (hasFDerivAt_prodMk_right (𝕜 := ℂ) a (0 : V))
  have hright' := hright.unique hvert
  have he : d = ContinuousLinearMap.snd ℂ E V := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, v⟩
    have hx := DFunLike.congr_fun hleft' x
    have hv := DFunLike.congr_fun hright' v
    change d (x, 0) = 0 at hx
    change d (0, v) = v at hv
    change d (x, v) = v
    have hsum : (x, v) = (x, 0) + ((0 : E), v) :=
      Prod.ext (add_zero x).symm (zero_add v).symm
    rw [hsum, map_add, hx, hv, zero_add]
  have hfst : HasFDerivAt (Prod.fst : E × V → E) (ContinuousLinearMap.fst ℂ E V) (a, 0) :=
    hasFDerivAt_fst
  have h := hfst.prodMk hd
  have hid : (ContinuousLinearMap.fst ℂ E V).prod (ContinuousLinearMap.snd ℂ E V) =
      ContinuousLinearMap.id ℂ (E × V) := ContinuousLinearMap.ext fun _ ↦ rfl
  rw [he, hid] at h
  exact h

/-- The normalized fibre exponential in relative analytic Lie coordinates has
a holomorphic inverse chart along the zero section.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005), §7.1;
Corvaja–Noguchi–Zannier, arXiv:2005.06349v1, §4.2, Eq. (4.6). -/
theorem hasExponentialChart_of_normalization [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ, E) ω B] : HasExponentialChart C := by
  let _ := C.charts
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := FiniteDimensional.completeSpace ℂ V
  apply hasExponentialChart_of_localCharts C
  intro b
  let c := chartAt E b
  let a := c b
  let φ (p : E × V) := fibreCoordinate C (c.symm p.1) p.2
  obtain ⟨hφ, hR⟩ := jointCoordinate C b
  have hc : b ∈ c.source := mem_chart_source E b
  have hc' : c.symm a = b := c.left_inv hc
  let k := c.prod (OpenPartialHomeomorph.refl V)
  let f (p : E × V) := (p.1, φ p)
  have hfa : f (a, 0) = (a, 0) := Prod.ext rfl (fibreCoordinate_zero C _)
  have hf : AnalyticAt ℂ f (a, 0) := analyticAt_fst.prod hφ
  have hvert : HasFDerivAt (fun v ↦ φ (a, v)) (ContinuousLinearMap.id ℂ V) 0 := by
    change HasFDerivAt (fun v ↦ fibreCoordinate C (c.symm a) v) (ContinuousLinearMap.id ℂ V) 0
    rw [hc']
    exact C.vertical_normalization b
  have hf' : HasFDerivAt f
      (ContinuousLinearEquiv.refl ℂ (E × V) : (E × V) →L[ℂ] (E × V)) (a, 0) :=
    basedCoordinate_derivative hφ (fun x ↦ fibreCoordinate_zero C (c.symm x)) hvert
  have hfInv : ∀ᶠ x in 𝓝 (a, (0 : V)), (fderiv ℂ f x).IsInvertible := by
    have hi : (fderiv ℂ f (a, 0)).IsInvertible := by
      rw [hf'.fderiv]
      exact ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩
    exact hf.fderiv.continuousAt.eventually hi.eventually_nhds
  obtain ⟨U, hU, hUo, hUa⟩ := _root_.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hfInv.and hR))
  have hfcd : ContDiffAt ℂ ω f (a, 0) := hf.contDiffAt
  let e₀ := hfcd.toOpenPartialHomeomorph f hf' (by simp)
  let e := e₀.restrOpen U hUo
  have he : (e : (E × V) → E × V) = f := rfl
  have heAn : ContMDiffOn 𝓘(ℂ, E × V) 𝓘(ℂ, E × V) ω e e.source := by
    intro p hp
    exact (hU hp.2).1.contDiffAt.contMDiffAt.contMDiffWithinAt
  have heInvAn : ContMDiffOn 𝓘(ℂ, E × V) 𝓘(ℂ, E × V) ω e.symm e.target := by
    intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply ContDiffAt.contMDiffAt
    · obtain ⟨L, hL⟩ := (hU (e.map_target hp).2).2.1
      apply e.contDiffAt_symm hp (f₀' := L)
      · rw [he, hL]
        exact (hU (e.map_target hp).2).1.differentiableAt.hasFDerivAt
      · exact (hU (e.map_target hp).2).1.contDiffAt
  let j := (k.trans e).trans k.symm
  let F := j.trans C.identityChart
  have hz : (b, (0 : V)) ∈ j.source := by
    refine ⟨⟨⟨hc, mem_univ _⟩, hfcd.mem_toOpenPartialHomeomorph_source hf' (by simp), hUa⟩, ?_⟩
    change f (a, 0) ∈ k.target
    rw [hfa]
    exact ⟨c.map_source hc, mem_univ _⟩
  have hJz : j (b, 0) = (b, 0) := by
    change (c.symm (f (a, 0)).1, (f (a, 0)).2) = (b, 0)
    rw [hfa, hc']
  have hkAn : ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, E × V) ω k k.source := by
    intro p hp
    have hC : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω c c.source := contMDiffOn_chart
    have hC' := (hC p.1 hp.1).contMDiffAt (c.open_source.mem_nhds hp.1)
    have hfst : ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, E) ω Prod.fst p :=
      contMDiff_fst.contMDiffAt
    have hsnd : ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, V) ω Prod.snd p :=
      contMDiff_snd.contMDiffAt
    exact ((hC'.comp (f := Prod.fst) p hfst).prodMk_space hsnd).contMDiffWithinAt
  have hkInvAn : ContMDiffOn 𝓘(ℂ, E × V) (𝓘(ℂ, E).prod 𝓘(ℂ, V)) ω k.symm k.target := by
    intro p hp
    have hC : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm c.target := contMDiffOn_chart_symm
    have hC' := (hC p.1 hp.1).contMDiffAt (c.open_target.mem_nhds hp.1)
    have hfst : ContMDiffAt 𝓘(ℂ, E × V) 𝓘(ℂ, E) ω Prod.fst p :=
      (ContinuousLinearMap.fst ℂ E V).contDiff.contMDiff.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℂ, E × V) 𝓘(ℂ, V) ω Prod.snd p :=
      (ContinuousLinearMap.snd ℂ E V).contDiff.contMDiff.contMDiffAt
    exact ((hC'.comp (f := Prod.fst) p hfst).prodMk hsnd).contMDiffWithinAt
  have hzero : j (b, 0) ∈ C.identityChart.source := by
    rw [hJz]
    exact C.zero_mem b
  refine ⟨F, ⟨hz, hzero⟩, ?_, ?_, ?_⟩
  · intro p hp
    have hpU : k p ∈ U := hp.1.1.2.2
    have hb' : c.symm (c p.1) = p.1 := c.left_inv hp.1.1.1.1
    have hRel := (hU hpU).2.2.2
    change C.identityChart (c.symm (c p.1), φ (k p)) = incl (c.symm (c p.1))
      (exp (c.symm (c p.1)) p.2) at hRel
    change C.identityChart (c.symm (c p.1), φ (k p)) = incl p.1 (exp p.1 p.2)
    exact hRel.trans (by rw [hb'])
  · intro p hp
    have hK := (hkAn p hp.1.1.1).contMDiffAt (k.open_source.mem_nhds hp.1.1.1)
    have hE := (heAn (k p) hp.1.1.2).contMDiffAt (e.open_source.mem_nhds hp.1.1.2)
    have hKs := (hkInvAn (e (k p)) hp.1.2).contMDiffAt (k.open_target.mem_nhds hp.1.2)
    have hC := (C.chart_analytic (j p) hp.2).contMDiffAt (C.identityChart.open_source.mem_nhds hp.2)
    have hEk := hE.comp (f := k) p hK
    have hJ : ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, V)) (𝓘(ℂ, E).prod 𝓘(ℂ, V)) ω j p :=
      hKs.comp (f := e ∘ k) p hEk
    exact (hC.comp (f := j) p hJ).contMDiffWithinAt
  · intro p hp
    have hC := (C.chart_symm_analytic p hp.1).contMDiffAt
      (C.identityChart.open_target.mem_nhds hp.1)
    have hK := (hkAn (C.identityChart.symm p) hp.2.1).contMDiffAt
      (k.open_source.mem_nhds hp.2.1)
    have hE := (heInvAn (k (C.identityChart.symm p)) hp.2.2.1).contMDiffAt
      (e.open_target.mem_nhds hp.2.2.1)
    have hKs := (hkInvAn (e.symm (k (C.identityChart.symm p))) hp.2.2.2).contMDiffAt
      (k.open_target.mem_nhds hp.2.2.2)
    have hKC := hK.comp (f := C.identityChart.symm) p hC
    have hEKC := hE.comp (f := k ∘ C.identityChart.symm) p hKC
    exact (hKs.comp (f := e.symm ∘ (k ∘ C.identityChart.symm)) p hEKC).contMDiffWithinAt

#print axioms hasExponentialChart_of_normalization

end HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts
