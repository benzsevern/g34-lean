module

public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpace
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-! # Holomorphic pullbacks along local analytic isomorphisms

The carrier has the subtype topology from the product. Over each inverse branch of the base map,
the source projection identifies an open subset of the pullback with an open subset of the source.
-/

noncomputable section

open Set Topology Manifold
open scoped ContDiff

namespace HodgeLean.Foundations.Analytic.HolomorphicPullback

variable {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]

/-- Compatible pairs with the topology induced by the product. -/
abbrev Pairs (f : X → Y) (q : B → Y) := {p : X × B // f p.1 = q p.2}

/-- Projection from the pullback to the smooth source. -/
def sourceProjection {f : X → Y} {q : B → Y} (p : Pairs f q) : X := p.val.1

/-- Projection from the pullback to the period domain. -/
def periodProjection {f : X → Y} {q : B → Y} (p : Pairs f q) : B := p.val.2

/-- Local analytic isomorphism data on the exact map that is to be pulled back.
Source: G34 v1.5, §2.1 and proof of Theorem 6.2 (checked against source). -/
structure HasAnalyticLocalInverses (S : an_ReducedSpace B) (T : an_ReducedSpace Y)
    (q : B → Y) : Prop where
  forward : an_IsHom S T q
  localInverse : ∀ b, ∃ e : OpenPartialHomeomorph B Y,
    b ∈ e.source ∧ EqOn q e e.source ∧
      an_IsHom (anrem_openSpace T e.open_target) S (fun y : e.target ↦ e.symm y)

variable {f : X → Y} {q : B → Y}

omit [TopologicalSpace Y] in
private theorem continuous_sourceProjection : Continuous (sourceProjection (f := f) (q := q)) :=
  continuous_fst.comp continuous_subtype_val

omit [TopologicalSpace Y] in
private theorem continuous_periodProjection : Continuous (periodProjection (f := f) (q := q)) :=
  continuous_snd.comp continuous_subtype_val

omit [TopologicalSpace X] in
private theorem inverse_eq_period (e : OpenPartialHomeomorph B Y) (he : EqOn q e e.source)
    (p : Pairs f q) (hp : periodProjection p ∈ e.source) :
    e.symm (f (sourceProjection p)) = periodProjection p := by
  rw [show f (sourceProjection p) = q (periodProjection p) from p.property, he hp]
  exact e.left_inv hp

private def sourceSheet (hf : Continuous f) (e : OpenPartialHomeomorph B Y)
    (he : EqOn q e e.source) (p : Pairs f q) : OpenPartialHomeomorph (Pairs f q) X := by
  classical
  -- Only points in the target of the partial homeomorphism use this inverse.
  let lift (x : X) (hx : f x ∈ e.target) : Pairs f q :=
    ⟨(x, e.symm (f x)), by rw [he (e.map_target hx), e.right_inv hx]⟩
  refine
    { toFun := sourceProjection
      invFun := fun x ↦ if hx : f x ∈ e.target then lift x hx else p
      source := periodProjection ⁻¹' e.source
      target := f ⁻¹' e.target
      map_source' := fun z hz ↦ ?_
      map_target' := fun x hx ↦ ?_
      left_inv' := fun z hz ↦ ?_
      right_inv' := fun x hx ↦ ?_
      open_source := e.open_source.preimage continuous_periodProjection
      open_target := e.open_target.preimage hf
      continuousOn_toFun := continuous_sourceProjection.continuousOn
      continuousOn_invFun := ?_ }
  · change f (sourceProjection z) ∈ e.target
    rw [show f (sourceProjection z) = q (periodProjection z) from z.property, he hz]
    exact e.map_source hz
  · change periodProjection (if h : f x ∈ e.target then lift x h else p) ∈ e.source
    rw [dite_eq_left (show f x ∈ e.target from hx)]
    exact e.map_target hx
  · have hz' : f (sourceProjection z) ∈ e.target := by
      rw [show f (sourceProjection z) = q (periodProjection z) from z.property, he hz]
      exact e.map_source hz
    rw [dite_eq_left hz']
    exact Subtype.ext (Prod.ext rfl (inverse_eq_period e he z hz))
  · rw [dite_eq_left (show f x ∈ e.target from hx)]
    rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    let u : (f ⁻¹' e.target) → e.target := fun x ↦ ⟨f x, x.property⟩
    have hu : Continuous u := (hf.comp continuous_subtype_val).subtype_mk _
    have hInv : Continuous (fun x : e.target ↦ e.symm x) :=
      continuousOn_iff_continuous_domRestrict.1 e.continuousOn_invFun
    have hLift : Continuous (fun x : f ⁻¹' e.target ↦ lift x x.property) :=
      (continuous_subtype_val.prodMk (hInv.comp hu)).subtype_mk _
    convert hLift using 1
    funext x
    exact dite_eq_left x.property

section Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space X] [SecondCountableTopology X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space B] [SecondCountableTopology B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ω B]

/-- The analytic pullback is a complex manifold modelled on the source. Its source projection is a
local homeomorphism, hence continuous, and its period projection is holomorphic. Consumer: G34 P-b
W5, `exists_resolvedHilbertWords_aux`, upstream of
`HodgeLean.Foundations.Program.G34Native.g34_hCycleLocallyConstant_of_pd`. Source: G34 v1.5, proof
of Lemma 6.1 and proof of Theorem 6.2 (checked against source), Lemma 6.1 step 3. -/
theorem exists_pullbackManifold (T : an_ReducedSpace Y)
    (hf : an_IsHom (an_manifoldSpace E X) T f)
    (hq : HasAnalyticLocalInverses (an_manifoldSpace F B) T q) :
    ∃ charts : ChartedSpace E (Pairs f q),
      letI := charts
      IsManifold 𝓘(ℂ, E) ω (Pairs f q) ∧
        IsLocalHomeomorph (sourceProjection (f := f) (q := q)) ∧
        ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω (periodProjection (f := f) (q := q)) := by
  choose e he heq hInv using hq.localInverse
  let sheet (p : Pairs f q) := sourceSheet hf.1 (e (periodProjection p))
    (heq (periodProjection p)) p
  let chart (p : Pairs f q) := (sheet p).trans (chartAt E (sourceProjection p))
  have hchart (p : Pairs f q) : p ∈ (chart p).source :=
    ⟨he (periodProjection p), mem_chart_source E (sourceProjection p)⟩
  have hback (p : Pairs f q) {z : E} (hz : z ∈ (chart p).target) :
      sourceProjection ((chart p).symm z) = (chartAt E (sourceProjection p)).symm z :=
    (sheet p).right_inv hz.2
  let charts : ChartedSpace E (Pairs f q) :=
    { atlas := range chart
      chartAt := chart
      mem_chart_source := hchart
      chart_mem_atlas := fun p ↦ ⟨p, rfl⟩ }
  have : IsManifold 𝓘(ℂ, E) ω (Pairs f q) := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨p, rfl⟩ ⟨r, rfl⟩
    let c := chartAt E (sourceProjection p)
    let d := chartAt E (sourceProjection r)
    have ht := (contDiffGroupoid ω 𝓘(ℂ, E)).compatible
      (chart_mem_atlas E (sourceProjection p)) (chart_mem_atlas E (sourceProjection r))
    have ht' : ContDiffOn ℂ ω (d ∘ c.symm) (c.symm.trans d).source :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_contDiffGroupoid ht)
    simp only [mfld_simps]
    refine ht'.congr_mono (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · change d (sourceProjection ((chart p).symm z)) = d (c.symm z)
      rw [hback p hz.1]
    · refine ⟨hz.1.1, ?_⟩
      change c.symm z ∈ d.source
      rw [← hback p hz.1]
      exact hz.2.2
  refine ⟨charts, inferInstance, fun p ↦ ⟨sheet p, he (periodProjection p), rfl⟩, ?_⟩
  have hSource : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (sourceProjection (f := f) (q := q)) := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨continuous_sourceProjection.continuousAt, ?_⟩
    simp only [mfld_simps]
    have hId : ContDiffAt ℂ ω (id : E → E) (chart p p) := contDiffAt_id
    refine (hId.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(chart p).open_target.mem_nhds ((chart p).map_source (hchart p))]
      with z hz
    change chartAt E (sourceProjection p) (sourceProjection ((chart p).symm z)) = z
    rw [hback p hz]
    exact (chartAt E (sourceProjection p)).right_inv hz.1
  have : SecondCountableTopology (X × B) := inferInstance
  have hEmbedding : IsEmbedding (Subtype.val : Pairs f q → X × B) := .subtypeVal
  have : SecondCountableTopology (Pairs f q) := hEmbedding.secondCountableTopology
  apply (an_manifold_isHom_iff (periodProjection (f := f) (q := q))).1
  let S := an_manifoldSpace E (Pairs f q)
  let R := an_manifoldSpace F B
  have hMap : an_IsHom S T (f ∘ sourceProjection) :=
    anrem_isHom_comp S (an_manifoldSpace E X) T
      ((an_manifold_isHom_iff _).2 hSource) hf
  refine ⟨continuous_periodProjection, fun V hV g hg x i hi ↦ ?_⟩
  let b := periodProjection x.val
  let U : Set (Pairs f q) := periodProjection ⁻¹' (e b).source
  have hU : IsOpen U := (e b).open_source.preimage continuous_periodProjection
  have hmaps : MapsTo (f ∘ sourceProjection) U (e b).target := by
    intro y hy
    change f (sourceProjection y) ∈ (e b).target
    rw [show f (sourceProjection y) = q (periodProjection y) from y.property, heq b hy]
    exact (e b).map_source hy
  let branch : U → B := fun y ↦ (e b).symm (f (sourceProjection y.val))
  have hbranch : an_IsHom (anrem_openSpace S hU) R branch :=
    anrem_isHom_comp (anrem_openSpace S hU) (anrem_openSpace T (e b).open_target) R
      (f := hmaps.restrict (f ∘ sourceProjection) U (e b).target)
      (g := fun y : (e b).target ↦ (e b).symm y)
      (anrem_isHom_openSpace S T hMap hU (e b).open_target hmaps) (hInv b)
  have hval (y : U) : branch y = periodProjection y.val :=
    inverse_eq_period (e b) (heq b) y.val y.property
  let xU : U := ⟨x.val, he b⟩
  have hxV : branch xU ∈ V := by rw [hval xU]; exact x.property
  obtain ⟨N, hN, hxN, G, hG, hEq⟩ := hbranch.2 V hV g hg ⟨xU, hxV⟩ i hi
  refine ⟨Subtype.val '' N, hU.isOpenMap_subtype_val N hN, ⟨xU, hxN, rfl⟩, G, hG, ?_⟩
  rintro y ⟨⟨z, hz, hzy⟩, hyd⟩
  have hzV : branch z ∈ V := by rw [hval z, hzy]; exact y.property
  have hzd : z.val ∈ (S.atlas.chart i).dom := by rw [hzy]; exact hyd
  have hzEq := hEq ⟨z, hzV⟩ ⟨hz, hzd⟩
  change g ⟨branch z, hzV⟩ = G ((S.atlas.chart i).toFun z.val) at hzEq
  have hyEq : (⟨branch z, hzV⟩ : V) = ⟨periodProjection y.val, y.property⟩ :=
    Subtype.ext ((hval z).trans (congrArg periodProjection hzy))
  rw [hyEq, hzy] at hzEq
  exact hzEq

end Manifold

/-- The period projection is proper by base change over a Hausdorff base.
Consumer: G34 P-b W5, `exists_resolvedHilbertWords_aux`.
Source: G34 v1.5, proof of Lemma 6.1 (checked against source); Mathlib at fc4f59e,
`Topology/Maps/Proper/Basic.lean`, composition, products and closed restrictions. -/
theorem periodProjection_isProperMap [T2Space Y] (hf : IsProperMap f) (hq : Continuous q) :
    IsProperMap (periodProjection (f := f) (q := q)) := by
  have hClosed : IsClosed {p : X × B | f p.1 = q p.2} :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hq.comp continuous_snd)
  have hProper : IsProperMap (Prod.map f (id : B → B)) := hf.prodMap isProperMap_id
  have hEq : (fun b ↦ (q b, b)) ∘ periodProjection (f := f) (q := q) =
      fun p : Pairs f q ↦ Prod.map f id p.val :=
    funext fun p ↦ Prod.ext p.property.symm rfl
  exact isProperMap_of_comp_of_inj continuous_periodProjection (hq.prodMk continuous_id)
    (hEq.symm ▸ hProper.restrict hClosed) (fun _ _ h ↦ congrArg Prod.snd h)

#print axioms exists_pullbackManifold
#print axioms periodProjection_isProperMap

end HodgeLean.Foundations.Analytic.HolomorphicPullback
