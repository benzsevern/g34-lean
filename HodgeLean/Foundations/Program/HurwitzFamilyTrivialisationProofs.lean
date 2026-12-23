module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyAtlas
import HodgeLean.Foundations.Program.RelativeFrameAssemblyProofs
import HodgeLean.Foundations.Program.RelativeFrameCovering
import HodgeLean.Foundations.Program.RelativeFrameFamilyCovering
import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
import HodgeLean.Foundations.Library.Topology.DiscCoverExtension
import Mathlib.Data.Set.UnionLift
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UnitInterval

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Filter
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyTrivialisationProofs

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-! ### i.2b-1: the covering trivialisation over the outer region -/

theorem exists_base_ball_aux [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (β c) δ ⊆ Set.range β ∧
      ∀ u ∈ Metric.ball (β c) δ, ∀ j, ‖p u j - p (β c) j‖ < ρ / 2 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.isOpen_iff.1 hβ.isOpen_range (β c) ⟨c, rfl⟩
  have hcont : ContinuousAt p (β c) := (A.branch_analytic (β c) ⟨c, rfl⟩).continuousAt
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 hcont (ρ / 2) (half_pos hρ)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (Metric.ball_subset_ball (min_le_left _ _)).trans h₁,
    fun u hu j ↦ ?_⟩
  have hd : dist (p u) (p (β c)) < ρ / 2 :=
    h₂ (lt_of_lt_of_le (Metric.mem_ball.1 hu) (min_le_right _ _))
  calc ‖p u j - p (β c) j‖ = ‖(p u - p (β c)) j‖ := rfl
    _ ≤ ‖p u - p (β c)‖ := norm_le_pi_norm (p u - p (β c)) j
    _ < ρ / 2 := by rwa [← dist_eq_norm]

theorem exists_ball_contraction_aux [TopologicalSpace B] (hβ : Topology.IsOpenEmbedding β)
    (c : B) {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball (β c) δ ⊆ Set.range β) :
    IsOpen (β ⁻¹' Metric.ball (β c) δ) ∧ c ∈ β ⁻¹' Metric.ball (β c) δ ∧
      IsPreconnected (β ⁻¹' Metric.ball (β c) δ) ∧
      ∃ K : ContinuousMap (↥(β ⁻¹' Metric.ball (β c) δ) × unitInterval)
          ↥(β ⁻¹' Metric.ball (β c) δ),
        (∀ v, K (v, 0) = v) ∧ ∀ v, (K (v, 1)).val = c := by
  have hrange : ∀ y : Metric.ball (β c) δ, ∃ b, β b = y.val := fun y ↦ hball y.2
  let g : Metric.ball (β c) δ → B := fun y ↦ Classical.choose (hrange y)
  have hgβ : ∀ y, β (g y) = y.val := fun y ↦ Classical.choose_spec (hrange y)
  have hg : Continuous g := by
    rw [hβ.isInducing.continuous_iff]
    have hfun : β ∘ g = Subtype.val := funext hgβ
    rw [hfun]
    exact continuous_subtype_val
  refine ⟨Metric.isOpen_ball.preimage hβ.continuous, Metric.mem_ball_self hδ, ?_, ?_⟩
  · have hU : β ⁻¹' Metric.ball (β c) δ = Set.range g := by
      ext v
      constructor
      · intro hv
        exact ⟨⟨β v, hv⟩, hβ.injective (hgβ _)⟩
      · rintro ⟨y, rfl⟩
        show β (g y) ∈ Metric.ball (β c) δ
        rw [hgβ]
        exact y.2
    rw [hU]
    haveI : PreconnectedSpace (Metric.ball (β c) δ) :=
      Subtype.preconnectedSpace (convex_ball (β c) δ).isPreconnected
    exact isPreconnected_range hg
  · have hmem : ∀ q : ↥(β ⁻¹' Metric.ball (β c) δ) × unitInterval,
        (1 - (q.2 : ℝ)) • β q.1.val + (q.2 : ℝ) • β c ∈ Metric.ball (β c) δ := fun q ↦
      convex_ball (β c) δ q.1.2 (Metric.mem_ball_self hδ) (unitInterval.one_minus_nonneg q.2)
        q.2.2.1 (sub_add_cancel 1 _)
    have hpt : Continuous fun q : ↥(β ⁻¹' Metric.ball (β c) δ) × unitInterval ↦
        (⟨(1 - (q.2 : ℝ)) • β q.1.val + (q.2 : ℝ) • β c, hmem q⟩ : Metric.ball (β c) δ) := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (hβ.continuous.comp (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
    have hKmem : ∀ q : ↥(β ⁻¹' Metric.ball (β c) δ) × unitInterval,
        g ⟨(1 - (q.2 : ℝ)) • β q.1.val + (q.2 : ℝ) • β c, hmem q⟩ ∈
          β ⁻¹' Metric.ball (β c) δ := by
      intro q
      show β (g _) ∈ Metric.ball (β c) δ
      rw [hgβ]
      exact hmem q
    refine ⟨⟨fun q ↦ ⟨g ⟨(1 - (q.2 : ℝ)) • β q.1.val + (q.2 : ℝ) • β c, hmem q⟩, hKmem q⟩,
      (hg.comp hpt).subtype_mk _⟩, fun v ↦ ?_, fun v ↦ ?_⟩
    · apply Subtype.ext
      apply hβ.injective
      show β (g _) = β v.val
      rw [hgβ]
      simp
    · apply hβ.injective
      show β (g _) = β c
      rw [hgβ]
      simp

private theorem triangular_local_chart [FiniteDimensional ℂ E]
    {g : E × ℂ → ℂ} {a : E × ℂ} (hg : ContDiffAt ℂ ω g a)
    (hd : deriv (fun z ↦ g (a.1, z)) a.2 ≠ 0) :
    ∃ L : OpenPartialHomeomorph (E × ℂ) (E × ℂ), a ∈ L.source ∧
      ∀ q, L q = (q.1, g q) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let D := fderiv ℂ g a
  have hD : HasFDerivAt g D a := (hg.differentiableAt (by simp)).hasFDerivAt
  have hv : D (0, 1) = deriv (fun z ↦ g (a.1, z)) a.2 := by
    have hi : HasDerivAt (fun z : ℂ ↦ (a.1, z)) (0, 1) a.2 :=
      (hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id a.2)
    exact (hD.comp_hasDerivAt a.2 hi).deriv.symm
  have hv₀ : D (0, 1) ≠ 0 := hv.symm ▸ hd
  have hsplit (q : E × ℂ) : D q = D (q.1, 0) + q.2 * D (0, 1) := by
    calc
      D q = D ((q.1, 0) + q.2 • ((0, 1) : E × ℂ)) := by simp
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  let T := (ContinuousLinearMap.fst ℂ E ℂ).prod D
  have hT_apply (q : E × ℂ) : T q = (q.1, D q) := by
    simp only [T, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst']
  have hT : Function.Bijective T := by
    constructor
    · intro q q' he
      rw [hT_apply q, hT_apply q'] at he
      have h₁ := congrArg (Prod.fst : E × ℂ → E) he
      have h₂ : D q = D q' := congrArg (Prod.snd : E × ℂ → ℂ) he
      rw [hsplit q, hsplit q', h₁] at h₂
      exact Prod.ext h₁ (mul_right_cancel₀ hv₀ (add_left_cancel h₂))
    · rintro ⟨u, v⟩
      refine ⟨(u, (v - D (u, 0)) / D (0, 1)), ?_⟩
      rw [hT_apply]
      refine Prod.ext rfl ?_
      change D (u, (v - D (u, 0)) / D (0, 1)) = v
      rw [hsplit, div_mul_cancel₀ _ hv₀]
      exact add_sub_cancel _ _
  let Tₑ : (E × ℂ) ≃L[ℂ] (E × ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (T : (E × ℂ) →ₗ[ℂ] (E × ℂ)) hT)
  have hF : HasFDerivAt (fun q ↦ (q.1, g q)) (Tₑ : (E × ℂ) →L[ℂ] (E × ℂ)) a :=
    (ContinuousLinearMap.fst ℂ E ℂ).hasFDerivAt.prodMk hD
  have hS := (contDiff_fst.contDiffAt.prodMk hg).hasStrictFDerivAt hF (by simp)
  exact ⟨hS.toOpenPartialHomeomorph _, hS.mem_toOpenPartialHomeomorph_source, fun _ ↦ rfl⟩

private theorem local_projection_chart [FiniteDimensional ℂ E] [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (x : X) (hx : σ x ∉ Set.range (fun j ↦ (p (β (π x)) j : OnePoint ℂ))) :
    ∃ L : OpenPartialHomeomorph X (B × OnePoint ℂ), x ∈ L.source ∧
      Set.EqOn (fun y ↦ (π y, σ y)) L L.source := by
  letI := A.chart
  letI := A.manifold
  let φ := chartAt (E × ℂ) x
  let ψ := chartAt ℂ (σ x)
  have hxφ : x ∈ φ.source := mem_chart_source _ _
  have hσψ : σ x ∈ ψ.source := mem_chart_source _ _
  let a := φ x
  let g : E × ℂ → ℂ := ψ ∘ σ ∘ φ.symm
  have hg : ContDiffAt ℂ ω g a := by
    have h := (contMDiffAt_iff_of_mem_source (I := 𝓘(ℂ, E × ℂ))
      (I' := 𝓘(ℂ, ℂ)) hxφ hσψ).mp (A.sphere_holomorphic x)
    simpa only [extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
      Set.range_id, Function.comp_id, Function.id_comp, id_eq] using h.2
  have ha : a ∈ φ.target := φ.map_source hxφ
  have ha₁ : a.1 = β (π x) := A.fibred φ (chart_mem_atlas _ _) x hxφ
  let i : ℂ → E × ℂ := fun z ↦ (a.1, z)
  let b := π x
  let u : C b := (e b).symm ⟨x, rfl⟩
  have hu : (e b u).val = x := congrArg Subtype.val ((e b).apply_symm_apply ⟨x, rfl⟩)
  have hfu : f b u ∉ Set.range (fun j ↦ (p (β b) j : OnePoint ℂ)) := by
    rwa [← A.sphere_fibre b u, hu]
  obtain ⟨s, hs, hsf⟩ := A.unramified b u hfu
  have hπ (q : E × ℂ) (hq : q ∈ φ.target) : β (π (φ.symm q)) = q.1 :=
    (A.fibred φ (chart_mem_atlas _ _) _ (φ.map_target hq)).symm.trans
      (congrArg Prod.fst (φ.right_inv hq))
  let O : Set ℂ := i ⁻¹' φ.target
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hO : IsOpen O := φ.open_target.preimage hi
  have haO : a.2 ∈ O := ha
  let lift : O → C b := fun z ↦
    (e b).symm ⟨φ.symm (i z.val), hβ.injective ((hπ _ z.2).trans ha₁)⟩
  have hlift : Continuous lift :=
    (e b).symm.continuous.comp
      ((φ.continuousOn_symm.comp_continuous
        (hi.comp continuous_subtype_val) (fun z ↦ z.2)).subtype_mk _)
  have hla : lift ⟨a.2, haO⟩ = u := by
    exact congrArg (e b).symm (Subtype.ext (φ.left_inv hxφ))
  let N : Set ℂ := Subtype.val '' (lift ⁻¹' (s ∩ f b ⁻¹' ψ.source))
  have hN : N ∈ 𝓝 a.2 := by
    change Subtype.val '' _ ∈ 𝓝 ((⟨a.2, haO⟩ : O).val)
    rw [← (hO.isOpenMap_subtype_val).map_nhds_eq continuous_subtype_val.continuousAt]
    apply Filter.image_mem_map
    have hmem : f b u ∈ ψ.source := by rw [← A.sphere_fibre, hu]; exact hσψ
    exact hlift.continuousAt.preimage_mem_nhds
      (hla ▸ inter_mem hs ((A.cover_continuous b).continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds hmem)))
  have hginj : Set.InjOn (g ∘ i) N := by
    rintro z ⟨v, hv, rfl⟩ z' ⟨v', hv', rfl⟩ he
    have hlift_val (w : O) : (e b (lift w)).val = φ.symm (i w.val) := by
      have h := (e b).apply_symm_apply
        ⟨φ.symm (i w.val), hβ.injective ((hπ _ w.2).trans ha₁)⟩
      exact congrArg Subtype.val h
    have heq (v : O) : f b (lift v) = σ (φ.symm (i v.val)) := by
      rw [← A.sphere_fibre]
      exact congrArg σ (hlift_val v)
    have hfv : f b (lift v) = f b (lift v') := by
      have hvψ : f b (lift v) ∈ ψ.source := hv.2
      have hv'ψ : f b (lift v') ∈ ψ.source := hv'.2
      apply ψ.injOn hvψ hv'ψ
      simpa only [heq, Function.comp_apply, g] using he
    have hvl := hsf hv.1 hv'.1 hfv
    have hinv : φ.symm (i v.val) = φ.symm (i v'.val) :=
      calc
        φ.symm (i v.val) = (e b (lift v)).val := (hlift_val v).symm
        _ = (e b (lift v')).val := congrArg (fun u ↦ (e b u).val) hvl
        _ = φ.symm (i v'.val) := hlift_val v'
    have hi_eq := φ.symm.injOn v.2 v'.2 hinv
    exact congrArg (Prod.snd : E × ℂ → ℂ) hi_eq
  have han : AnalyticAt ℂ (g ∘ i) a.2 :=
    (hg.comp a.2 (contDiff_const.prodMk contDiff_id).contDiffAt).analyticAt
  obtain ⟨L, haL, hL⟩ := triangular_local_chart hg (rf8_deriv_ne_zero_of_injOn hN han hginj)
  letI : Nonempty B := ⟨b⟩
  let βchart := hβ.toOpenPartialHomeomorph β
  let F := φ.trans (L.trans (βchart.symm.prod ψ.symm))
  have hbtarget : β b ∈ βchart.target := by
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨b, rfl⟩
  have hxF : x ∈ F.source := ⟨hxφ, haL, by
    change L (φ x) ∈ (βchart.symm.prod ψ.symm).source
    rw [hL]
    refine ⟨ha₁.symm ▸ hbtarget, ?_⟩
    change ψ (σ (φ.symm (φ x))) ∈ ψ.target
    rw [φ.left_inv hxφ]
    exact ψ.map_source hσψ⟩
  let F' := F.restr (σ ⁻¹' ψ.source)
  have hr : IsOpen (σ ⁻¹' ψ.source) := ψ.open_source.preimage A.sphere_holomorphic.continuous
  refine ⟨F', ⟨hxF, hr.interior_eq.symm ▸ hσψ⟩, fun y hy ↦ ?_⟩
  have hyφ : y ∈ φ.source := hy.1.1
  have hyσ := interior_subset hy.2
  change (π y, σ y) = (βchart.symm (L (φ y)).1, ψ.symm (L (φ y)).2)
  rw [hL, A.fibred φ (chart_mem_atlas _ _) y hyφ]
  change (π y, σ y) = (βchart.symm (β (π y)), ψ.symm (ψ (σ (φ.symm (φ y)))))
  rw [φ.left_inv hyφ, ψ.left_inv hyσ, hβ.toOpenPartialHomeomorph_left_inv]

theorem outer_isLocalHomeomorph_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ) {V : Set B}
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    IsLocalHomeomorph (fun x : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥V), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ // ∀ (j : Fin r) (z : ℂ),
        w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}))) := by
  let S : Set (OnePoint ℂ) := {w | ∀ (j : Fin r) (z : ℂ),
    w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}
  let T := V ×ˢ S
  let q : X → B × OnePoint ℂ := fun x ↦ (π x, σ x)
  change IsLocalHomeomorph (Homeomorph.Set.prod V S ∘ T.restrictPreimage q)
  apply (Homeomorph.Set.prod V S).isLocalHomeomorph.comp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  have hreg : σ x.val ∉ Set.range (fun j ↦ (p (β (π x.val)) j : OnePoint ℂ)) := by
    rintro ⟨j, hj⟩
    have hx := x.property.2 j _ hj.symm
    rw [dist_eq_norm] at hx
    exact (not_lt_of_ge hx.le) (hsmall _ x.property.1 j)
  obtain ⟨L, hxL, hL⟩ := local_projection_chart A hβ x.val hreg
  let U : Set (q ⁻¹' T) := Subtype.val ⁻¹' L.source
  refine ⟨U, (L.open_source.preimage continuous_subtype_val).mem_nhds hxL, ?_⟩
  have hEmb : Topology.IsOpenEmbedding (L.source.domRestrict q) := by
    have heq : L.source.domRestrict q = L.source.domRestrict L :=
      funext fun y ↦ hL y.property
    rw [heq]
    exact L.isOpenEmbedding_restrict
  let swap : U ≃ₜ ((L.source.domRestrict q) ⁻¹' T) :=
    { toFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _ }
  exact (hEmb.restrictPreimage T).comp swap.isOpenEmbedding

theorem outer_isProperMap_aux [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hπ : IsProperMap π) (c : B) {ρ : ℝ}
    {V : Set B} :
    IsProperMap (fun x : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥V), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ // ∀ (j : Fin r) (z : ℂ),
        w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}))) := by
  letI := A.chart
  have hσ : Continuous σ := A.sphere_holomorphic.continuous
  have hgr : IsProperMap (fun x : X ↦ (x, σ x)) := by
    refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_graph hσ, ?_⟩
    have hR : Set.range (fun x : X ↦ (x, σ x)) = {q : X × OnePoint ℂ | q.2 = σ q.1} := by
      ext ⟨x, w⟩
      constructor
      · rintro ⟨y, hy⟩
        rw [Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        rfl
      · intro h
        exact ⟨x, Prod.ext rfl h.symm⟩
    rw [hR]
    exact isClosed_eq continuous_snd (hσ.comp continuous_fst)
  have hg : IsProperMap (fun x : X ↦ (π x, σ x)) := (hπ.prodMap isProperMap_id).comp hgr
  exact (Homeomorph.Set.prod V {w : OnePoint ℂ | ∀ (j : Fin r) (z : ℂ),
    w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}).isProperMap.comp
    (hg.restrictPreimage (V ×ˢ {w : OnePoint ℂ | ∀ (j : Fin r) (z : ℂ),
      w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}))

theorem isCoveringMap_of_isLocalHomeomorph_of_isProperMap_aux {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] {q : Y → Z} (h₁ : IsLocalHomeomorph q)
    (h₂ : IsProperMap q) : IsCoveringMap q := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine h₂.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ ↦ ?_)
    (fun y _ ↦ h₁ y)
  exact (h₂.isCompact_preimage isCompact_singleton).finite
    (IsDiscrete.of_openPartialHomeomorph q subset_rfl fun y _ ↦
      let ⟨φ, hyφ, hφ⟩ := h₁ y
      ⟨φ, hyφ, hφ.symm⟩)

theorem covering_trivial_of_contraction_aux {P S Y : Type} [TopologicalSpace P]
    [TopologicalSpace S] [TopologicalSpace Y] {q : Y → P × S} (hq : IsCoveringMap q) (c : P)
    (K : ContinuousMap (P × unitInterval) P) (hK0 : ∀ v, K (v, 0) = v)
    (hK1 : ∀ v, K (v, 1) = c) :
    ∃ Ψ : P × {y : Y // (q y).1 = c} ≃ₜ Y, ∀ v y, q (Ψ (v, y)) = (v, (q y.val).2) := by
  have hqc : Continuous q := hq.continuous
  -- forward: push each point along the contraction to the fibre over `c`
  let H₁ : C(unitInterval × Y, P × S) :=
    ⟨fun ty ↦ (K ((q ty.2).1, ty.1), (q ty.2).2),
      (K.continuous.comp ((hqc.comp continuous_snd).fst.prodMk continuous_fst)).prodMk
        (hqc.comp continuous_snd).snd⟩
  have H₁0 : ∀ y, H₁ (0, y) = q (ContinuousMap.id Y y) := fun y ↦ by
    show (K ((q y).1, 0), (q y).2) = q y
    rw [hK0]
  let L₁ := hq.liftHomotopy H₁ (ContinuousMap.id Y) H₁0
  have hL₁ : ∀ t y, q (L₁ (t, y)) = (K ((q y).1, t), (q y).2) := fun t y ↦
    congr_fun (hq.liftHomotopy_lifts H₁ (ContinuousMap.id Y) H₁0) (t, y)
  have hL₁0 : ∀ y, L₁ (0, y) = y := hq.liftHomotopy_zero H₁ (ContinuousMap.id Y) H₁0
  -- backward: run the contraction in reverse from a point of the fibre over `c`
  let H₂ : C(unitInterval × (P × {y : Y // (q y).1 = c}), P × S) :=
    ⟨fun tw ↦ (K (tw.2.1, unitInterval.symm tw.1), (q tw.2.2.val).2),
      (K.continuous.comp ((continuous_snd.fst).prodMk
        (unitInterval.continuous_symm.comp continuous_fst))).prodMk
        (hqc.comp (continuous_subtype_val.comp continuous_snd.snd)).snd⟩
  let f₂ : C(P × {y : Y // (q y).1 = c}, Y) :=
    ⟨fun w ↦ w.2.val, continuous_subtype_val.comp continuous_snd⟩
  have H₂0 : ∀ w, H₂ (0, w) = q (f₂ w) := fun w ↦ by
    show (K (w.1, unitInterval.symm 0), (q w.2.val).2) = q w.2.val
    rw [unitInterval.symm_zero, hK1]
    exact Prod.ext w.2.2.symm rfl
  let L₂ := hq.liftHomotopy H₂ f₂ H₂0
  have hL₂ : ∀ t w, q (L₂ (t, w)) = (K (w.1, unitInterval.symm t), (q w.2.val).2) :=
    fun t w ↦ congr_fun (hq.liftHomotopy_lifts H₂ f₂ H₂0) (t, w)
  have hL₂0 : ∀ w, L₂ (0, w) = w.2.val := hq.liftHomotopy_zero H₂ f₂ H₂0
  have hfib : ∀ y, (q (L₁ (1, y))).1 = c := fun y ↦ by rw [hL₁, hK1]
  let r : Y → {y : Y // (q y).1 = c} := fun y ↦ ⟨L₁ (1, y), hfib y⟩
  have hr_snd (y : Y) : (q (r y).val).2 = (q y).2 := by
    change (q (L₁ (1, y))).2 = (q y).2
    rw [hL₁]
  have hΨq : ∀ w, q (L₂ (1, w)) = (w.1, (q w.2.val).2) := fun w ↦ by
    rw [hL₂, unitInterval.symm_one, hK0]
  -- the two lifts undo each other, by uniqueness of path lifts
  have hback : ∀ y, L₂ (1, ((q y).1, r y)) = y := fun y ↦ by
    have he := hq.eq_of_comp_eq (A := unitInterval)
      (g₁ := fun t ↦ L₂ (t, ((q y).1, r y))) (g₂ := fun t ↦ L₁ (unitInterval.symm t, y))
      (L₂.continuous.comp (continuous_id.prodMk continuous_const))
      (L₁.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
      (funext fun t ↦ by
        change q (L₂ (t, ((q y).1, r y))) = q (L₁ (unitInterval.symm t, y))
        rw [hL₂, hL₁ (unitInterval.symm t) y]
        change (K ((q y).1, unitInterval.symm t), (q (r y).val).2) =
          (K ((q y).1, unitInterval.symm t), (q y).2)
        rw [hr_snd y]) 0
      (by
        show L₂ (0, _) = L₁ (unitInterval.symm 0, y)
        rw [hL₂0, unitInterval.symm_zero])
    have h1 := congr_fun he 1
    simp only [unitInterval.symm_one] at h1
    rw [h1, hL₁0]
  have hfwd : ∀ w : P × {y : Y // (q y).1 = c}, L₁ (1, L₂ (1, w)) = w.2.val := fun w ↦ by
    have he := hq.eq_of_comp_eq (A := unitInterval)
      (g₁ := fun t ↦ L₁ (t, L₂ (1, w))) (g₂ := fun t ↦ L₂ (unitInterval.symm t, w))
      (L₁.continuous.comp (continuous_id.prodMk continuous_const))
      (L₂.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
      (funext fun t ↦ by
        calc
          q (L₁ (t, L₂ (1, w))) =
              (K ((q (L₂ (1, w))).1, t), (q (L₂ (1, w))).2) := hL₁ t (L₂ (1, w))
          _ = (K (w.1, unitInterval.symm (unitInterval.symm t)), (q w.2.val).2) := by
            rw [hΨq w, unitInterval.symm_symm]
          _ = q (L₂ (unitInterval.symm t, w)) := (hL₂ (unitInterval.symm t) w).symm) 0
      (by
        show L₁ (0, _) = L₂ (unitInterval.symm 0, w)
        rw [hL₁0, unitInterval.symm_zero])
    have h1 := congr_fun he 1
    simp only [unitInterval.symm_one] at h1
    rw [h1, hL₂0]
  refine ⟨{ toFun := fun w ↦ L₂ (1, w)
            invFun := fun y ↦ ((q y).1, r y)
            left_inv := fun w ↦ ?_
            right_inv := fun y ↦ hback y
            continuous_toFun := L₂.continuous.comp (continuous_const.prodMk continuous_id)
            continuous_invFun := hqc.fst.prodMk
              ((L₁.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _) },
    fun v y ↦ hΨq (v, y)⟩
  ext1
  · show (q (L₂ (1, w))).1 = w.1
    rw [hΨq]
  · exact Subtype.ext (hfwd w)

theorem fibre_outer_homeomorph_aux (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ}
    {V : Set B} (hcV : c ∈ V) :
    ∃ Θ : ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
        {y : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          ρ / 2 < dist z (p (β c) j)} // π y.val = c},
      ∀ o, (Θ o).val.val = (e c o.val).val := by
  have hfwd : ∀ o : ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)),
      π (e c o.val).val ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ (e c o.val).val = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j) := by
    intro o
    refine ⟨?_, fun j z hz ↦ ?_⟩
    · rw [(e c o.val).2]
      exact hcV
    · have ho := o.2
      simp only [outerRegion, Set.mem_ofPred_eq] at ho
      exact ho j z ((A.sphere_fibre c o.val).symm.trans hz)
  have hbwd : ∀ y : {y : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)} // π y.val = c},
      (e c).symm ⟨y.val.val, y.2⟩ ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) := by
    intro y
    simp only [outerRegion, Set.mem_ofPred_eq]
    intro j z hz
    apply y.val.2.2 j z
    rw [← hz, ← A.sphere_fibre c, Homeomorph.apply_symm_apply]
  refine ⟨{ toFun := fun o ↦ ⟨⟨(e c o.val).val, hfwd o⟩, (e c o.val).2⟩
            invFun := fun y ↦ ⟨(e c).symm ⟨y.val.val, y.2⟩, hbwd y⟩
            left_inv := fun o ↦ ?_
            right_inv := fun y ↦ ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun o ↦ rfl⟩
  · apply Subtype.ext
    show (e c).symm ⟨(e c o.val).val, _⟩ = o.val
    rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]
  · apply Subtype.ext
    apply Subtype.ext
    show ((e c) ((e c).symm ⟨y.val.val, y.2⟩)).val = y.val.val
    rw [Homeomorph.apply_symm_apply]
  · exact ((continuous_subtype_val.comp ((e c).continuous.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _
  · exact ((e c).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

/-! ### i.2b-2: the extension over the discs -/

private def discNormalizationScale (centre position : ℂ) (ρ : ℝ) (v : ℂ) : ℂ :=
  let a := (position - centre) / (ρ : ℂ)
  (ρ : ℂ) * (1 - (‖a‖ ^ 2 : ℝ)) / (1 + star a * v)

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
private structure NormalizedDiscCover [TopologicalSpace B]
    (V₁ : Set B) (centre : ℂ) (position : B → ℂ) (ρ : ℝ) (W : Set X)
    (π : X → B) (σ : X → OnePoint ℂ) where
  degree : ℕ
  positive : 0 < degree
  projection : C(↥W, ↥V₁ × Disc)
  proper : IsProperMap projection
  central : ∀ t : ↥V₁, ∃! x : ↥W, projection x = (t, ⟨0, by norm_num⟩)
  sourceConnected : PathConnectedSpace (NonzeroPreimage projection)
  sourceLocallyConnected : LocallyPathConnectedSpace (NonzeroPreimage projection)
  modelConnected : PathConnectedSpace (↥V₁ × Punctured)
  modelLocallyConnected : LocallyPathConnectedSpace (↥V₁ × Punctured)
  covering : IsCoveringMap (restrictProjection projection)
  modelPoint : ↥V₁ × Punctured
  componentPoint : NonzeroPreimage projection
  based : restrictProjection projection componentPoint =
    puncturedProjection ↥V₁ positive modelPoint
  cyclic : IsCyclic (FundamentalGroup (↥V₁ × Punctured)
    (puncturedProjection ↥V₁ positive modelPoint))
  fibreCard :
    Nat.card (restrictProjection projection ⁻¹' {puncturedProjection ↥V₁ positive modelPoint}) =
      Nat.card (puncturedProjection ↥V₁ positive ⁻¹' {puncturedProjection ↥V₁ positive modelPoint})
  parameter : ∀ x, (projection x).1.val = π x.val
  sphere : ∀ x, σ x.val =
    ((position (projection x).1.val +
      discNormalizationScale centre (position (projection x).1.val) ρ (projection x).2.val *
        (projection x).2.val : ℂ) : OnePoint ℂ)

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
private structure NormalizedDiscComponent [TopologicalSpace B]
    (V₁ : Set B) (centre : ℂ) (position : B → ℂ) (ρ : ℝ) (W : Set X)
    (π : X → B) (σ : X → OnePoint ℂ)
    extends NormalizedDiscCover V₁ centre position ρ W π σ where
  loops : (FundamentalGroup.mapOfEq (restrictProjection projection) based).range =
    (FundamentalGroup.map (puncturedProjection ↥V₁ positive) modelPoint).range
  unnormalize : (↥V₁ × Disc) ≃ₜ
    {q : ↥V₁ × ℂ // ‖position q.1.val + q.2 ^ degree - centre‖ < ρ}
  unnormalize_parameter : ∀ q, (unnormalize q).val.1 = q.1
  power_equation : ∀ (q : ↥V₁ × Disc) (x : ↥W),
    projection x = filledProjection ↥V₁ positive q →
    σ x.val = ((position q.1.val + (unnormalize q).val.2 ^ degree : ℂ) : OnePoint ℂ)

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
private theorem normalized_disc_loop_subgroups_eq [TopologicalSpace B]
    {V : Set B} {centre : ℂ} {position : B → ℂ} {ρ : ℝ} {W : Set X}
    (d : NormalizedDiscCover V centre position ρ W π σ) :
    (FundamentalGroup.mapOfEq (restrictProjection d.projection) d.based).range =
      (FundamentalGroup.map (puncturedProjection ↥V d.positive) d.modelPoint).range := by
  letI := d.sourceConnected
  letI := d.modelConnected
  letI := d.cyclic
  have hmodel :=
    HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill.punctured_disc_power_isCoveringMap
      ↥V d.positive
  apply IsCyclic.subgroup_eq_iff_index_eq.mpr
  exact (rf7_cover_rangeOfEq_index d.covering d.componentPoint _ d.based).trans
    (d.fibreCard.trans (rf7_cover_range_index hmodel d.modelPoint).symm)

private theorem disc_mobius_denominator (a v : ℂ) (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    1 + star a * v ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_mul, norm_star]
  calc
    ‖a‖ * ‖v‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hv.le (norm_nonneg a)
    _ < 1 := by simpa only [mul_one] using ha

private theorem disc_mobius_norm (a v : ℂ) (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    ‖(a + v) / (1 + star a * v)‖ < 1 := by
  have hd := Complex.slitPlane_ne_zero (disc_mobius_denominator a v ha hv)
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hd)]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  have hid : ‖1 + star a * v‖ ^ 2 - ‖a + v‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have ha' : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hv' : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  linarith [mul_pos ha' hv']

private theorem disc_affine_mobius (a v : ℂ) (ρ : ℝ)
    (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    (ρ : ℂ) * a + (ρ : ℂ) * (1 - (‖a‖ ^ 2 : ℝ)) / (1 + star a * v) * v =
      (ρ : ℂ) * ((a + v) / (1 + star a * v)) := by
  have hd := Complex.slitPlane_ne_zero (disc_mobius_denominator a v ha hv)
  have ha' : a * star a = (‖a‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  field_simp [hd]
  linear_combination (ρ : ℂ) * v * ha'

private theorem disc_mobius_inverse (a v : ℂ) (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    let b := (a + v) / (1 + star a * v)
    (-a + b) / (1 + star (-a) * b) = v := by
  dsimp only
  let b := (a + v) / (1 + star a * v)
  change (-a + b) / (1 + star (-a) * b) = v
  have hd := Complex.slitPlane_ne_zero (disc_mobius_denominator a v ha hv)
  have hb : ‖b‖ < 1 := disc_mobius_norm a v ha hv
  have hd' := Complex.slitPlane_ne_zero
    (disc_mobius_denominator (-a) b (by simpa only [norm_neg] using ha) hb)
  apply (div_eq_iff hd').2
  simp only [star_neg]
  dsimp only [b]
  have hdComm : 1 + v * star a ≠ 0 := by
    simpa only [mul_comm v] using hd
  field_simp [hd, hdComm]
  ring

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
/-- Construct the root-coordinate change for the inverse normalized disc automorphism.
Source: the inverse disc coordinate calculation. -/
private theorem disc_root_unnormalization_step [TopologicalSpace B]
    {V : Set B} {centre : ℂ} {position : B → ℂ} {ρ : ℝ} {degree : ℕ}
    (hρ : 0 < ρ) (hdegree : 0 < degree) (hp : ContinuousOn position V)
    (hsmall : ∀ t ∈ V, ‖position t - centre‖ < ρ / 2) :
    ∃ U : (↥V × Disc) ≃ₜ {q : ↥V × ℂ // ‖position q.1.val + q.2 ^ degree - centre‖ < ρ},
      (∀ q, (U q).val.1 = q.1) ∧
      ∀ q, (U q).val.2 ^ degree =
        discNormalizationScale centre (position q.1.val) ρ (q.2.val ^ degree) *
          q.2.val ^ degree := by
  let a : ↥V → ℂ := fun t ↦ (position t.val - centre) / (ρ : ℂ)
  let N : ↥V → ℂ := fun t ↦ (ρ : ℂ) * (1 - (‖a t‖ ^ 2 : ℝ))
  let D : ↥V × Disc → ℂ := fun q ↦ 1 + star (a q.1) * q.2.val ^ degree
  let R : ↥V × Disc → ℂ := fun q ↦
    (N q.1) ^ ((degree : ℂ)⁻¹) / (D q) ^ ((degree : ℂ)⁻¹)
  have hρ₀ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have ha : ∀ t, ‖a t‖ < 1 := by
    intro t
    change ‖(position t.val - centre) / (ρ : ℂ)‖ < 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ]
    linarith [hsmall t.val t.property]
  have ha_eq : ∀ t, (ρ : ℂ) * a t = position t.val - centre := by
    intro t
    dsimp only [a]
    field_simp [hρ₀] <;> ring
  have ha_cont : Continuous a :=
    ((continuousOn_iff_continuous_restrict.mp hp).sub continuous_const).div_const _
  have hv : ∀ q : ↥V × Disc, ‖q.2.val ^ degree‖ < 1 := by
    intro q
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) q.2.property hdegree.ne'
  have hd : ∀ q, D q ∈ Complex.slitPlane := fun q ↦
    disc_mobius_denominator _ _ (ha q.1) (hv q)
  have hN : ∀ t, N t ∈ Complex.slitPlane := by
    intro t
    apply Complex.mem_slitPlane_iff.mpr
    left
    dsimp only [N]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.one_re, zero_mul, sub_zero]
    exact mul_pos hρ (by nlinarith [ha t, norm_nonneg (a t)])
  have hR_pow : ∀ q, R q ^ degree =
      discNormalizationScale centre (position q.1.val) ρ (q.2.val ^ degree) := by
    intro q
    simp only [R, div_pow, Complex.cpow_nat_inv_pow _ hdegree.ne',
      discNormalizationScale, N, D, a]
  have hR₀ : ∀ q, R q ≠ 0 := by
    intro q h
    have hpow := hR_pow q
    rw [h, zero_pow hdegree.ne'] at hpow
    exact (div_ne_zero (Complex.slitPlane_ne_zero (hN q.1))
      (Complex.slitPlane_ne_zero (hd q))) hpow.symm
  have hR_cont : Continuous R := by
    have hNc : Continuous fun q : ↥V × Disc ↦ N q.1 :=
      continuous_const.mul (continuous_const.sub
        (Complex.continuous_ofReal.comp ((ha_cont.comp continuous_fst).norm.pow 2)))
    have hDc : Continuous D :=
      continuous_const.add ((Complex.continuous_conj.comp (ha_cont.comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_snd).pow degree))
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (hNc.continuousAt.cpow continuousAt_const (hN q.1)).div
      (hDc.continuousAt.cpow continuousAt_const (hd q))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (hd q))))
  let Y := {q : ↥V × ℂ // ‖position q.1.val + q.2 ^ degree - centre‖ < ρ}
  have hforward : ∀ q : ↥V × Disc, ‖position q.1.val + (R q * q.2.val) ^ degree - centre‖ < ρ := by
    intro q
    rw [mul_pow, hR_pow]
    have heq : position q.1.val +
        discNormalizationScale centre (position q.1.val) ρ (q.2.val ^ degree) *
          q.2.val ^ degree - centre =
        (ρ : ℂ) * ((a q.1 + q.2.val ^ degree) / D q) := by
      rw [add_sub_right_comm, ← ha_eq]
      exact disc_affine_mobius _ _ _ (ha q.1) (hv q)
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact (mul_lt_mul_of_pos_left (disc_mobius_norm _ _ (ha q.1) (hv q)) hρ).trans_le
      (by rw [mul_one])
  let F : ↥V × Disc → Y := fun q ↦ ⟨(q.1, R q * q.2.val), hforward q⟩
  let b : Y → ℂ := fun y ↦ (position y.val.1.val + y.val.2 ^ degree - centre) / (ρ : ℂ)
  have hb : ∀ y, ‖b y‖ < 1 := by
    intro y
    dsimp only [b]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ]
    exact y.property
  let v : Y → ℂ := fun y ↦ (-a y.val.1 + b y) / (1 + star (-a y.val.1) * b y)
  have hvm : ∀ y, ‖v y‖ < 1 := fun y ↦ disc_mobius_norm _ _
    (by simpa only [norm_neg] using ha y.val.1) (hb y)
  have hvc : Continuous v := by
    have ht : Continuous fun y : Y ↦ y.val.1 := continuous_fst.comp continuous_subtype_val
    have hbc : Continuous b :=
      (((continuousOn_iff_continuous_restrict.mp hp).comp ht).add
        ((continuous_snd.comp continuous_subtype_val).pow degree) |>.sub continuous_const).div_const _
    exact (((ha_cont.comp ht).neg).add hbc).div
      (continuous_const.add ((Complex.continuous_conj.comp ((ha_cont.comp ht).neg)).mul hbc))
      fun y ↦ Complex.slitPlane_ne_zero (disc_mobius_denominator _ _
        (by simpa only [norm_neg] using ha y.val.1) (hb y))
  have hvF : ∀ q, v (F q) = q.2.val ^ degree := by
    intro q
    have hbf : b (F q) = (a q.1 + q.2.val ^ degree) / D q := by
      change (position q.1.val + (R q * q.2.val) ^ degree - centre) / (ρ : ℂ) = _
      rw [mul_pow, hR_pow, add_sub_right_comm, ← ha_eq, div_eq_iff hρ₀, mul_comm _ (ρ : ℂ)]
      exact disc_affine_mobius _ _ _ (ha q.1) (hv q)
    change (-a q.1 + b (F q)) / (1 + star (-a q.1) * b (F q)) = _
    rw [hbf]
    exact disc_mobius_inverse _ _ (ha q.1) (hv q)
  let S : Y → ℂ := fun y ↦
    (N y.val.1) ^ ((degree : ℂ)⁻¹) / (1 + star (a y.val.1) * v y) ^ ((degree : ℂ)⁻¹)
  have hS_pow : ∀ y, S y ^ degree = N y.val.1 / (1 + star (a y.val.1) * v y) := by
    intro y
    simp only [S, div_pow, Complex.cpow_nat_inv_pow _ hdegree.ne']
  have hSp : ∀ y, S y ^ degree * v y = y.val.2 ^ degree := by
    intro y
    have heq := disc_mobius_inverse (-a y.val.1) (b y)
      (by simpa only [norm_neg] using ha y.val.1) (hb y)
    change (- -a y.val.1 + v y) / (1 + star (- -a y.val.1) * v y) = b y at heq
    simp only [neg_neg] at heq
    have he := disc_affine_mobius (a y.val.1) (v y) ρ (ha y.val.1) (hvm y)
    rw [heq, ha_eq] at he
    have hb_eq : (ρ : ℂ) * b y = position y.val.1.val + y.val.2 ^ degree - centre := by
      dsimp only [b]
      field_simp [hρ₀] <;> ring
    rw [hb_eq] at he
    rw [hS_pow]
    change (ρ : ℂ) * (1 - (‖a y.val.1‖ ^ 2 : ℝ)) /
      (1 + star (a y.val.1) * v y) * v y = _
    linear_combination he
  have hS₀ : ∀ y, S y ≠ 0 := by
    intro y hy
    have he := hS_pow y
    rw [hy, zero_pow hdegree.ne'] at he
    exact (div_ne_zero (Complex.slitPlane_ne_zero (hN y.val.1))
      (Complex.slitPlane_ne_zero (disc_mobius_denominator _ _ (ha y.val.1) (hvm y)))) he.symm
  have hGm : ∀ y : Y, ‖y.val.2 / S y‖ < 1 := by
    intro y
    rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) hdegree.ne', ← norm_pow, div_pow,
      ← hSp y, mul_div_cancel_left₀ _ (pow_ne_zero _ (hS₀ y))]
    exact hvm y
  let G : Y → ↥V × Disc := fun y ↦ (y.val.1, ⟨y.val.2 / S y, hGm y⟩)
  have hGF : ∀ q, G (F q) = q := by
    intro q
    have hs : S (F q) = R q := by
      change (N q.1) ^ ((degree : ℂ)⁻¹) /
        (1 + star (a q.1) * v (F q)) ^ ((degree : ℂ)⁻¹) = _
      rw [hvF] <;> rfl
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change (R q * q.2.val) / S (F q) = q.2.val
    rw [hs, mul_div_cancel_left₀ _ (hR₀ q)]
  have hFG : ∀ y, F (G y) = y := by
    intro y
    have hs : R (G y) = S y := by
      change (N y.val.1) ^ ((degree : ℂ)⁻¹) /
        (1 + star (a y.val.1) * (y.val.2 / S y) ^ degree) ^ ((degree : ℂ)⁻¹) = _
      rw [div_pow, ← hSp y, mul_div_cancel_left₀ _ (pow_ne_zero _ (hS₀ y))] <;> rfl
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change R (G y) * (y.val.2 / S y) = y.val.2
    rw [hs]
    field_simp [hS₀ y]
  have hSc : Continuous S := by
    have ht : Continuous fun y : Y ↦ y.val.1 := continuous_fst.comp continuous_subtype_val
    have hNc : Continuous fun y : Y ↦ N y.val.1 :=
      continuous_const.mul (continuous_const.sub
        (Complex.continuous_ofReal.comp ((ha_cont.comp ht).norm.pow 2)))
    have hDc : Continuous fun y : Y ↦ 1 + star (a y.val.1) * v y :=
      continuous_const.add ((Complex.continuous_conj.comp (ha_cont.comp ht)).mul hvc)
    apply continuous_iff_continuousAt.mpr
    intro y
    have hd' := disc_mobius_denominator _ _ (ha y.val.1) (hvm y)
    exact (hNc.continuousAt.cpow continuousAt_const (hN y.val.1)).div
      (hDc.continuousAt.cpow continuousAt_const hd')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hd')))
  refine ⟨{ toFun := F, invFun := G, left_inv := hGF, right_inv := hFG
            continuous_toFun := (continuous_fst.prodMk
              (hR_cont.mul (continuous_subtype_val.comp continuous_snd))).subtype_mk _
            continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
              (((continuous_snd.comp continuous_subtype_val).div hSc hS₀).subtype_mk _) },
    fun _ ↦ rfl, fun q ↦ ?_⟩
  exact (mul_pow _ _ _).trans (congrArg (· * q.2.val ^ degree) (hR_pow q))

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
/-- Identify the fixed target disc with the product disc centered at the moving branch. -/
private theorem fixed_disc_target_normalization [TopologicalSpace B]
    {V : Set B} {centre : ℂ} {position : B → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hp : ContinuousOn position V)
    (hsmall : ∀ t ∈ V, ‖position t - centre‖ < ρ / 2) :
    let T : Set (B × OnePoint ℂ) := V ×ˢ
      (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)
    ∃ N : (↥V × Disc) ≃ₜ T, ∀ q,
      (N q).val = (q.1.val, ((position q.1.val +
        discNormalizationScale centre (position q.1.val) ρ q.2.val * q.2.val : ℂ) :
          OnePoint ℂ)) := by
  dsimp only
  let Y : Set (↥V × ℂ) := {q | ‖position q.1.val + q.2 ^ (1 : ℕ) - centre‖ < ρ}
  obtain ⟨U, ht, hw⟩ := disc_root_unnormalization_step hρ Nat.one_pos hp hsmall
  let shift : (↥V × ℂ) ≃ₜ (↥V × ℂ) :=
    { toFun := fun q ↦ (q.1, position q.1.val + q.2)
      invFun := fun q ↦ (q.1, q.2 - position q.1.val)
      left_inv := fun q ↦ Prod.ext rfl (add_sub_cancel_left _ _)
      right_inv := fun q ↦ Prod.ext rfl (by
        change position q.1.val + (q.2 - position q.1.val) = q.2
        rw [add_comm, sub_add_cancel])
      continuous_toFun := continuous_fst.prodMk
        (((continuousOn_iff_continuous_restrict.mp hp).comp continuous_fst).add continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub ((continuousOn_iff_continuous_restrict.mp hp).comp continuous_fst)) }
  let g : ↥V × ℂ → B × OnePoint ℂ :=
    (Prod.map Subtype.val ((↑) : ℂ → OnePoint ℂ)) ∘ shift
  have hg : Topology.IsEmbedding g :=
    (Topology.IsEmbedding.subtypeVal.prodMap OnePoint.isOpenEmbedding_coe.isEmbedding).comp
      shift.isEmbedding
  have himage : g '' Y =
      V ×ˢ (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.1.property, position y.1.val + y.2, ?_, rfl⟩
      simpa only [Y, Set.mem_setOf_eq, pow_one, Metric.mem_ball, dist_eq_norm] using hy
    · rintro ⟨ht', z, hz, heq⟩
      have hshift : position q.1 + (z - position q.1) = z := by
        rw [add_comm, sub_add_cancel]
      refine ⟨(⟨q.1, ht'⟩, z - position q.1), ?_, ?_⟩
      · change ‖position q.1 + (z - position q.1) ^ (1 : ℕ) - centre‖ < ρ
        rw [pow_one, hshift]
        exact (dist_eq_norm z centre) ▸ (Metric.mem_ball.mp hz)
      · change (q.1, ((position q.1 + (z - position q.1) : ℂ) : OnePoint ℂ)) = q
        rw [hshift, heq]
  refine ⟨U.trans ((hg.homeomorphImage Y).trans (Homeomorph.setCongr himage)), fun q ↦ ?_⟩
  change g (U q).val = _
  have hw' := hw q
  simp only [pow_one] at hw'
  change ((U q).val.1.val, ((position (U q).val.1.val + (U q).val.2 : ℂ) :
    OnePoint ℂ)) = _
  rw [ht q, hw']

private theorem fixed_disc_punctured_local_chart [FiniteDimensional ℂ E] [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    {x : X} {j : Fin r} {z : ℂ} (hz : σ x = (z : OnePoint ℂ))
    (hdisc : dist z (p (β c) j) < ρ) (hpunct : z ≠ p (β (π x)) j)
    (hsmall : ∀ j', ‖p (β (π x)) j' - p (β c) j'‖ < ρ / 2) :
    ∃ L : OpenPartialHomeomorph X (B × OnePoint ℂ), x ∈ L.source ∧
      Set.EqOn (fun y ↦ (π y, σ y)) L L.source := by
  apply local_projection_chart A hβ x
  rintro ⟨j', hj'⟩
  have hbranch : p (β (π x)) j' = z :=
    OnePoint.coe_injective (hj'.trans hz)
  by_cases hj : j = j'
  · subst j'
    exact hpunct hbranch.symm
  · have htri := dist_triangle (p (β c) j) z (p (β c) j')
    rw [dist_comm (p (β c) j) z, dist_eq_norm (p (β c) j)] at htri
    have hm := hsmall j'
    rw [hbranch, ← dist_eq_norm] at hm
    linarith [hsep j j' hj]

private theorem family_projection_isProperMap [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hπ : IsProperMap π) :
    IsProperMap (fun x : X ↦ (π x, σ x)) := by
  letI := A.chart
  have hσ : Continuous σ := A.sphere_holomorphic.continuous
  have hgr : IsProperMap (fun x : X ↦ (x, σ x)) := by
    refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_graph hσ, ?_⟩
    have hR : Set.range (fun x : X ↦ (x, σ x)) = {q : X × OnePoint ℂ | q.2 = σ q.1} := by
      ext ⟨x, w⟩
      constructor
      · rintro ⟨y, hy⟩
        rw [Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        rfl
      · intro h
        exact ⟨x, Prod.ext rfl h.symm⟩
    rw [hR]
    exact isClosed_eq continuous_snd (hσ.comp continuous_fst)
  exact (hπ.prodMap isProperMap_id).comp hgr

private theorem fixed_disc_punctured_isCoveringMap [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (hβ : Topology.IsOpenEmbedding β) (hπ : IsProperMap π)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (j : Fin r) :
    IsCoveringMap
      ({q : B × OnePoint ℂ | q.1 ∈ V ∧ ∃ z : ℂ, q.2 = (z : OnePoint ℂ) ∧
          dist z (p (β c) j) < ρ ∧ z ≠ p (β q.1) j}.restrictPreimage
        (fun x : X ↦ (π x, σ x))) := by
  let T : Set (B × OnePoint ℂ) :=
    {q | q.1 ∈ V ∧ ∃ z : ℂ, q.2 = (z : OnePoint ℂ) ∧
      dist z (p (β c) j) < ρ ∧ z ≠ p (β q.1) j}
  let q : X → B × OnePoint ℂ := fun x ↦ (π x, σ x)
  change IsCoveringMap (T.restrictPreimage q)
  have hlocal : IsLocalHomeomorph (T.restrictPreimage q) := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨z, hz, hzdisc, hzpunct⟩ := x.property.2
    obtain ⟨L, hxL, hL⟩ :=
      fixed_disc_punctured_local_chart A hβ c hρ hsep hz hzdisc hzpunct
        (hsmall _ x.property.1)
    let U : Set (q ⁻¹' T) := Subtype.val ⁻¹' L.source
    refine ⟨U, (L.open_source.preimage continuous_subtype_val).mem_nhds hxL, ?_⟩
    have hEmb : Topology.IsOpenEmbedding (L.source.domRestrict q) := by
      have heq : L.source.domRestrict q = L.source.domRestrict L :=
        funext fun y ↦ hL y.property
      rw [heq]
      exact L.isOpenEmbedding_restrict
    let swap : U ≃ₜ ((L.source.domRestrict q) ⁻¹' T) :=
      { toFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
        invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _).subtype_mk _ }
    exact (hEmb.restrictPreimage T).comp swap.isOpenEmbedding
  exact isCoveringMap_of_isLocalHomeomorph_of_isProperMap_aux hlocal
    ((family_projection_isProperMap A hπ).restrictPreimage T)

private theorem fixed_disc_shrink_near_branch [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hπ : IsProperMap π)
    (c : B) (j : Fin r) {U : Set X} (hU : IsOpen U)
    (hcentral : ∀ x, π x = c → σ x = (p (β c) j : OnePoint ℂ) → x ∈ U) :
    ∃ (V₀ : Set B) (D₀ : Set (OnePoint ℂ)),
      IsOpen V₀ ∧ IsOpen D₀ ∧ c ∈ V₀ ∧ (p (β c) j : OnePoint ℂ) ∈ D₀ ∧
        ∀ x, π x ∈ V₀ → σ x ∈ D₀ → x ∈ U := by
  let q : X → B × OnePoint ℂ := fun x ↦ (π x, σ x)
  let O : Set (B × OnePoint ℂ) := (q '' Uᶜ)ᶜ
  have hO : IsOpen O := ((family_projection_isProperMap A hπ).isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hcO : (c, (p (β c) j : OnePoint ℂ)) ∈ O := by
    rintro ⟨x, hx, he⟩
    exact hx (hcentral x (congrArg Prod.fst he) (congrArg Prod.snd he))
  obtain ⟨V₀, D₀, hV₀, hD₀, hc, hj, hsub⟩ := isOpen_prod_iff.mp hO _ _ hcO
  refine ⟨V₀, D₀, hV₀, hD₀, hc, hj, fun x hx₁ hx₂ ↦ ?_⟩
  by_contra hx
  exact (hsub (show q x ∈ V₀ ×ˢ D₀ from ⟨hx₁, hx₂⟩)) ⟨x, hx, rfl⟩

private theorem fixed_disc_central_fibre_finite [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (hπ : IsProperMap π) (c : B) (j : Fin r) :
    Finite {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)} := by
  classical
  let F : Set X := {x | π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
  change Finite F
  have hK : IsCompact F := by
    have hF : F = (fun x : X ↦ (π x, σ x)) ⁻¹' {(c, (p (β c) j : OnePoint ℂ))} := by
      ext x
      exact ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    rw [hF]
    exact (family_projection_isProperMap A hπ).isCompact_preimage isCompact_singleton
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hK
  letI : DiscreteTopology F := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have hx : σ x.val = (p (β (π x.val)) j : OnePoint ℂ) := by
      rw [x.property.1]
      exact x.property.2
    obtain ⟨φ, hφ, hxφ, n, hn, heq⟩ := A.power_chart x.val j hx
    have hzero (y : F) (hy : y.val ∈ φ.source) : (φ y.val).2 = 0 := by
      have h := OnePoint.coe_injective ((heq y.val hy).symm.trans y.property.2)
      rw [y.property.1, add_eq_left] at h
      exact (pow_eq_zero_iff hn.ne').mp h
    have hsingle : ({x} : Set F) = Subtype.val ⁻¹' φ.source := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact hxφ
      · intro hy
        apply Set.mem_singleton_iff.mpr
        apply Subtype.ext
        apply φ.injOn hy hxφ
        apply Prod.ext
        · rw [A.fibred φ hφ _ hy, A.fibred φ hφ _ hxφ, y.property.1, x.property.1]
        · exact (hzero y hy).trans (hzero x hxφ).symm
    rw [hsingle]
    exact φ.open_source.preimage continuous_subtype_val
  exact finite_of_compact_of_discrete

private theorem fixed_disc_disjoint_power_charts [TopologicalSpace B] [T2Space X]
    (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (hπ : IsProperMap π) (c : B) (j : Fin r) :
    let F := {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
    ∃ (L : F → OpenPartialHomeomorph X (E × ℂ)) (n : F → ℕ),
      (∀ y, y.val ∈ (L y).source ∧ L y y.val = (β c, 0) ∧ 0 < n y) ∧
      Pairwise (fun y z ↦ Disjoint (L y).source (L z).source) ∧
      ∀ y x, x ∈ (L y).source → (L y x).1 = β (π x) ∧
        σ x = ((p (β (π x)) j + (L y x).2 ^ n y : ℂ) : OnePoint ℂ) := by
  classical
  let F : Set X := {x | π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
  letI : Finite F := fixed_disc_central_fibre_finite A hπ c j
  have hF : F.Finite := Set.toFinite F
  obtain ⟨U, hU, hdisj⟩ := hF.t2_separation
  have hchart (y : F) : ∃ φ ∈ A.chart.atlas, y.val ∈ φ.source ∧
      ∃ n : ℕ, 0 < n ∧ ∀ x ∈ φ.source,
        σ x = ((p (β (π x)) j + (φ x).2 ^ n : ℂ) : OnePoint ℂ) := by
    apply A.power_chart y.val j
    rw [y.property.1]
    exact y.property.2
  choose φ hφ hy n hn heq using hchart
  let L : F → OpenPartialHomeomorph X (E × ℂ) :=
    fun y ↦ (φ y).restrOpen (U y.val) (hU y.val).2
  refine ⟨L, n, ?_, ?_, ?_⟩
  · intro y
    refine ⟨⟨hy y, (hU y.val).1⟩, Prod.ext ?_ ?_, hn y⟩
    · change (φ y y.val).1 = β c
      rw [A.fibred _ (hφ y) _ (hy y), y.property.1]
    · have h := OnePoint.coe_injective ((heq y y.val (hy y)).symm.trans y.property.2)
      rw [y.property.1, add_eq_left] at h
      exact (pow_eq_zero_iff (hn y).ne').mp h
  · intro y z hyz
    exact (hdisj.disjoint_of_ne y.property z.property (fun h ↦ hyz (Subtype.ext h))).mono
      Set.inter_subset_right Set.inter_subset_right
  · intro y x hx
    exact ⟨A.fibred _ (hφ y) _ hx.1, heq y x hx.1⟩

private theorem fixed_disc_common_chart_neighborhood [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (hπ : IsProperMap π) (c : B) (j : Fin r)
    (L : {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)} →
      OpenPartialHomeomorph X (E × ℂ))
    (hL : ∀ y, y.val ∈ (L y).source ∧ L y y.val = (β c, 0)) :
    ∃ (V₀ : Set B) (D₀ : Set (OnePoint ℂ)) (U : Set E) (δ : ℝ),
      IsOpen V₀ ∧ c ∈ V₀ ∧ IsOpen D₀ ∧ (p (β c) j : OnePoint ℂ) ∈ D₀ ∧
      IsOpen U ∧ β c ∈ U ∧ 0 < δ ∧
      (∀ y, U ×ˢ Metric.ball (0 : ℂ) δ ⊆ (L y).target) ∧
      ∀ x, π x ∈ V₀ → σ x ∈ D₀ → ∃ y, x ∈ (L y).source := by
  let F := {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
  letI : Finite F := fixed_disc_central_fibre_finite A hπ c j
  have hcentral : ∀ x, π x = c → σ x = (p (β c) j : OnePoint ℂ) →
      x ∈ ⋃ y : F, (L y).source := by
    intro x hx hσ
    exact Set.mem_iUnion.mpr ⟨⟨x, hx, hσ⟩, (hL ⟨x, hx, hσ⟩).1⟩
  obtain ⟨V₀, D₀, hV₀, hD₀, hc, hj, hexhaust⟩ :=
    fixed_disc_shrink_near_branch A hπ c j (isOpen_iUnion fun y : F ↦ (L y).open_source)
      hcentral
  let T : Set (E × ℂ) := ⋂ y : F, (L y).target
  have hT : IsOpen T := isOpen_iInter_of_finite fun y ↦ (L y).open_target
  have hcT : (β c, (0 : ℂ)) ∈ T := Set.mem_iInter.mpr fun y ↦
    (hL y).2 ▸ (L y).map_source (hL y).1
  obtain ⟨U, D, hU, hD, hcU, h0D, hsub⟩ := isOpen_prod_iff.mp hT _ _ hcT
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.mp hD _ h0D
  refine ⟨V₀, D₀, U, δ, hV₀, hc, hD₀, hj, hU, hcU, hδ, ?_, ?_⟩
  · intro y q hq
    exact Set.mem_iInter.mp (hsub ⟨hq.1, hδD hq.2⟩) y
  · intro x hx hσ
    exact Set.mem_iUnion.mp (hexhaust x hx hσ)

private theorem fixed_disc_inner_power_windows [TopologicalSpace B] [T2Space X]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Continuous β)
    (hπ : IsProperMap π) (c : B) (j : Fin r) :
    let F := {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
    ∃ (V₀ : Set B) (D₀ : Set (OnePoint ℂ)) (ε : ℝ)
      (L : F → OpenPartialHomeomorph X (E × ℂ)) (n : F → ℕ),
      IsOpen V₀ ∧ c ∈ V₀ ∧ IsOpen D₀ ∧ (p (β c) j : OnePoint ℂ) ∈ D₀ ∧
      0 < ε ∧ (∀ y, 0 < n y) ∧
      Pairwise (fun y z ↦ Disjoint (L y).source (L z).source) ∧
      (∀ x, π x ∈ V₀ → σ x ∈ D₀ → ∃ y, x ∈ (L y).source) ∧
      (∀ y t, t ∈ V₀ → ∀ w : ℂ, ‖w ^ n y‖ < ε → (β t, w) ∈ (L y).target) ∧
      ∀ y x, x ∈ (L y).source → (L y x).1 = β (π x) ∧
        σ x = ((p (β (π x)) j + (L y x).2 ^ n y : ℂ) : OnePoint ℂ) := by
  let F := {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
  letI : Finite F := fixed_disc_central_fibre_finite A hπ c j
  obtain ⟨L, n, hcentre, hdisj, heq⟩ := fixed_disc_disjoint_power_charts A hπ c j
  obtain ⟨V₀, D₀, U, δ, hV₀, hcV₀, hD₀, hj, hU, hcU, hδ, htarget, hexhaust⟩ :=
    fixed_disc_common_chart_neighborhood A hπ c j L fun y ↦
      ⟨(hcentre y).1, (hcentre y).2.1⟩
  let I : Set ℝ := ⋂ y : F, Set.Iio (δ ^ n y)
  have hI : IsOpen I := isOpen_iInter_of_finite fun _ ↦ isOpen_Iio
  have h0 : (0 : ℝ) ∈ I := Set.mem_iInter.mpr fun _ ↦ pow_pos hδ _
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.mp hI 0 h0
  refine ⟨V₀ ∩ β ⁻¹' U, D₀, ε, L, n, hV₀.inter (hU.preimage hβ), ?_,
    hD₀, hj, hε, fun y ↦ (hcentre y).2.2, hdisj, ?_, ?_, heq⟩
  · exact ⟨hcV₀, hcU⟩
  · exact fun x hx ↦ hexhaust x hx.1
  · intro y t ht w hw
    have hnorm : ‖w ^ n y‖ ∈ Metric.ball (0 : ℝ) ε := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        using hw
    have hpow : ‖w ^ n y‖ < δ ^ n y := Set.mem_iInter.mp (hεI hnorm) y
    rw [norm_pow] at hpow
    have hwδ : ‖w‖ < δ := by
      by_contra! hle
      exact (not_lt_of_ge (pow_le_pow_left₀ hδ.le hle _)) hpow
    exact htarget y ⟨ht.2, by simpa only [Metric.mem_ball, dist_zero_right] using hwδ⟩

/-- A homotopy into an inner window that preserves the window lifts to a correspondence
between the connected components of its preimage and those of the full covering. -/
private theorem fixed_disc_inner_cover_components {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] {q : S → T}
    (hcover : IsCoveringMap q) {U : Set T}
    (H : C(unitInterval × T, T)) (hzero : ∀ a, H (0, a) = a)
    (hend : ∀ a, H (1, a) ∈ U)
    (hstay : ∀ t a, a ∈ U → H (t, a) ∈ U) :
    (∀ x : S, ∃ y : q ⁻¹' U, y.val ∈ connectedComponent x) ∧
      ∀ x y : q ⁻¹' U, y.val ∈ connectedComponent x.val ↔ y ∈ connectedComponent x := by
  let A : C(unitInterval × S, T) :=
    ⟨fun z ↦ H (z.1, q z.2),
      H.continuous.comp (continuous_fst.prodMk (hcover.continuous.comp continuous_snd))⟩
  have hA (x : S) : A (0, x) = q ((ContinuousMap.id S) x) := hzero (q x)
  let F := hcover.liftHomotopy A (ContinuousMap.id S) hA
  have hF (t : unitInterval) (x : S) : q (F (t, x)) = H (t, q x) :=
    congrFun (hcover.liftHomotopy_lifts A (ContinuousMap.id S) hA) (t, x)
  have hFzero (x : S) : F (0, x) = x := hcover.liftHomotopy_zero A (ContinuousMap.id S) hA x
  let R (x : S) : q ⁻¹' U := ⟨F (1, x), by
    change q (F (1, x)) ∈ U
    rw [hF 1 x]
    exact hend (q x)⟩
  have hR : Continuous R :=
    (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  refine ⟨fun x ↦ ⟨R x, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · have hc := isPreconnected_range (F.continuous.comp (continuous_id.prodMk
        (continuous_const (y := x))))
    exact hc.subset_connectedComponent ⟨0, hFzero x⟩ ⟨1, rfl⟩
  · have hinner (z : q ⁻¹' U) : R z.val ∈ connectedComponent z := by
      let g (t : unitInterval) : q ⁻¹' U :=
        ⟨F (t, z.val), by
          change q (F (t, z.val)) ∈ U
          rw [hF t z.val]
          exact hstay t (q z.val) z.property⟩
      have hg : Continuous g :=
        (F.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
      exact (isPreconnected_range hg).subset_connectedComponent
        ⟨0, Subtype.ext (hFzero z.val)⟩ ⟨1, rfl⟩
    intro hy
    have hRy : R y.val ∈ connectedComponent (R x.val) :=
      hR.image_connectedComponent_subset x.val ⟨y.val, hy, rfl⟩
    rw [connectedComponent_eq (hinner x), connectedComponent_eq hRy,
      ← connectedComponent_eq (hinner y)]
    exact mem_connectedComponent
  · intro hy
    exact continuous_subtype_val.image_connectedComponent_subset x ⟨y, hy, rfl⟩

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
/-- Radial shrinking of the punctured disc preserves the components of a covering. -/
private theorem fixed_disc_radial_cover_components {S P : Type*}
    [TopologicalSpace S] [TopologicalSpace P] {q : S → P × Punctured}
    (hcover : IsCoveringMap q) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    let U : Set (P × Punctured) := {a | ‖a.2.val‖ < ε}
    (∀ x : S, ∃ y : q ⁻¹' U, y.val ∈ connectedComponent x) ∧
      ∀ x y : q ⁻¹' U, y.val ∈ connectedComponent x.val ↔ y ∈ connectedComponent x := by
  let scale (t : unitInterval) : ℝ := 1 - t.val * (1 - ε / 2)
  have hscale (t : unitInterval) : 0 < scale t ∧ scale t ≤ 1 := by
    have ha : 0 ≤ 1 - ε / 2 := by linarith
    have hb := mul_le_mul_of_nonneg_right t.property.2 ha
    have hc := mul_nonneg t.property.1 ha
    dsimp only [scale]
    constructor <;> linarith
  let z (a : unitInterval × (P × Punctured)) : ℂ := (scale a.1 : ℂ) * a.2.2.val
  have hz (a : unitInterval × (P × Punctured)) : ‖z a‖ = scale a.1 * ‖a.2.2.val‖ := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hscale a.1).1]
  have hle (a : unitInterval × (P × Punctured)) : ‖z a‖ ≤ ‖a.2.2.val‖ := by
    rw [hz]
    exact mul_le_of_le_one_left (norm_nonneg _) (hscale a.1).2
  have hmem (a : unitInterval × (P × Punctured)) : z a ≠ 0 ∧ ‖z a‖ < 1 :=
    ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (hscale a.1).1.ne') a.2.2.property.1,
      (hle a).trans_lt a.2.2.property.2⟩
  have hscaleCont : Continuous scale :=
    continuous_const.sub (continuous_subtype_val.mul continuous_const)
  have hzCont : Continuous z :=
    (Complex.continuous_ofReal.comp (hscaleCont.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  let H : C(unitInterval × (P × Punctured), P × Punctured) :=
    ⟨fun a ↦ (a.2.1, ⟨z a, hmem a⟩),
      (continuous_fst.comp continuous_snd).prodMk (hzCont.subtype_mk _)⟩
  apply fixed_disc_inner_cover_components hcover H
  · intro a
    refine Prod.ext rfl (Subtype.ext ?_)
    change z (0, a) = a.2.val
    simp [z, scale]
  · intro a
    change ‖z (1, a)‖ < ε
    rw [hz]
    have hs : scale 1 = ε / 2 := by
      change 1 - 1 * (1 - ε / 2) = ε / 2
      ring
    rw [hs]
    calc
      ε / 2 * ‖a.2.val‖ ≤ ε / 2 * 1 :=
        mul_le_mul_of_nonneg_left a.2.property.2.le (half_pos hε).le
      _ < ε := by linarith
  · intro t a ha
    exact (hle (t, a)).trans_lt ha

/-- Each nonempty connected clopen inner chart piece selects one full punctured component. -/
private theorem fixed_disc_select_cover_components {S I : Type*} [TopologicalSpace S]
    {U : Set S} (W : I → Set U) (a : I → U)
    (ha : ∀ i, a i ∈ W i) (hclopen : ∀ i, IsClopen (W i))
    (hconn : ∀ i, IsPreconnected (W i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (W i) (W j)))
    (hexhaust : ∀ x : U, ∃ i, x ∈ W i)
    (hreach : ∀ x : S, ∃ y : U, y.val ∈ connectedComponent x)
    (htransport : ∀ x y : U,
      y.val ∈ connectedComponent x.val ↔ y ∈ connectedComponent x) :
    Function.Bijective (fun i ↦ ConnectedComponents.mk (a i).val) ∧
      ∀ i (x : U), x.val ∈ connectedComponent (a i).val ↔ x ∈ W i := by
  have hmem (i : I) (x : U) : x.val ∈ connectedComponent (a i).val ↔ x ∈ W i :=
    (htransport (a i) x).trans
      ⟨fun hx ↦ (hclopen i).connectedComponent_subset (ha i) hx,
        fun hx ↦ (hconn i).subset_connectedComponent (ha i) hx⟩
  refine ⟨⟨?_, ?_⟩, hmem⟩
  · intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (ha i)
      ((hmem j (a i)).mp (ConnectedComponents.coe_eq_coe'.mp hij))
  · intro k
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨y, hy⟩ := hreach x
    obtain ⟨i, hiy⟩ := hexhaust y
    have h₁ := ConnectedComponents.coe_eq_coe'.mpr ((hmem i y).mpr hiy)
    have h₂ := ConnectedComponents.coe_eq_coe'.mpr hy
    exact ⟨i, h₁.symm.trans h₂⟩

/-- A disjoint open chart cover of the inner window gives clopen pieces
in the relative topology, including after removal of the branch locus. -/
private theorem fixed_disc_inner_clopen_partition {S I : Type*} [TopologicalSpace S]
    {U : Set S} (L : I → Set S) (hL : ∀ i, IsOpen (L i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (hexhaust : ∀ x : U, ∃ i, x.val ∈ L i) :
    let K : I → Set U := fun i ↦ Subtype.val ⁻¹' L i
    (∀ i, IsClopen (K i)) ∧ Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      ∀ x : U, ∃ i, x ∈ K i := by
  let K : I → Set U := fun i ↦ Subtype.val ⁻¹' L i
  have hopen (i : I) : IsOpen (K i) := (hL i).preimage continuous_subtype_val
  have hd : Pairwise (fun i j ↦ Disjoint (K i) (K j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj ↦ Set.disjoint_left.mp (hdisj hij) hi hj
  refine ⟨fun i ↦ ⟨?_, hopen i⟩, hd, hexhaust⟩
  have heq : (K i)ᶜ = ⋃ j : {j // j ≠ i}, K j.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hexhaust x
      have hji : j ≠ i := fun he ↦ hx (he ▸ hj)
      exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
    · intro hx hi
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hd j.property) hj hi
  exact isOpen_compl_iff.mp (heq.symm ▸ isOpen_iUnion (fun j ↦ hopen j.val))

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
/-- The punctured inner power chart is path connected over a path connected base. -/
private theorem fixed_disc_inner_power_pathConnected {P : Type*} [TopologicalSpace P]
    [PathConnectedSpace P] {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    PathConnectedSpace {q : P × Disc // q.2.val ≠ 0 ∧ ‖q.2.val ^ n‖ < δ} := by
  let R : ℝ := δ ^ ((n : ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos hδ _
  have hRn : R ^ n = δ := Real.rpow_inv_natCast_pow hδ.le hn.ne'
  have hnorm (z : ℂ) : ‖z‖ < R ↔ ‖z ^ n‖ < δ := by
    rw [norm_pow, ← hRn]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg z) hR.le hn.ne').symm
  have hunit (z : ℂ) (hz : ‖z ^ n‖ < δ) : ‖z‖ < 1 := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [one_pow, ← norm_pow]
    exact hz.trans hδ₁
  let D : Set ℂ := Metric.ball (0 : ℂ) R \ {0}
  have hd (z : ℂ) : z ∈ D ↔ z ≠ 0 ∧ ‖z ^ n‖ < δ := by
    simp only [D, Set.mem_diff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
      hnorm, and_comm]
  letI : PathConnectedSpace D := rf7_puncturedDisc_pathConnected 0 0 R
    (by simpa only [sub_self, norm_zero] using hR)
  let g (q : P × D) : {q : P × Disc // q.2.val ≠ 0 ∧ ‖q.2.val ^ n‖ < δ} :=
    ⟨(q.1, ⟨q.2.val, hunit _ ((hd _).mp q.2.property).2⟩), (hd _).mp q.2.property⟩
  have hg : Function.Surjective g := fun q ↦
    ⟨(q.val.1, ⟨q.val.2.val, (hd _).mpr q.property⟩), rfl⟩
  exact hg.pathConnectedSpace
    ((continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _)

/-- Glue a punctured component to its inner chart when they agree on the overlap.
The chart partition supplies relative openness on both sides of the inner chart. -/
private theorem fixed_disc_fill_clopen {S : Type*} [TopologicalSpace S]
    {P U : Set S} (hP : IsOpen P) (hU : IsOpen U) (hcover : P ∪ U = Set.univ)
    {K : Set P} {L : Set U} (hK : IsClopen K) (hL : IsClopen L)
    (hagree : ∀ (x : S) (hxP : x ∈ P) (hxU : x ∈ U),
      (⟨x, hxP⟩ : P) ∈ K ↔ (⟨x, hxU⟩ : U) ∈ L) :
    IsClopen ((Subtype.val '' K : Set S) ∪ (Subtype.val '' L : Set S)) := by
  refine ⟨?_, (hP.isOpenMap_subtype_val _ hK.2).union (hU.isOpenMap_subtype_val _ hL.2)⟩
  have hcompl :
      ((Subtype.val '' K : Set S) ∪ (Subtype.val '' L : Set S))ᶜ =
        (Subtype.val '' Kᶜ : Set S) ∪ (Subtype.val '' Lᶜ : Set S) := by
    ext x
    have hmem (D : Set S) (M : Set D) :
        x ∈ (Subtype.val '' M : Set S) ↔ ∃ hx : x ∈ D, (⟨x, hx⟩ : D) ∈ M := by
      constructor
      · rintro ⟨⟨y, hy⟩, hm, rfl⟩
        exact ⟨hy, hm⟩
      · rintro ⟨hx, hm⟩
        exact ⟨⟨x, hx⟩, hm, rfl⟩
    change (¬ (x ∈ (Subtype.val '' K : Set S) ∨ x ∈ (Subtype.val '' L : Set S))) ↔
      x ∈ (Subtype.val '' Kᶜ : Set S) ∨ x ∈ (Subtype.val '' Lᶜ : Set S)
    simp only [hmem]
    constructor
    · intro hx
      have hxcover : x ∈ P ∪ U := hcover.symm ▸ Set.mem_univ x
      rcases hxcover with hxP | hxU
      · exact Or.inl ⟨hxP, fun hk ↦ hx (Or.inl ⟨hxP, hk⟩)⟩
      · exact Or.inr ⟨hxU, fun hl ↦ hx (Or.inr ⟨hxU, hl⟩)⟩
    · rintro (⟨hxP, hk⟩ | ⟨hxU, hl⟩) (⟨hyP, hy⟩ | ⟨hyU, hy⟩)
      · exact hk hy
      · exact hk ((hagree x hxP hyU).mpr hy)
      · exact hl ((hagree x hyP hxU).mp hy)
      · exact hl hy
  apply isOpen_compl_iff.mp
  rw [hcompl]
  exact (hP.isOpenMap_subtype_val _ hK.1.isOpen_compl).union
    (hU.isOpenMap_subtype_val _ hL.1.isOpen_compl)

/-- Matching partitions on two open regions give a clopen partition of the space. -/
private theorem fixed_disc_fill_partition {S I : Type*} [TopologicalSpace S]
    {P U : Set S} (hP : IsOpen P) (hU : IsOpen U) (hcover : P ∪ U = Set.univ)
    (K : I → Set P) (L : I → Set U)
    (hK : ∀ i, IsClopen (K i)) (hL : ∀ i, IsClopen (L i))
    (hagree : ∀ (i : I) (x : S) (hxP : x ∈ P) (hxU : x ∈ U),
      (⟨x, hxP⟩ : P) ∈ K i ↔ (⟨x, hxU⟩ : U) ∈ L i)
    (hdisjK : Pairwise (fun i j ↦ Disjoint (K i) (K j)))
    (hdisjL : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (hexhaustK : ∀ x : P, ∃ i, x ∈ K i)
    (hexhaustL : ∀ x : U, ∃ i, x ∈ L i) :
    let W : I → Set S := fun i ↦ (Subtype.val '' K i) ∪ (Subtype.val '' L i)
    (∀ i, IsClopen (W i)) ∧ Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
      ∀ x : S, ∃ i, x ∈ W i := by
  dsimp only
  refine ⟨fun i ↦ fixed_disc_fill_clopen hP hU hcover (hK i) (hL i) (hagree i), ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x (⟨⟨y, hyP⟩, hi, rfl⟩ | ⟨⟨y, hyU⟩, hi, rfl⟩)
    · rintro (⟨⟨z, hzP⟩, hj, hzy⟩ | ⟨⟨z, hzU⟩, hj, hzy⟩)
      · change z = y at hzy
        subst z
        exact Set.disjoint_left.mp (hdisjK hij) hi hj
      · change z = y at hzy
        subst z
        exact Set.disjoint_left.mp (hdisjK hij) hi ((hagree j y hyP hzU).mpr hj)
    · rintro (⟨⟨z, hzP⟩, hj, hzy⟩ | ⟨⟨z, hzU⟩, hj, hzy⟩)
      · change z = y at hzy
        subst z
        exact Set.disjoint_left.mp (hdisjL hij) hi ((hagree j y hzP hyU).mp hj)
      · change z = y at hzy
        subst z
        exact Set.disjoint_left.mp (hdisjL hij) hi hj
  · intro x
    have hx : x ∈ P ∪ U := hcover.symm ▸ Set.mem_univ x
    rcases hx with hxP | hxU
    · obtain ⟨i, hi⟩ := hexhaustK ⟨x, hxP⟩
      exact ⟨i, Or.inl ⟨⟨x, hxP⟩, hi, rfl⟩⟩
    · obtain ⟨i, hi⟩ := hexhaustL ⟨x, hxU⟩
      exact ⟨i, Or.inr ⟨⟨x, hxU⟩, hi, rfl⟩⟩

/-- Realize a filled piece as an open subset of the original source and restrict
the proper projection to that piece. -/
private theorem fixed_disc_filled_projection {S T D : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace D]
    {q : S → T} (hq : IsProperMap q) {V : Set T} (hV : IsOpen V)
    (normalize : V ≃ₜ D) {K : Set (q ⁻¹' V)} (hK : IsClopen K) :
    IsOpen (Subtype.val '' K : Set S) ∧
      ∃ Q : C(↥(Subtype.val '' K : Set S), D), IsProperMap Q ∧
        ∀ x, (normalize.symm (Q x)).val = q x.val := by
  let W : Set S := Subtype.val '' K
  have hW : W ⊆ q ⁻¹' V := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hmem (x : W) : (⟨x.val, hW x.property⟩ : q ⁻¹' V) ∈ K := by
    obtain ⟨y, hy, heq⟩ := x.property
    exact (show y = ⟨x.val, hW x.property⟩ from Subtype.ext heq) ▸ hy
  have himage (x : K) : x.val.val ∈ W := ⟨x.val, x.property, rfl⟩
  let e : W ≃ₜ K :=
    { toFun := fun x ↦ ⟨⟨x.val, hW x.property⟩, hmem x⟩
      invFun := fun x ↦ ⟨x.val.val, himage x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((show Continuous (Subtype.val : W → S) from continuous_subtype_val).subtype_mk
          (fun x ↦ hW x.property)).subtype_mk hmem
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk himage }
  let restrict : K → V := V.restrictPreimage q ∘ Subtype.val
  have hr : IsProperMap restrict := (hq.restrictPreimage V).restrict hK.1
  have hp : IsProperMap (normalize ∘ restrict ∘ e) :=
    normalize.isProperMap.comp (hr.comp e.isProperMap)
  refine ⟨(hV.preimage hq.continuous).isOpenMap_subtype_val _ hK.2,
    ⟨_, hp.continuous⟩, hp, ?_⟩
  intro x
  change (normalize.symm (normalize (restrict (e x)))).val = q x.val
  exact congrArg Subtype.val (normalize.symm_apply_apply _)

private theorem fixed_disc_cover_sheet_count {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [LocallyConnectedSpace S] [ConnectedSpace T]
    {q : S → T} (hcover : IsCoveringMap q) (hproper : IsProperMap q) (a : T) :
    ∃ h : Fintype (ConnectedComponents S),
      letI := h
      (∑ k : ConnectedComponents S,
        Nat.card {x : q ⁻¹' {a} // ConnectedComponents.mk x.val = k}) =
        Nat.card (q ⁻¹' {a}) := by
  classical
  let F : Set S := q ⁻¹' {a}
  letI : CompactSpace F :=
    isCompact_iff_compactSpace.mp (hproper.isCompact_preimage isCompact_singleton)
  letI : DiscreteTopology F := (hcover a).discreteTopology_fiber
  letI : Finite F := finite_of_compact_of_discrete
  let f : F → ConnectedComponents S := fun x ↦ ConnectedComponents.mk x.val
  have hsurj : Function.Surjective f := by
    intro k
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
    have hcl : IsClopen (q '' connectedComponent y) :=
      ⟨hproper.isClosedMap _ isClosed_connectedComponent,
        hcover.isOpenMap _ isOpen_connectedComponent⟩
    have hall : q '' connectedComponent y = Set.univ :=
      hcl.eq_univ ⟨q y, y, mem_connectedComponent, rfl⟩
    have ha : a ∈ q '' connectedComponent y := hall.symm ▸ Set.mem_univ a
    obtain ⟨x, hx, hxa⟩ := ha
    exact ⟨⟨x, hxa⟩, ConnectedComponents.coe_eq_coe'.mpr hx⟩
  letI : Finite (ConnectedComponents S) := Finite.of_surjective f hsurj
  letI := Fintype.ofFinite (ConnectedComponents S)
  refine ⟨inferInstance, ?_⟩
  change (∑ k : ConnectedComponents S, Nat.card {x : F // f x = k}) = Nat.card F
  exact Nat.card_sigma.symm.trans (Nat.card_congr (Equiv.sigmaFiberEquiv f))

private theorem fixed_disc_component_proper_cover {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [LocallyConnectedSpace S]
    {q : S → T} (hcover : IsCoveringMap q) (hproper : IsProperMap q) (y : S) :
    IsProperMap (fun x : connectedComponent y ↦ q x.val) ∧
      IsCoveringMap (fun x : connectedComponent y ↦ q x.val) := by
  let qComponent : connectedComponent y → T := q ∘ Subtype.val
  have hp : IsProperMap qComponent := hproper.restrict isClosed_connectedComponent
  have hl : IsLocalHomeomorph qComponent :=
    hcover.isLocalHomeomorph.comp
      isOpen_connectedComponent.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  refine ⟨hp, isCoveringMap_iff_isCoveringMapOn_univ.mpr ?_⟩
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro a _
    let F : Set S := q ⁻¹' {a}
    letI : CompactSpace F :=
      isCompact_iff_compactSpace.mp (hproper.isCompact_preimage isCompact_singleton)
    letI : DiscreteTopology F := (hcover a).discreteTopology_fiber
    letI : Finite F := finite_of_compact_of_discrete
    exact Finite.of_injective
      (fun x : qComponent ⁻¹' {a} ↦ (⟨x.val.val, x.property⟩ : F))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : F ↦ z.val) h)))
  · exact hl.isLocalHomeomorphOn.mono (Set.subset_univ _)

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
private theorem fixed_disc_product_pi1_cyclic {P : Type*} [TopologicalSpace P]
    [SimplyConnectedSpace P] (a : P × Punctured) :
    IsCyclic (FundamentalGroup (P × Punctured) a) := by
  have hsets : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} = Metric.ball (0 : ℂ) 1 \ {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_diff, Metric.mem_ball, dist_zero_right,
      Set.mem_singleton_iff, and_comm]
  let e : Punctured ≃ₜ ↥(Metric.ball (0 : ℂ) 1 \ {0}) := Homeomorph.setCongr hsets
  letI := rf3_puncturedDisc_pi1_cyclic 0 1 zero_lt_one (e a.2)
  have hc := rf3_homeomorph_pi1_cyclic e.symm (e a.2)
  letI : IsCyclic (FundamentalGroup Punctured a.2) := (e.symm_apply_apply a.2) ▸ hc
  let incl : C(Punctured, P × Punctured) :=
    ⟨fun z ↦ (a.1, z), continuous_const.prodMk continuous_id⟩
  apply isCyclic_of_surjective (FundamentalGroup.map incl a.2)
  intro γ
  obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  let left : Path a.1 a.1 := γ'.map continuous_fst
  let right : Path a.2 a.2 := γ'.map continuous_snd
  refine ⟨.of (.mk right), ?_⟩
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (right.map incl.continuous) = γ.asHom
  rw [← hγ']
  have heq : right.map incl.continuous = (Path.refl a.1).prod right :=
    Path.ext (funext fun _ ↦ rfl)
  rw [heq, ← Path.Homotopic.prod_lift]
  have hleft : Path.Homotopic.Quotient.mk (Path.refl a.1) =
      Path.Homotopic.Quotient.mk left := Quotient.sound
    (SimplyConnectedSpace.paths_homotopic (Path.refl a.1) left)
  rw [hleft]
  exact Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk γ')

/-- An inner power window contains a product neighborhood in normalized coordinates. -/
private theorem fixed_disc_normalized_inner_window [TopologicalSpace B]
    {c : B} {position : B → ℂ} {ρ ε : ℝ} {D : Set (OnePoint ℂ)}
    (hp : Continuous position) (hε : 0 < ε) (hD : IsOpen D)
    (hcD : (position c : OnePoint ℂ) ∈ D) :
    ∃ (U : Set B) (δ : ℝ), IsOpen U ∧ c ∈ U ∧ 0 < δ ∧ δ < 1 ∧
      ∀ t ∈ U, ∀ v : ℂ, ‖v‖ < δ →
        (↑(position t + discNormalizationScale (position c) (position t) ρ v * v) :
          OnePoint ℂ) ∈ D ∧
        ‖discNormalizationScale (position c) (position t) ρ v * v‖ < ε := by
  let a : B × ℂ → ℂ := fun q ↦ (position q.1 - position c) / (ρ : ℂ)
  let d : B × ℂ → ℂ := fun q ↦ 1 + star (a q) * q.2
  let w : B × ℂ → ℂ := fun q ↦
    discNormalizationScale (position c) (position q.1) ρ q.2 * q.2
  have ha : Continuous a := ((hp.comp continuous_fst).sub continuous_const).div_const _
  have hd : Continuous d :=
    continuous_const.add ((Complex.continuous_conj.comp ha).mul continuous_snd)
  have hdc : d (c, 0) ≠ 0 := by simp [d]
  have hw : ContinuousAt w (c, 0) := by
    have hnum : Continuous fun q ↦ (ρ : ℂ) * (1 - (‖a q‖ ^ 2 : ℝ)) :=
      continuous_const.mul (continuous_const.sub
        (Complex.continuous_ofReal.comp (ha.norm.pow 2)))
    exact (hnum.continuousAt.div hd.continuousAt hdc).mul continuous_snd.continuousAt
  have hw0 : w (c, 0) = 0 := mul_zero _
  let z : B × ℂ → OnePoint ℂ := fun q ↦ (↑(position q.1 + w q) : OnePoint ℂ)
  have hz : ContinuousAt z (c, 0) :=
    OnePoint.continuous_coe.continuousAt.comp
      ((hp.comp continuous_fst).continuousAt.add hw)
  have hzc : z (c, 0) ∈ D := by
    change (↑(position c + w (c, 0)) : OnePoint ℂ) ∈ D
    rwa [hw0, add_zero]
  have hn : z ⁻¹' D ∩ w ⁻¹' Metric.ball 0 ε ∈ 𝓝 (c, (0 : ℂ)) :=
    inter_mem (hz.preimage_mem_nhds (hD.mem_nhds hzc))
      (hw.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hw0.symm ▸ Metric.mem_ball_self hε)))
  obtain ⟨O, hOsub, hO, hcO⟩ := mem_nhds_iff.mp hn
  obtain ⟨U, J, hU, hJ, hcU, h0J, hUJ⟩ := isOpen_prod_iff.mp hO _ _ hcO
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp hJ _ h0J
  refine ⟨U, min η (1 / 2), hU, hcU, lt_min hη (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro t ht v hv
  have hvJ : v ∈ J := hηJ (Metric.mem_ball.mpr (by
    rw [dist_zero_right]
    exact hv.trans_le (min_le_left _ _)))
  have h := hOsub (hUJ (show (t, v) ∈ U ×ˢ J from ⟨ht, hvJ⟩))
  exact ⟨h.1, by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using h.2⟩

/-- Choose one contractible base neighborhood inside all the branch chart windows. -/
private theorem fixed_disc_common_base_ball [TopologicalSpace B]
    (hβ : Topology.IsOpenEmbedding β) (c : B) {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (V₀ : Fin r → Set B) (hV₀ : ∀ j, IsOpen (V₀ j)) (hcV₀ : ∀ j, c ∈ V₀ j) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧ (∀ j, V₁ ⊆ V₀ j) ∧
      ContractibleSpace V₁ := by
  let U := V ∩ ⋂ j, V₀ j
  have hU : IsOpen U := hV.inter (isOpen_iInter_of_finite hV₀)
  have hcU : c ∈ U := ⟨hcV, Set.mem_iInter.mpr hcV₀⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (hβ.isOpenMap U hU) (β c) ⟨c, hcU, rfl⟩
  let V₁ := β ⁻¹' Metric.ball (β c) δ
  have hcball : β c ∈ Metric.ball (β c) δ := Metric.mem_ball_self hδ
  have hsub : V₁ ⊆ U := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hball hx
    exact (hβ.injective heq) ▸ hy
  have himage : β '' V₁ = Metric.ball (β c) δ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro z hz
      obtain ⟨x, _, rfl⟩ := hball hz
      exact ⟨x, hz, rfl⟩
  let e₁ : V₁ ≃ₜ ↥(Metric.ball (β c) δ) :=
    (hβ.isEmbedding.homeomorphImage V₁).trans (Homeomorph.setCongr himage)
  refine ⟨V₁, Metric.isOpen_ball.preimage hβ.continuous, hcball, fun x hx ↦ (hsub hx).1,
    fun j x hx ↦ Set.mem_iInter.mp (hsub hx).2 j, ?_⟩
  exact e₁.contractibleSpace_iff.mpr
    ((convex_ball (β c) δ).contractibleSpace ⟨β c, hcball⟩)

/-- Choose one contractible ball so that every normalized inner disc stays in its
branch's power-chart window. -/
private theorem fixed_disc_common_normalized_windows [TopologicalSpace B] [T2Space X]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) (ρ : ℝ)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧ ContractibleSpace V₁ ∧
      ∀ j : Fin r,
        let F := {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
        ∃ (δ : ℝ) (L : F → OpenPartialHomeomorph X (E × ℂ)) (n : F → ℕ),
          0 < δ ∧ δ < 1 ∧ (∀ y, 0 < n y) ∧
          Pairwise (fun y z ↦ Disjoint (L y).source (L z).source) ∧
          (∀ t ∈ V₁, ∀ v : ℂ, ‖v‖ < δ →
            let w := discNormalizationScale (p (β c) j) (p (β t) j) ρ v * v
            (∀ x, π x = t → σ x = (↑(p (β t) j + w) : OnePoint ℂ) →
              ∃ y, x ∈ (L y).source) ∧
            ∀ y u, u ^ n y = w → (β t, u) ∈ (L y).target) ∧
          ∀ y x, x ∈ (L y).source → (L y x).1 = β (π x) ∧
            σ x = ((p (β (π x)) j + (L y x).2 ^ n y : ℂ) : OnePoint ℂ) := by
  classical
  have hcharts := fun j : Fin r ↦ fixed_disc_inner_power_windows A hβ.continuous hπ c j
  simp only at hcharts
  choose V₀ D₀ ε L n hV₀ hcV₀ hD₀ hcD₀ hε hn hdisj hexhaust htarget hchart using hcharts
  have hp (j : Fin r) : Continuous (fun t : B ↦ p (β t) j) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc := (A.branch_analytic (β t) ⟨t, rfl⟩).continuousAt.comp hβ.continuous.continuousAt
    exact (continuous_apply j).continuousAt.comp hc
  have hwindows := fun j : Fin r ↦
    fixed_disc_normalized_inner_window (ρ := ρ) (hp j) (hε j) (hD₀ j) (hcD₀ j)
  choose U δ hU hcU hδ hδ₁ hwindow using hwindows
  obtain ⟨V₁, hV₁, hcV₁, hsub, hwin, hcontract⟩ := fixed_disc_common_base_ball hβ c hV hcV
    (fun j ↦ V₀ j ∩ U j) (fun j ↦ (hV₀ j).inter (hU j)) (fun j ↦ ⟨hcV₀ j, hcU j⟩)
  refine ⟨V₁, hV₁, hcV₁, hsub, hcontract, fun j ↦
    ⟨δ j, L j, n j, hδ j, hδ₁ j, hn j, hdisj j, ?_, hchart j⟩⟩
  intro t ht v hv
  obtain ⟨hz, hw⟩ := hwindow j t (hwin j ht).2 v hv
  refine ⟨?_, ?_⟩
  · intro x hx hσ
    exact hexhaust j x (hx ▸ (hwin j ht).1) (hσ.symm ▸ hz)
  · intro y u hu
    exact htarget j y t (hwin j ht).1 u (hu.symm ▸ hw)

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
/-- In normalized coordinates the inner chart is the restriction of the power projection. -/
private theorem fixed_disc_inner_chart_model [TopologicalSpace B]
    {V : Set B} {centre : ℂ} {position : B → ℂ} {ρ δ : ℝ} {n : ℕ}
    (N : (↥V × Disc) ≃ₜ
      ↥(V ×ˢ (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)))
    (hN : ∀ q, (N q).val = (q.1.val, ((position q.1.val +
        discNormalizationScale centre (position q.1.val) ρ q.2.val * q.2.val : ℂ) :
          OnePoint ℂ)))
    (U : (↥V × Disc) ≃ₜ {q : ↥V × ℂ // ‖position q.1.val + q.2 ^ n - centre‖ < ρ})
    (hU : ∀ q, (U q).val.1 = q.1)
    (hpow : ∀ q, (U q).val.2 ^ n =
      discNormalizationScale centre (position q.1.val) ρ (q.2.val ^ n) * q.2.val ^ n)
    (hn : 0 < n) (hβ : Continuous β) (hβinj : Function.Injective β)
    (hπ : Continuous π)
    (L : OpenPartialHomeomorph X (E × ℂ))
    (hchart : ∀ x ∈ L.source, (L x).1 = β (π x) ∧
      σ x = ((position (π x) + (L x).2 ^ n : ℂ) : OnePoint ℂ))
    (htarget : ∀ (t : ↥V) (v : ℂ), ‖v‖ < δ →
      ∀ u, u ^ n = discNormalizationScale centre (position t.val) ρ v * v →
        (β t.val, u) ∈ L.target) :
    let T : Set (B × OnePoint ℂ) := V ×ˢ
      (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)
    let S : Set X := (fun x ↦ (π x, σ x)) ⁻¹' T
    let Q : S → ↥V × Disc := fun x ↦ N.symm ⟨(π x.val, σ x.val), x.property⟩
    let M : Set (↥V × Disc) := {q | ‖q.2.val ^ n‖ < δ}
    let W : Set S := {x | x.val ∈ L.source ∧ ‖(Q x).2.val‖ < δ}
    ∃ F : M ≃ₜ W, ∀ q, Q (F q).val = filledProjection ↥V hn q.val := by
  dsimp only
  let T : Set (B × OnePoint ℂ) := V ×ˢ
    (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)
  let S : Set X := (fun x ↦ (π x, σ x)) ⁻¹' T
  let Q : S → ↥V × Disc := fun x ↦ N.symm ⟨(π x.val, σ x.val), x.property⟩
  let M : Set (↥V × Disc) := {q | ‖q.2.val ^ n‖ < δ}
  let W : Set S := {x | x.val ∈ L.source ∧ ‖(Q x).2.val‖ < δ}
  let coord (q : M) : E × ℂ := (β (U q.val).val.1.val, (U q.val).val.2)
  have hcoord (q : M) : coord q ∈ L.target := by
    change (β (U q.val).val.1.val, (U q.val).val.2) ∈ L.target
    rw [hU q.val]
    exact htarget q.val.1 (q.val.2.val ^ n) q.property _ (hpow q.val)
  have hsource (q : M) : L.symm (coord q) ∈ L.source := L.map_target (hcoord q)
  have heqn (q : M) : (π (L.symm (coord q)), σ (L.symm (coord q))) =
      (N (filledProjection ↥V hn q.val)).val := by
    obtain ⟨hb, hs⟩ := hchart _ (hsource q)
    rw [L.right_inv (hcoord q)] at hb hs
    have ht : π (L.symm (coord q)) = q.val.1.val := by
      apply hβinj
      rw [← hb]
      exact congrArg (fun t : ↥V ↦ β t.val) (hU q.val)
    rw [hN, hs, ht]
    exact Prod.ext rfl (congrArg (fun z : ℂ ↦
      ((position q.val.1.val + z : ℂ) : OnePoint ℂ)) (hpow q.val))
  let J (q : M) : S := ⟨L.symm (coord q), by
    change (π (L.symm (coord q)), σ (L.symm (coord q))) ∈ T
    rw [heqn q]
    exact (N (filledProjection ↥V hn q.val)).property⟩
  have hJ (q : M) : Q (J q) = filledProjection ↥V hn q.val :=
    (congrArg N.symm (Subtype.ext (heqn q))).trans (N.symm_apply_apply _)
  let F (q : M) : W := ⟨J q, hsource q, by rw [hJ]; exact q.property⟩
  let rootTarget (x : W) : {q : ↥V × ℂ // ‖position q.1.val + q.2 ^ n - centre‖ < ρ} :=
    ⟨(⟨π x.val.val, x.val.property.1⟩, (L x.val.val).2), by
      obtain ⟨z, hz, heq⟩ := x.val.property.2
      have h := ((hchart x.val.val x.property.1).2).symm.trans heq.symm
      change ‖position (π x.val.val) + (L x.val.val).2 ^ n - centre‖ < ρ
      rw [OnePoint.coe_injective h]
      exact (dist_eq_norm z centre) ▸ (Metric.mem_ball.mp hz)⟩
  have hEq (x : W) : filledProjection ↥V hn (U.symm (rootTarget x)) = Q x.val := by
    apply N.injective
    apply Subtype.ext
    have ht := hU (U.symm (rootTarget x))
    rw [U.apply_symm_apply] at ht
    have hw := hpow (U.symm (rootTarget x))
    rw [U.apply_symm_apply] at hw
    rw [hN]
    change (_, _) = (N (N.symm _)).val
    rw [N.apply_symm_apply]
    refine Prod.ext (congrArg Subtype.val ht.symm) ?_
    change ((position (U.symm (rootTarget x)).1.val +
      discNormalizationScale centre (position (U.symm (rootTarget x)).1.val) ρ
        ((U.symm (rootTarget x)).2.val ^ n) * (U.symm (rootTarget x)).2.val ^ n : ℂ) :
          OnePoint ℂ) = σ x.val.val
    rw [← hw, ← ht]
    exact (hchart x.val.val x.property.1).2.symm
  let G (x : W) : M := ⟨U.symm (rootTarget x), by
    change ‖(filledProjection ↥V hn (U.symm (rootTarget x))).2.val‖ < δ
    rw [hEq]
    exact x.property.2⟩
  have hroot (x : W) : coord (G x) = L x.val.val := by
    change (β (U (U.symm (rootTarget x))).val.1.val, (U (U.symm (rootTarget x))).val.2) =
      L x.val.val
    rw [U.apply_symm_apply]
    exact Prod.ext (hchart x.val.val x.property.1).1.symm rfl
  have hFG (x : W) : F (G x) = x :=
    Subtype.ext (Subtype.ext ((congrArg L.symm (hroot x)).trans (L.left_inv x.property.1)))
  have hGF (q : M) : G (F q) = q := by
    have hlocal : L (F q).val.val = coord q := L.right_inv (hcoord q)
    have hb : β (π (F q).val.val) = (L (F q).val.val).1 :=
      (hchart _ (F q).property.1).1.symm
    rw [hlocal] at hb
    have ht : π (F q).val.val = (U q.val).val.1.val := hβinj hb
    have hrootCoordinate : (L (F q).val.val).2 = (coord q).2 :=
      congrArg (fun z : E × ℂ ↦ z.2) hlocal
    have hr : rootTarget (F q) = U q.val := by
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext ht
      · exact hrootCoordinate
    apply Subtype.ext
    change U.symm (rootTarget (F q)) = q.val
    rw [hr, U.symm_apply_apply]
  have hcoordCont : Continuous coord := by
    have hsub : Continuous (fun q : M ↦ (U q.val).val) :=
      continuous_subtype_val.comp (U.continuous.comp continuous_subtype_val)
    exact (hβ.comp (continuous_subtype_val.comp (continuous_fst.comp hsub))).prodMk
      (continuous_snd.comp hsub)
  have hFcont : Continuous F :=
    ((L.symm.continuousOn.comp_continuous hcoordCont hcoord).subtype_mk _).subtype_mk _
  have hxCont : Continuous (fun x : W ↦ x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hchartCont : Continuous (fun x : W ↦ L x.val.val) :=
    L.continuousOn.comp_continuous hxCont (fun x : W ↦ x.property.1)
  have hrootCont : Continuous rootTarget :=
    (((hπ.comp hxCont).subtype_mk _).prodMk (continuous_snd.comp hchartCont)).subtype_mk _
  have hGcont : Continuous G := (U.symm.continuous.comp hrootCont).subtype_mk _
  exact ⟨{ toFun := F, invFun := G, left_inv := hGF,
           right_inv := hFG, continuous_toFun := hFcont, continuous_invFun := hGcont }, hJ⟩


private theorem fixed_disc_assemble_branch_pieces [TopologicalSpace B]
    (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    (V₁ : Set B) (m : Fin r → ℕ) (W : ∀ j, Fin (m j) → Set X)
    (hW : ∀ j k, IsOpen (W j k) ∧ Nonempty
      (NormalizedDiscCover V₁ (p (β c) j) (fun t ↦ p (β t) j) ρ (W j k) π σ))
    (hdisj : ∀ j, Pairwise (fun k k' ↦ Disjoint (W j k) (W j k')))
    (hdisc : ∀ j k x, x ∈ W j k →
      ∃ z : ℂ, σ x = (z : OnePoint ℂ) ∧ dist z (p (β c) j) < ρ)
    (hcov : ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
      dist z (p (β c) j) < ρ → ∃ k, x ∈ W j k) :
    ∃ (m : ℕ) (idx : Fin m → Fin r) (W : Fin m → Set X),
      (∀ k, IsOpen (W k) ∧ Nonempty
        (NormalizedDiscCover V₁ (p (β c) (idx k)) (fun t ↦ p (β t) (idx k))
          ρ (W k) π σ)) ∧
      Pairwise (fun k k' ↦ Disjoint (W k) (W k')) ∧
      ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k := by
  classical
  let I := Σ j : Fin r, Fin (m j)
  let ee := Fintype.equivFin I
  have hd : Pairwise (fun a b : I ↦ Disjoint (W a.1 a.2) (W b.1 b.2)) := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ hne
    by_cases hj : j = j'
    · subst j'
      exact hdisj j (fun h ↦ hne (congrArg (Sigma.mk j) h))
    · refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
      obtain ⟨z, hz, hd₁⟩ := hdisc j k x hx
      obtain ⟨z', hz', hd₂⟩ := hdisc j' k' x hx'
      have heq := OnePoint.coe_injective (hz.symm.trans hz')
      subst z'
      have ht := dist_triangle (p (β c) j) z (p (β c) j')
      rw [dist_comm (p (β c) j) z, dist_eq_norm] at ht
      linarith [hsep j j' hj]
  refine ⟨Fintype.card I, fun k ↦ (ee.symm k).1, fun k ↦ W (ee.symm k).1 (ee.symm k).2,
    fun k ↦ hW (ee.symm k).1 (ee.symm k).2, ?_, ?_⟩
  · intro k k' hk
    exact hd (fun h ↦ hk (ee.symm.injective h))
  · intro x hx j z hz hzdisc
    obtain ⟨k, hk⟩ := hcov x hx j z hz hzdisc
    refine ⟨ee ⟨j, k⟩, ?_⟩
    change (ee.symm (ee ⟨j, k⟩)).1 = j ∧
      x ∈ W (ee.symm (ee ⟨j, k⟩)).1 (ee.symm (ee ⟨j, k⟩)).2
    rw [ee.symm_apply_apply]
    exact ⟨rfl, hk⟩

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
/-- Transport the covering of the punctured fixed disc into normalized coordinates. -/
private theorem fixed_disc_normalized_covering [TopologicalSpace B]
    {V : Set B} {centre : ℂ} {position : B → ℂ} {ρ : ℝ}
    (N : (↥V × Disc) ≃ₜ
      ↥(V ×ˢ (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)))
    (hparameter : ∀ a, (N a).val.1 = a.1.val)
    (hcentre : ∀ t : V, (N (t, ⟨0, by norm_num⟩)).val.2 = (position t.val : OnePoint ℂ))
    {g : X → B × OnePoint ℂ} (hg : IsProperMap g)
    (hcover : IsCoveringMap
      ({q : B × OnePoint ℂ | q.1 ∈ V ∧ ∃ z : ℂ, q.2 = (z : OnePoint ℂ) ∧
        dist z centre < ρ ∧ z ≠ position q.1}.restrictPreimage g)) :
    let T : Set (B × OnePoint ℂ) := V ×ˢ
      (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)
    let Q : C(↥(g ⁻¹' T), ↥V × Disc) :=
      ⟨N.symm ∘ T.restrictPreimage g, N.symm.continuous.comp
        ((hg.restrictPreimage T).continuous)⟩
    IsProperMap Q ∧ IsCoveringMap (restrictProjection Q) := by
  dsimp only
  let T : Set (B × OnePoint ℂ) := V ×ˢ
    (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)
  let R : Set (B × OnePoint ℂ) := {q | q.1 ∈ V ∧ ∃ z : ℂ, q.2 = (z : OnePoint ℂ) ∧
    dist z centre < ρ ∧ z ≠ position q.1}
  let Q : C(↥(g ⁻¹' T), ↥V × Disc) :=
    ⟨N.symm ∘ T.restrictPreimage g, N.symm.continuous.comp (hg.restrictPreimage T).continuous⟩
  change IsProperMap Q ∧ IsCoveringMap (restrictProjection Q)
  have hR (a : ↥V × Disc) : (N a).val ∈ R ↔ a.2.val ≠ 0 := by
    obtain ⟨ht, z, hz, heq⟩ := (N a).property
    have hp := hparameter a
    have hzero : (N a).val.2 = (position a.1.val : OnePoint ℂ) ↔ a.2.val = 0 := by
      rw [← hcentre a.1]
      constructor
      · intro h
        let b : ↥V × Disc := (a.1, ⟨0, by norm_num⟩)
        have he : N a = N b := by
          apply Subtype.ext
          apply Prod.ext
          · exact hp.trans (hparameter b).symm
          · exact h
        exact congrArg (fun x : ↥V × Disc ↦ x.2.val) (N.injective he)
      · intro h
        have he : a = (a.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext h)
        exact congrArg (fun x : ↥V × Disc ↦ (N x).val.2) he
    constructor
    · rintro ⟨_, w, hw, _, hne⟩ ha
      exact hne ((OnePoint.coe_injective (hw.symm.trans (hzero.mpr ha))).trans
        (congrArg position hp.symm))
    · intro ha
      refine ⟨ht, z, heq.symm, hz, fun he ↦ ha (hzero.mp ?_)⟩
      rw [← hp, ← he]
      exact heq.symm
  have hRT : R ⊆ T := by
    rintro q ⟨ht, z, hz, hd, _⟩
    exact ⟨ht, z, hd, hz.symm⟩
  have hmem (x : ↥(g ⁻¹' T)) : g x.val ∈ R ↔ (Q x).2.val ≠ 0 := by
    have hh : (N (Q x)).val = g x.val := congrArg Subtype.val (N.apply_symm_apply _)
    rw [← hh]
    exact hR (Q x)
  let E₁ : NonzeroPreimage Q ≃ₜ ↥(g ⁻¹' R) :=
    { toFun := fun x ↦ ⟨x.val.val, (hmem x.val).mpr x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, hRT x.property⟩, (hmem _).mp x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let E₂ : R ≃ₜ (↥V × Punctured) :=
    { toFun := fun x ↦
        let a := N.symm ⟨x.val, hRT x.property⟩
        (a.1, ⟨a.2.val, (hR a).mp (by rw [N.apply_symm_apply]; exact x.property), a.2.property⟩)
      invFun := fun a ↦
        let b : ↥V × Disc := (a.1, ⟨a.2.val, a.2.property.2⟩)
        ⟨(N b).val, (hR b).mpr a.2.property.1⟩
      left_inv := fun x ↦ by
        let a := N.symm ⟨x.val, hRT x.property⟩
        apply Subtype.ext
        change (N a).val = x.val
        exact congrArg Subtype.val (N.apply_symm_apply ⟨x.val, hRT x.property⟩)
      right_inv := fun a ↦ by
        let b : ↥V × Disc := (a.1, ⟨a.2.val, a.2.property.2⟩)
        have he := N.symm_apply_apply b
        apply Prod.ext
        · change (N.symm (N b)).1 = b.1
          exact congrArg (fun q : ↥V × Disc ↦ q.1) he
        · apply Subtype.ext
          change (N.symm (N b)).2.val = b.2.val
          exact congrArg (fun q : ↥V × Disc ↦ q.2.val) he
      continuous_toFun := by
        have hn : Continuous (fun x : R ↦ N.symm ⟨x.val, hRT x.property⟩) :=
          N.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
        exact (continuous_fst.comp hn).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp hn)).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp (N.continuous.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _ }
  refine ⟨N.symm.isProperMap.comp (hg.restrictPreimage T), ?_⟩
  exact ((hcover.comp_homeomorph E₁).homeomorph_comp E₂)

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
/-- Put the proper projection, punctured covering and inner power charts over
the same normalized fixed disc. -/
private theorem fixed_disc_normalized_branch_data [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space X]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧ ContractibleSpace V₁ ∧
      ∀ j : Fin r,
        let F := {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
        let centre := p (β c) j
        let position := fun t ↦ p (β t) j
        let T : Set (B × OnePoint ℂ) := V₁ ×ˢ
          (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)
        let S := (fun x ↦ (π x, σ x)) ⁻¹' T
        ∃ (Q : C(↥S, ↥V₁ × Disc)) (δ : ℝ)
          (L : F → OpenPartialHomeomorph X (E × ℂ)) (n : F → ℕ),
          IsProperMap Q ∧ IsCoveringMap (restrictProjection Q) ∧
          (∀ x, (Q x).1.val = π x.val) ∧
          (∀ x, σ x.val = ((position (Q x).1.val +
            discNormalizationScale centre (position (Q x).1.val) ρ (Q x).2.val *
              (Q x).2.val : ℂ) : OnePoint ℂ)) ∧
          0 < δ ∧ δ < 1 ∧
          Pairwise (fun y z ↦ Disjoint (L y).source (L z).source) ∧
          (∀ x : S, ‖(Q x).2.val‖ < δ → ∃ y, x.val ∈ (L y).source) ∧
          ∀ y : F, ∃ hn : 0 < n y,
            ∃ H : {q : ↥V₁ × Disc // ‖q.2.val ^ n y‖ < δ} ≃ₜ
                {x : S // x.val ∈ (L y).source ∧ ‖(Q x).2.val‖ < δ},
              ∀ q, Q (H q).val = filledProjection ↥V₁ hn q.val := by
  obtain ⟨V₁, hV₁, hcV₁, hsub, hcontract, hwindows⟩ :=
    fixed_disc_common_normalized_windows A hβ hπ c ρ hV hcV
  refine ⟨V₁, hV₁, hcV₁, hsub, hcontract, ?_⟩
  intro j
  let centre := p (β c) j
  let position : B → ℂ := fun t ↦ p (β t) j
  have hp : Continuous position := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc := (A.branch_analytic (β t) ⟨t, rfl⟩).continuousAt.comp hβ.continuous.continuousAt
    exact (continuous_apply j).continuousAt.comp hc
  have hs (t : B) (ht : t ∈ V₁) : ‖position t - centre‖ < ρ / 2 :=
    hsmall t (hsub ht) j
  obtain ⟨N, hN⟩ := fixed_disc_target_normalization hρ hp.continuousOn hs
  have hparam (q : ↥V₁ × Disc) : (N q).val.1 = q.1.val :=
    congrArg Prod.fst (hN q)
  have hcentre (t : V₁) :
      (N (t, ⟨0, by norm_num⟩)).val.2 = (position t.val : OnePoint ℂ) := by
    simpa only [mul_zero, add_zero] using congrArg Prod.snd (hN (t, ⟨0, by norm_num⟩))
  have hg := family_projection_isProperMap A hπ
  have hcover := fixed_disc_punctured_isCoveringMap A hβ hπ c hρ hsep
    (fun t ht k ↦ hsmall t (hsub ht) k) j
  obtain ⟨hproper, hcov⟩ := fixed_disc_normalized_covering N hparam hcentre hg hcover
  obtain ⟨δ, L, n, hδ, hδ₁, hn, hdisj, hexhaust, hchart⟩ := hwindows j
  let T : Set (B × OnePoint ℂ) := V₁ ×ˢ
    (((↑) : ℂ → OnePoint ℂ) '' Metric.ball centre ρ)
  let g : X → B × OnePoint ℂ := fun x ↦ (π x, σ x)
  let Q : C(↥(g ⁻¹' T), ↥V₁ × Disc) :=
    ⟨N.symm ∘ T.restrictPreimage g, N.symm.continuous.comp (hg.restrictPreimage T).continuous⟩
  have hformula (x : ↥(g ⁻¹' T)) :
      g x.val = ((Q x).1.val, ((position (Q x).1.val +
        discNormalizationScale centre (position (Q x).1.val) ρ (Q x).2.val *
          (Q x).2.val : ℂ) : OnePoint ℂ)) := by
    have he := congrArg Subtype.val (N.apply_symm_apply (T.restrictPreimage g x))
    exact he.symm.trans (hN (Q x))
  have hπQ (x : ↥(g ⁻¹' T)) : (Q x).1.val = π x.val :=
    (congrArg Prod.fst (hformula x)).symm
  have hσQ (x : ↥(g ⁻¹' T)) := congrArg Prod.snd (hformula x)
  refine ⟨Q, δ, L, n, hproper, hcov, hπQ, hσQ, hδ, hδ₁, hdisj, ?_, ?_⟩
  · intro x hx
    exact (hexhaust (Q x).1.val (Q x).1.property (Q x).2.val hx).1 x.val
      (hπQ x).symm (hσQ x)
  · intro y
    obtain ⟨U, hU, hpow⟩ := disc_root_unnormalization_step hρ (hn y) hp.continuousOn hs
    refine ⟨hn y, fixed_disc_inner_chart_model N hN U hU hpow (hn y)
      hβ.continuous hβ.injective hπ.continuous (L y) (hchart y) ?_⟩
    intro t v hv u hu
    exact (hexhaust t.val t.property v hv).2 y u hu

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
/-- Match the inner power charts with the components of the full punctured covering. -/
private theorem fixed_disc_match_inner_components {S P I : Type*}
    [TopologicalSpace S] [TopologicalSpace P] [PathConnectedSpace P]
    (Q : C(S, P × Disc)) (hcover : IsCoveringMap (restrictProjection Q))
    (L : I → Set S) (hL : ∀ i, IsOpen (L i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hexhaust : ∀ x, ‖(Q x).2.val‖ < δ → ∃ i, x ∈ L i)
    (hchart : ∀ i, ∃ (n : ℕ) (hn : 0 < n),
      ∃ H : {q : P × Disc // ‖q.2.val ^ n‖ < δ} ≃ₜ
          {x : S // x ∈ L i ∧ ‖(Q x).2.val‖ < δ},
        ∀ q, Q (H q).val = filledProjection P hn q.val) :
    let U : Set (NonzeroPreimage Q) := {x | ‖(Q x.val).2.val‖ < δ}
    ∃ a : I → U,
      Function.Bijective (fun i ↦ ConnectedComponents.mk (a i).val) ∧
      ∀ i (x : U), x.val ∈ connectedComponent (a i).val ↔ x.val.val ∈ L i := by
  classical
  let U : Set (NonzeroPreimage Q) := {x | ‖(Q x.val).2.val‖ < δ}
  let L' : I → Set (NonzeroPreimage Q) := fun i ↦ Subtype.val ⁻¹' L i
  let K : I → Set U := fun i ↦ Subtype.val ⁻¹' L' i
  obtain ⟨hcl, hd, hall⟩ := fixed_disc_inner_clopen_partition L'
    (fun i ↦ (hL i).preimage continuous_subtype_val)
    (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (hdisj hij) hx hy)
    (fun x : U ↦ hexhaust x.val.val x.property)
  have hconn (i : I) : IsPathConnected (K i) := by
    obtain ⟨n, hn, H, hH⟩ := hchart i
    let D := {q : P × Disc // q.2.val ≠ 0 ∧ ‖q.2.val ^ n‖ < δ}
    letI : PathConnectedSpace D := fixed_disc_inner_power_pathConnected hn hδ hδ₁
    let e (q : D) : {q : P × Disc // ‖q.2.val ^ n‖ < δ} := ⟨q.val, q.property.2⟩
    let g (q : D) : U :=
      ⟨⟨(H (e q)).val, by
        rw [hH]
        exact pow_ne_zero _ q.property.1⟩, (H (e q)).property.2⟩
    have hg : Continuous g :=
      ((continuous_subtype_val.comp (H.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _).subtype_mk _
    have hrange : Set.range g = K i := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact (H (e q)).property.1
      · intro hx
        let y : {x : S // x ∈ L i ∧ ‖(Q x).2.val‖ < δ} :=
          ⟨x.val.val, hx, x.property⟩
        let q := H.symm y
        have he : H q = y := H.apply_symm_apply y
        have hq : q.val.2.val ≠ 0 := by
          intro hz
          have hf := hH q
          rw [he] at hf
          have hnz : (Q y.val).2.val ≠ 0 := x.val.property
          apply hnz
          exact (congrArg (fun v : P × Disc ↦ v.2.val) hf).trans (by
            change q.val.2.val ^ n = 0
            rw [hz, zero_pow hn.ne'])
        refine ⟨⟨q.val, hq, q.property⟩, Subtype.ext (Subtype.ext ?_)⟩
        change (H q).val = y.val
        exact congrArg (fun w : {x : S // x ∈ L i ∧ ‖(Q x).2.val‖ < δ} ↦ w.val) he
    rw [← hrange]
    exact isPathConnected_range hg
  let a (i : I) : U := (hconn i).nonempty.choose
  have ha (i : I) : a i ∈ K i := (hconn i).nonempty.choose_spec
  obtain ⟨hreach, htransport⟩ := fixed_disc_radial_cover_components hcover hδ hδ₁
  exact ⟨a, fixed_disc_select_cover_components K a ha hcl
    (fun i ↦ (hconn i).isConnected.isPreconnected) hd hall hreach htransport⟩

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
/-- Glue the matched punctured and inner pieces while retaining their membership tests. -/
private theorem fixed_disc_matched_fill_partition {S P I : Type*}
    [TopologicalSpace S] [TopologicalSpace P]
    (Q : C(S, P × Disc)) [LocallyConnectedSpace (NonzeroPreimage Q)]
    (L : I → Set S) (hL : ∀ i, IsOpen (L i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    {δ : ℝ} (hδ : 0 < δ)
    (hexhaust : ∀ x, ‖(Q x).2.val‖ < δ → ∃ i, x ∈ L i)
    (a : I → {x : NonzeroPreimage Q | ‖(Q x.val).2.val‖ < δ})
    (ha : Function.Bijective (fun i ↦ ConnectedComponents.mk (a i).val))
    (hmatch : ∀ i (x : {x : NonzeroPreimage Q | ‖(Q x.val).2.val‖ < δ}),
      x.val ∈ connectedComponent (a i).val ↔ x.val.val ∈ L i) :
    ∃ W : I → Set S, (∀ i, IsClopen (W i)) ∧
      Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ (∀ x, ∃ i, x ∈ W i) ∧
      (∀ i (x : NonzeroPreimage Q), x.val ∈ W i ↔ x ∈ connectedComponent (a i).val) ∧
      ∀ i x, ‖(Q x).2.val‖ < δ → (x ∈ W i ↔ x ∈ L i) := by
  let U : Set S := {x | ‖(Q x).2.val‖ < δ}
  let K : I → Set (NonzeroPreimage Q) := fun i ↦ connectedComponent (a i).val
  let M : I → Set U := fun i ↦ Subtype.val ⁻¹' L i
  have hc : Continuous (fun x ↦ (Q x).2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp Q.continuous)
  have hP : IsOpen {x : S | (Q x).2.val ≠ 0} :=
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage hc
  have hU : IsOpen U := isOpen_lt hc.norm continuous_const
  have hall : {x : S | (Q x).2.val ≠ 0} ∪ U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : (Q x).2.val = 0
    · exact Or.inr (by simpa only [U, Set.mem_setOf_eq, hx, norm_zero] using hδ)
    · exact Or.inl hx
  obtain ⟨hM, hdM, heM⟩ := fixed_disc_inner_clopen_partition (U := U) L hL hdisj
    (fun x ↦ hexhaust x.val x.property)
  have hK (i : I) : IsClopen (K i) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hdK : Pairwise (fun i j ↦ Disjoint (K i) (K j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj ↦ hij (ha.injective ?_)
    exact (ConnectedComponents.coe_eq_coe'.mpr hi).symm.trans
      (ConnectedComponents.coe_eq_coe'.mpr hj)
  have heK (x : NonzeroPreimage Q) : ∃ i, x ∈ K i := by
    obtain ⟨i, hi⟩ := ha.surjective (ConnectedComponents.mk x)
    exact ⟨i, ConnectedComponents.coe_eq_coe'.mp hi.symm⟩
  have hagree (i : I) (x : S) (hxP : (Q x).2.val ≠ 0) (hxU : x ∈ U) :
      (⟨x, hxP⟩ : NonzeroPreimage Q) ∈ K i ↔ (⟨x, hxU⟩ : U) ∈ M i :=
    hmatch i ⟨⟨x, hxP⟩, hxU⟩
  obtain ⟨hW, hdW, heW⟩ :=
    fixed_disc_fill_partition hP hU hall K M hK hM hagree hdK hdM heK heM
  let W (i : I) : Set S := Subtype.val '' K i ∪ Subtype.val '' M i
  refine ⟨W, hW, hdW, heW, ?_, ?_⟩
  · intro i x
    constructor
    · rintro (⟨y, hy, he⟩ | ⟨⟨y, hyU⟩, hy, he⟩)
      · exact (Subtype.ext he : y = x) ▸ hy
      · change y = x.val at he
        subst y
        exact (hagree i x.val x.property hyU).mpr hy
    · exact fun hx ↦ Or.inl ⟨x, hx, rfl⟩
  · intro i x hx
    constructor
    · rintro (⟨⟨y, hyP⟩, hy, he⟩ | ⟨⟨y, hyU⟩, hy, he⟩)
      · change y = x at he
        subst y
        exact (hagree i x hyP hx).mp hy
      · change y = x at he
        subst y
        exact hy
    · exact fun hl ↦ Or.inr ⟨⟨x, hx⟩, hl, rfl⟩

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
/-- The power chart computes every fibre of the filled piece over the inner disc. -/
private theorem fixed_disc_inner_fibre_equiv {S P : Type*} [TopologicalSpace S]
    [TopologicalSpace P] (Q : C(S, P × Disc)) (L W : Set S)
    {δ : ℝ} {n : ℕ} (hn : 0 < n)
    (hmatch : ∀ x, ‖(Q x).2.val‖ < δ → (x ∈ W ↔ x ∈ L))
    (H : {q : P × Disc // ‖q.2.val ^ n‖ < δ} ≃ₜ
        {x : S // x ∈ L ∧ ‖(Q x).2.val‖ < δ})
    (hH : ∀ q, Q (H q).val = filledProjection P hn q.val)
    (b : P × Disc) (hb : ‖b.2.val‖ < δ) :
    Nonempty ({x : W // Q x.val = b} ≃ {q : P × Disc // filledProjection P hn q = b}) := by
  let fromModel (q : {q : P × Disc // filledProjection P hn q = b}) :
      {x : W // Q x.val = b} := by
    have hq : ‖q.val.2.val ^ n‖ < δ := by
      change ‖(filledProjection P hn q.val).2.val‖ < δ
      rw [q.property]
      exact hb
    let z := H ⟨q.val, hq⟩
    exact ⟨⟨z.val, (hmatch z.val z.property.2).mpr z.property.1⟩,
      (hH ⟨q.val, hq⟩).trans q.property⟩
  refine ⟨(Equiv.ofBijective fromModel ⟨?_, ?_⟩).symm⟩
  · intro q q' h
    apply Subtype.ext
    have hz := congrArg (fun x : {x : W // Q x.val = b} ↦ x.val.val) h
    exact congrArg (fun v : {v : P × Disc // ‖v.2.val ^ n‖ < δ} ↦ v.val)
      (H.injective (Subtype.ext hz))
  · intro x
    have hx : ‖(Q x.val.val).2.val‖ < δ := by rw [x.property]; exact hb
    let z : {x : S // x ∈ L ∧ ‖(Q x).2.val‖ < δ} :=
      ⟨x.val.val, (hmatch _ hx).mp x.val.property, hx⟩
    let q := H.symm z
    have hz : H q = z := H.apply_symm_apply z
    have hq : filledProjection P hn q.val = b := by
      rw [← hH, hz]
      exact x.property
    have hv : (H q).val = x.val.val :=
      congrArg (fun w : {w : S // w ∈ L ∧ ‖(Q w).2.val‖ < δ} ↦ w.val) hz
    exact ⟨⟨q.val, hq⟩, Subtype.ext (Subtype.ext hv)⟩

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
/-- A filled inner power chart has one point over the centre of each target disc. -/
private theorem fixed_disc_inner_central {S P : Type*} [TopologicalSpace S]
    [TopologicalSpace P] (Q : C(S, P × Disc)) (L W : Set S)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hmatch : ∀ x, ‖(Q x).2.val‖ < δ → (x ∈ W ↔ x ∈ L))
    (H : {q : P × Disc // ‖q.2.val ^ n‖ < δ} ≃ₜ
        {x : S // x ∈ L ∧ ‖(Q x).2.val‖ < δ})
    (hH : ∀ q, Q (H q).val = filledProjection P hn q.val) (t : P) :
    ∃! x : W, Q x.val = (t, ⟨0, by norm_num⟩) := by
  let b : P × Disc := (t, ⟨0, by norm_num⟩)
  have hb : ‖b.2.val‖ < δ := by simpa only [b, norm_zero] using hδ
  obtain ⟨e⟩ := fixed_disc_inner_fibre_equiv Q L W hn hmatch H hH b hb
  have hbmodel : filledProjection P hn b = b := by
    exact Prod.ext rfl (Subtype.ext (zero_pow hn.ne'))
  let x := e.symm ⟨b, hbmodel⟩
  refine ⟨x.val, x.property, ?_⟩
  intro y hy
  let z : {w : W // Q w.val = b} := ⟨y, hy⟩
  have he : filledProjection P hn (e z).val = b := (e z).property
  have ht := congrArg (fun q : P × Disc ↦ q.1) he
  change (e z).val.1 = b.1 at ht
  have hpow := congrArg (fun q : P × Disc ↦ q.2.val) he
  change (e z).val.2.val ^ n = 0 at hpow
  have hz : e z = ⟨b, hbmodel⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact ht
    · apply Subtype.ext
      by_contra hne
      exact (pow_ne_zero n hne) hpow
  exact congrArg (fun w : {w : W // Q w.val = b} ↦ w.val)
    (e.injective (hz.trans (e.apply_symm_apply _).symm))

private theorem fixed_disc_cover_locallyPathConnected {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [LocallyPathConnectedSpace T]
    {q : S → T} (h : IsCoveringMap q) : LocallyPathConnectedSpace S := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨e, hx, _⟩ := h.isLocalHomeomorph x
  let y : e.source := ⟨x, hx⟩
  letI := e.open_target.locallyPathConnectedSpace
  letI := e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  have hv : Filter.map (Subtype.val : e.source → S) (𝓝 y) = 𝓝 x :=
    e.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq y
  have hpre : (Subtype.val : e.source → S) ⁻¹' U ∈ 𝓝 y := by
    change U ∈ Filter.map (Subtype.val : e.source → S) (𝓝 y)
    rw [hv]
    exact hU
  obtain ⟨V, ⟨hV, hc⟩, hsub⟩ := (path_connected_basis y).mem_iff.mp hpre
  exact ⟨Subtype.val '' V, hv ▸ Filter.image_mem_map hV,
    hc.image continuous_subtype_val, Set.image_subset_iff.mpr hsub⟩

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
private def fixed_disc_punctured_fibre_equiv {S P : Type*} [TopologicalSpace S]
    [TopologicalSpace P] (Q : C(S, P × Disc)) (b : P × Punctured) :
    (restrictProjection Q ⁻¹' {b}) ≃ {x : S // Q x = includePunctured P b} where
  toFun x := ⟨x.val.val, congrArg (includePunctured P) x.property⟩
  invFun x := by
    have hn : (Q x.val).2.val ≠ 0 := by rw [x.property]; exact b.2.property.1
    refine ⟨⟨x.val, hn⟩, ?_⟩
    change restrictProjection Q ⟨x.val, hn⟩ = b
    exact Prod.ext (congrArg (fun z : P × Disc ↦ z.1) x.property)
      (Subtype.ext (congrArg (fun z : P × Disc ↦ z.2.val) x.property))
  left_inv _ := rfl
  right_inv _ := rfl

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
private theorem fixed_disc_make_cover [TopologicalSpace B] [T2Space X]
    {V₁ : Set B} [SimplyConnectedSpace V₁] [LocallyPathConnectedSpace V₁]
    [PathConnectedSpace Punctured] [LocallyPathConnectedSpace Punctured]
    {centre : ℂ} {position : B → ℂ} {ρ : ℝ} {S : Set X} {W L : Set S}
    (Q : C(S, ↥V₁ × Disc)) (hp : IsProperMap Q)
    (hc : IsCoveringMap (restrictProjection Q))
    (hπ : ∀ x, (Q x).1.val = π x.val)
    (hσ : ∀ x, σ x.val = ((position (Q x).1.val +
      discNormalizationScale centre (position (Q x).1.val) ρ (Q x).2.val *
        (Q x).2.val : ℂ) : OnePoint ℂ))
    (hW : IsClopen W) {δ : ℝ} (hδ : 0 < δ)
    (a : NonzeroPreimage Q) (ha : ‖(Q a.val).2.val‖ < δ)
    (hcomponent : ∀ x : NonzeroPreimage Q, x.val ∈ W ↔ x ∈ connectedComponent a)
    (hmatch : ∀ x, ‖(Q x).2.val‖ < δ → (x ∈ W ↔ x ∈ L))
    {n : ℕ} (hn : 0 < n)
    (H : {q : ↥V₁ × Disc // ‖q.2.val ^ n‖ < δ} ≃ₜ
        {x : S // x ∈ L ∧ ‖(Q x).2.val‖ < δ})
    (hH : ∀ q, Q (H q).val = filledProjection ↥V₁ hn q.val) :
    Nonempty (NormalizedDiscCover V₁ centre position ρ (Subtype.val '' W) π σ) := by
  let G : Set X := Subtype.val '' W
  let e : G ≃ₜ W := (Topology.IsEmbedding.subtypeVal.homeomorphImage W).symm
  have he (z : G) : (e z).val.val = z.val :=
    congrArg (fun w : G ↦ w.val) (e.symm_apply_apply z)
  let R : C(W, ↥V₁ × Disc) := ⟨Q ∘ Subtype.val, Q.continuous.comp continuous_subtype_val⟩
  let D : C(G, ↥V₁ × Disc) := ⟨R ∘ e, R.continuous.comp e.continuous⟩
  let d : NonzeroPreimage D ≃ₜ NonzeroPreimage R := e.subtype (fun _ ↦ Iff.rfl)
  let K := connectedComponent a
  let k : NonzeroPreimage R ≃ₜ K :=
    { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, (hcomponent _).mp x.val.property⟩
      invFun := fun x ↦ ⟨⟨x.val.val, (hcomponent _).mpr x.property⟩, x.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _ }
  letI := fixed_disc_cover_locallyPathConnected hc
  letI : LocallyPathConnectedSpace K := isOpen_connectedComponent.locallyPathConnectedSpace
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  letI : PathConnectedSpace K := PathConnectedSpace.of_locallyPathConnectedSpace
  have hp₀ : IsProperMap (restrictProjection Q) := by
    let U : Set (↥V₁ × Disc) := {q | q.2.val ≠ 0}
    let inc : (↥V₁ × Punctured) ≃ₜ U :=
      { toFun := fun q ↦ ⟨includePunctured ↥V₁ q, q.2.property.1⟩
        invFun := fun q ↦ (q.val.1, ⟨q.val.2.val, q.property, q.val.2.property⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
        continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
    exact inc.symm.isProperMap.comp (hp.restrictPreimage U)
  have hcov : IsCoveringMap (restrictProjection D) :=
    ((fixed_disc_component_proper_cover hc hp₀ a).2.comp_homeomorph k).comp_homeomorph d
  have haW : a.val ∈ W := (hcomponent a).mpr mem_connectedComponent
  let x : NonzeroPreimage R := ⟨⟨a.val, haW⟩, a.property⟩
  let t : {q : ↥V₁ × Disc // ‖q.2.val ^ n‖ < δ} :=
    H.symm ⟨a.val, (hmatch a.val ha).mp haW, ha⟩
  have ht : filledProjection ↥V₁ hn t.val = Q a.val := by
    rw [← hH, H.apply_symm_apply]
  have htn : t.val.2.val ≠ 0 := by
    intro hz
    apply a.property
    rw [← ht]
    change t.val.2.val ^ n = 0
    rw [hz, zero_pow hn.ne']
  let y : ↥V₁ × Punctured := (t.val.1, ⟨t.val.2.val, htn, t.val.2.property⟩)
  let b := puncturedProjection ↥V₁ hn y
  have hb : includePunctured ↥V₁ b = Q a.val := ht
  have hbased : restrictProjection D (d.symm x) = b := by
    have hx : includePunctured ↥V₁ (restrictProjection D (d.symm x)) = Q a.val := by
      change R (d (d.symm x)).val = Q a.val
      rw [d.apply_symm_apply]
      rfl
    have hsame := hx.trans hb.symm
    have hfst := congrArg (fun q : ↥V₁ × Disc ↦ q.1) hsame
    have hsnd := congrArg (fun q : ↥V₁ × Disc ↦ q.2.val) hsame
    apply Prod.ext
    · exact hfst
    · exact Subtype.ext hsnd
  refine ⟨{ degree := n
            positive := hn
            projection := D
            proper := (hp.restrict hW.1).comp e.isProperMap
            central := ?_
            sourceConnected := (d.trans k).symm.surjective.pathConnectedSpace
              (d.trans k).symm.continuous
            sourceLocallyConnected := (d.trans k).symm.locallyPathConnectedSpace
            modelConnected := inferInstance
            modelLocallyConnected := inferInstance
            covering := hcov
            modelPoint := y
            componentPoint := d.symm x
            based := hbased
            cyclic := fixed_disc_product_pi1_cyclic b
            fibreCard := ?_
            parameter := fun z ↦ (hπ (e z).val).trans (congrArg π (he z))
            sphere := fun z ↦ (congrArg σ (he z)).symm.trans (hσ (e z).val) }⟩
  · intro u
    obtain ⟨z, hz, huniq⟩ := fixed_disc_inner_central Q L W hδ hn hmatch H hH u
    exact ⟨e.symm z, by change R (e (e.symm z)) = _; rw [e.apply_symm_apply]; exact hz,
      fun w hw ↦ e.injective ((huniq (e w) hw).trans (e.apply_symm_apply z).symm)⟩
  · obtain ⟨F⟩ := fixed_disc_inner_fibre_equiv Q L W hn hmatch H hH
      (includePunctured ↥V₁ b) (by rw [hb]; exact ha)
    let eF := e.toEquiv.subtypeEquiv (p := fun z ↦ D z = includePunctured ↥V₁ b)
      (q := fun z ↦ R z = includePunctured ↥V₁ b) (fun _ ↦ Iff.rfl)
    let model := fixed_disc_punctured_fibre_equiv (filledProjection ↥V₁ hn) b
    let m : (puncturedProjection ↥V₁ hn ⁻¹' {b}) ≃
        (restrictProjection (filledProjection ↥V₁ hn) ⁻¹' {b}) :=
      { toFun := fun z ↦ ⟨⟨includePunctured ↥V₁ z.val, pow_ne_zero n z.val.2.property.1⟩,
          Prod.ext (congrArg Prod.fst z.property)
            (Subtype.ext (congrArg (fun q : ↥V₁ × Punctured ↦ q.2.val) z.property))⟩
        invFun := fun z ↦ ⟨(z.val.val.1, ⟨z.val.val.2.val,
          fun hz ↦ z.val.property (by change z.val.val.2.val ^ n = 0; rw [hz, zero_pow hn.ne']),
          z.val.val.2.property⟩),
          Prod.ext (congrArg Prod.fst z.property)
            (Subtype.ext (congrArg (fun q : ↥V₁ × Punctured ↦ q.2.val) z.property))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr (((fixed_disc_punctured_fibre_equiv D b).trans eF).trans
      (F.trans (m.trans model).symm))

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
open HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs in
/-- Select the finite fixed-disc components and compute the based monodromy of each
normalized punctured covering.
Source: `HurwitzFamilyAtlas.power_chart` and the covering classification via
`covering_conjugacy_of_range_le`. -/
private theorem fixed_disc_covering_components_step [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧
      ∃ (m : ℕ) (idx : Fin m → Fin r) (W : Fin m → Set X),
        (∀ k, IsOpen (W k) ∧ Nonempty
          (NormalizedDiscCover V₁ (p (β c) (idx k)) (fun t ↦ p (β t) (idx k))
            ρ (W k) π σ)) ∧
        Pairwise (fun k k' ↦ Disjoint (W k) (W k')) ∧
        ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k := by
  classical
  obtain ⟨V₁, hV₁, hcV₁, hsub, hcontract, hdata⟩ :=
    fixed_disc_normalized_branch_data A hβ hπ c hρ hsep hV hcV hsmall
  letI : ContractibleSpace V₁ := hcontract
  letI : LocallyPathConnectedSpace V₁ :=
    (hβ.comp hV₁.isOpenEmbedding_subtypeVal).locallyPathConnectedSpace
  have hpunct : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} :=
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.inter
      (isOpen_lt continuous_norm continuous_const)
  letI : LocallyPathConnectedSpace Punctured := hpunct.locallyPathConnectedSpace
  let P₀ := Metric.ball (0 : ℂ) 1 \ {0}
  have heq : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} = P₀ := by
    ext z
    simp only [P₀, Set.mem_setOf_eq, Set.mem_diff, Metric.mem_ball, dist_zero_right,
      Set.mem_singleton_iff, and_comm]
  letI : PathConnectedSpace P₀ := rf7_puncturedDisc_pathConnected 0 0 1 (by norm_num)
  let I (j : Fin r) := {x : X // π x = c ∧ σ x = (p (β c) j : OnePoint ℂ)}
  let g : X → B × OnePoint ℂ := fun x ↦ (π x, σ x)
  let S (j : Fin r) := g ⁻¹' (V₁ ×ˢ
    (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) ρ))
  letI : PathConnectedSpace Punctured :=
    (Homeomorph.setCongr heq).symm.surjective.pathConnectedSpace
      (Homeomorph.setCongr heq).symm.continuous
  have hsets (j : Fin r) : ∃ W : I j → Set X,
      (∀ i, IsOpen (W i) ∧ W i ⊆ S j ∧ Nonempty
        (NormalizedDiscCover V₁ (p (β c) j) (fun t ↦ p (β t) j) ρ (W i) π σ)) ∧
      Pairwise (fun i k ↦ Disjoint (W i) (W k)) ∧
      ∀ x ∈ S j, ∃ i, x ∈ W i := by
    obtain ⟨Q, δ, chart, n, hp, hcover, hparam, hsphere, hδ, hδ₁, hd, hex, hchart⟩ :=
      hdata j
    let L (i : I j) : Set (S j) := Subtype.val ⁻¹' (chart i).source
    have hL (i : I j) : IsOpen (L i) := (chart i).open_source.preimage continuous_subtype_val
    have hdL : Pairwise (fun i k ↦ Disjoint (L i) (L k)) :=
      fun _ _ hik ↦ Set.disjoint_left.mpr fun _ hi hk ↦ Set.disjoint_left.mp (hd hik) hi hk
    have hchart' (i : I j) := hchart i
    obtain ⟨a, ha, hagree⟩ := fixed_disc_match_inner_components Q hcover L hL hdL hδ hδ₁
      hex (fun i ↦ ⟨n i, hchart' i⟩)
    letI := fixed_disc_cover_locallyPathConnected hcover
    obtain ⟨W, hW, hWd, hWe, hcomp, hinner⟩ :=
      fixed_disc_matched_fill_partition Q L hL hdL hδ hex a ha hagree
    have hS : IsOpen (S j) := (hV₁.prod
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)).preimage
        (family_projection_isProperMap A hπ).continuous
    refine ⟨fun i ↦ Subtype.val '' W i, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hn, H, hH⟩ := hchart i
      refine ⟨hS.isOpenMap_subtype_val _ (hW i).2, ?_,
        fixed_disc_make_cover Q hp hcover hparam hsphere (hW i) hδ (a i).val
          (a i).property (hcomp i) (hinner i) hn H hH⟩
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    · intro i k hik
      apply Set.disjoint_left.mpr
      rintro x ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
      exact Set.disjoint_left.mp (hWd hik) hu ((Subtype.ext he : v = u) ▸ hv)
    · intro x hx
      obtain ⟨i, hi⟩ := hWe ⟨x, hx⟩
      exact ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩
  choose W hW hdW heW using hsets
  letI (j : Fin r) : Finite (I j) := fixed_disc_central_fibre_finite A hπ c j
  letI (j : Fin r) : Fintype (I j) := Fintype.ofFinite (I j)
  let m (j : Fin r) := Fintype.card (I j)
  let label (j : Fin r) : I j ≃ Fin (m j) := Fintype.equivFin (I j)
  let U (j : Fin r) (k : Fin (m j)) := W j ((label j).symm k)
  refine ⟨V₁, hV₁, hcV₁, hsub,
    fixed_disc_assemble_branch_pieces c hρ hsep V₁ m U ?_ ?_ ?_ ?_⟩
  · intro j k
    exact ⟨(hW j _).1, (hW j _).2.2⟩
  · intro j k l hkl
    exact hdW j (fun h ↦ hkl ((label j).symm.injective h))
  · intro j k x hx
    obtain ⟨_, z, hz, hez⟩ := (hW j _).2.1 hx
    exact ⟨z, hez.symm, hz⟩
  · intro x hx j z hz hdist
    obtain ⟨i, hi⟩ := heW j x ⟨hx, z, hdist, hz.symm⟩
    refine ⟨label j i, ?_⟩
    change x ∈ W j ((label j).symm (label j i))
    rw [Equiv.symm_apply_apply]
    exact hi

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
private theorem normalized_disc_components_step [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧
      ∃ (m : ℕ) (idx : Fin m → Fin r) (W : Fin m → Set X),
        (∀ k, IsOpen (W k) ∧ Nonempty
          (NormalizedDiscComponent V₁ (p (β c) (idx k)) (fun t ↦ p (β t) (idx k))
            ρ (W k) π σ)) ∧
        Pairwise (fun k k' ↦ Disjoint (W k) (W k')) ∧
        ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k := by
  obtain ⟨V₁, hV₁, hcV₁, hsub, m, idx, W, hW, hdisj, hcov⟩ :=
    fixed_disc_covering_components_step A hβ hπ c hρ hsep hV hcV hsmall
  refine ⟨V₁, hV₁, hcV₁, hsub, m, idx, W, ?_, hdisj, hcov⟩
  intro k
  obtain ⟨hopen, ⟨d⟩⟩ := hW k
  have hp : ContinuousOn (fun t ↦ p (β t) (idx k)) V₁ := by
    refine fun t _ ↦ ?_
    have hc := (A.branch_analytic (β t) ⟨t, rfl⟩).continuousAt.comp hβ.continuous.continuousAt
    exact ((continuous_apply (idx k)).continuousAt.comp hc).continuousWithinAt
  obtain ⟨U, hU, hpow⟩ := disc_root_unnormalization_step hρ d.positive hp
    (fun t ht ↦ hsmall t (hsub ht) (idx k))
  refine ⟨hopen, ⟨{ toNormalizedDiscCover := d
                    loops := normalized_disc_loop_subgroups_eq d
                    unnormalize := U
                    unnormalize_parameter := hU
                    power_equation := ?_ }⟩⟩
  intro q x hq
  change d.projection x = filledProjection ↥V₁ d.positive q at hq
  change σ x.val = ((p (β q.1.val) (idx k) + (U q).val.2 ^ d.degree : ℂ) : OnePoint ℂ)
  rw [d.sphere x, hq]
  exact congrArg
    (fun z : ℂ ↦ ((p (β q.1.val) (idx k) + z : ℂ) : OnePoint ℂ))
    (hpow q).symm

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc in
theorem exists_moving_discs_of_two_radius_sep_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧
      ∃ (m : ℕ) (idx : Fin m → Fin r) (n : Fin m → ℕ) (W : Fin m → Set X) (w : Fin m → X → ℂ),
        (∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k)) ∧
        Pairwise (fun k k' ↦ Disjoint (W k) (W k')) ∧
        (∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
          σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ)) ∧
        (∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x') ∧
        (∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
          ∃ x ∈ W k, π x = t ∧ w k x = z) ∧
        ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k := by
  classical
  obtain ⟨V₁, hV₁, hcV₁, hsub, m, idx, W, hW, hdisj, hcov⟩ :=
    normalized_disc_components_step A hβ hπ c hρ hsep hV hcV hsmall
  let D (k : Fin m) := Classical.choice (hW k).2
  have hfill (k : Fin m) : ∃ H : (↥V₁ × Disc) ≃ₜ ↥(W k),
      ∀ q, (D k).projection (H q) = filledProjection ↥V₁ (D k).positive q := by
    let d := D k
    letI := d.sourceConnected
    letI := d.sourceLocallyConnected
    letI := d.modelConnected
    letI := d.modelLocallyConnected
    obtain ⟨H, _, hH⟩ :=
      HodgeLean.Foundations.Library.Topology.DiscCoverExtension.punctured_disc_cover_extension
        d.positive d.projection d.proper d.central d.covering d.modelPoint d.componentPoint
        d.based d.loops
    exact ⟨H, hH⟩
  choose H hH using hfill
  let K (k : Fin m) := (H k).symm.trans (D k).unnormalize
  have hparam (k : Fin m) (x : ↥(W k)) : (K k x).val.1.val = π x.val := by
    change ((D k).unnormalize ((H k).symm x)).val.1.val = _
    rw [(D k).unnormalize_parameter]
    have heq := congrArg (fun q : ↥V₁ × Disc ↦ q.1.val) (hH k ((H k).symm x))
    change ((D k).projection ((H k) ((H k).symm x))).1.val = ((H k).symm x).1.val at heq
    rw [Homeomorph.apply_symm_apply, (D k).parameter] at heq
    exact heq.symm
  let w (k : Fin m) (x : X) : ℂ := if hx : x ∈ W k then (K k ⟨x, hx⟩).val.2 else 0
  have hw (k : Fin m) (x : ↥(W k)) : w k x.val = (K k x).val.2 := dif_pos x.property
  refine ⟨V₁, hV₁, hcV₁, hsub, m, idx, fun k ↦ (D k).degree, W, w,
    ?_, hdisj, ?_, ?_, ?_, hcov⟩
  · intro k
    refine ⟨(D k).positive, (hW k).1, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp (K k).continuous.subtype_val).congr (fun x ↦ (hw k x).symm)
  · intro k x hx
    let x' : ↥(W k) := ⟨x, hx⟩
    refine ⟨hparam k x' ▸ (K k x').val.1.property, ?_⟩
    rw [hw k x', ← hparam k x']
    change σ x = ((p (β ((D k).unnormalize ((H k).symm x')).val.1.val)
      (idx k) + ((D k).unnormalize ((H k).symm x')).val.2 ^ (D k).degree : ℂ) : OnePoint ℂ)
    rw [(D k).unnormalize_parameter]
    apply (D k).power_equation ((H k).symm x') x'
    simpa only [Homeomorph.apply_symm_apply] using hH k ((H k).symm x')
  · intro k x hx y hy hxy hwxy
    let x' : ↥(W k) := ⟨x, hx⟩
    let y' : ↥(W k) := ⟨y, hy⟩
    have heq : K k x' = K k y' := by
      apply Subtype.ext
      exact Prod.ext (Subtype.ext ((hparam k x').trans (hxy.trans (hparam k y').symm)))
        ((hw k x').symm.trans (hwxy.trans (hw k y')))
    exact congrArg Subtype.val ((K k).injective heq)
  · intro k t ht z hz
    let q : {q : ↥V₁ × ℂ // ‖p (β q.1.val) (idx k) + q.2 ^ (D k).degree -
        p (β c) (idx k)‖ < ρ} := ⟨(⟨t, ht⟩, z), hz⟩
    let x := (K k).symm q
    have hq : K k x = q := (K k).apply_symm_apply q
    exact ⟨x.val, x.property, (hparam k x).symm.trans
      (congrArg (fun a ↦ a.val.1.val) hq), (hw k x).trans (congrArg (fun a ↦ a.val.2) hq)⟩

theorem exists_moving_discs_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧
      ∃ (m : ℕ) (idx : Fin m → Fin r) (n : Fin m → ℕ) (W : Fin m → Set X) (w : Fin m → X → ℂ),
        (∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k)) ∧
        Pairwise (fun k k' ↦ Disjoint (W k) (W k')) ∧
        (∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
          σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ)) ∧
        (∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x') ∧
        (∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
          ∃ x ∈ W k, π x = t ∧ w k x = z) ∧
        ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k :=
  exists_moving_discs_of_two_radius_sep_aux A hβ hπ c hρ
    (fun j j' hj ↦ (by linarith : 2 * ρ < 6 * ρ).trans (hsep j j' hj)) hV hcV hsmall

#print axioms exists_moving_discs_of_two_radius_sep_aux

private theorem paste_closed_patches {U Y I : Type} [TopologicalSpace U] [TopologicalSpace Y]
    [Finite I] (S : I → Set U) (T : I → Set Y) (H : ∀ i, S i ≃ₜ T i)
    (hclosed : ∀ i, IsClosed (S i)) (hcov : ∀ q, ∃ i, q ∈ S i)
    (hcov' : ∀ x, ∃ i, x ∈ T i)
    (hagree : ∀ i j q (hi : q ∈ S i) (hj : q ∈ S j),
      (H i ⟨q, hi⟩).val = (H j ⟨q, hj⟩).val)
    (hmem : ∀ i j (q : S i), (H i q).val ∈ T j → q.val ∈ S j) :
    ∃ g : U → Y, Continuous g ∧ Function.Bijective g ∧
      ∀ i (q : S i), g q.val = (H i q).val := by
  have hU : (Set.univ : Set U) ⊆ ⋃ i, S i :=
    fun q _ ↦ Set.mem_iUnion.mpr (hcov q)
  let lift := Set.iUnionLift S (fun i q ↦ (H i q).val) hagree Set.univ hU
  let g : U → Y := fun q ↦ lift ⟨q, Set.mem_univ q⟩
  have hg (i : I) (q : S i) : g q.val = (H i q).val :=
    Set.iUnionLift_mk (S := S) (f := fun i q ↦ (H i q).val) (hf := hagree)
      (hT := hU) q _
  have hc : Continuous g := by
    apply continuousOn_univ.mp
    have hu : (⋃ i, S i) = Set.univ :=
      Set.eq_univ_of_forall fun q ↦ Set.mem_iUnion.mpr (hcov q)
    rw [← hu]
    apply LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite S) hclosed
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H i).continuous.subtype_val.congr (fun q ↦ (hg i q).symm)
  refine ⟨g, hc, ⟨?_, ?_⟩, hg⟩
  · intro q q' heq
    obtain ⟨i, hi⟩ := hcov q
    obtain ⟨j, hj⟩ := hcov q'
    have hval := (hg i ⟨q, hi⟩).symm.trans (heq.trans (hg j ⟨q', hj⟩))
    have hqj : q ∈ S j := hmem i j ⟨q, hi⟩ (hval.symm ▸ (H j ⟨q', hj⟩).property)
    have hsame : H j ⟨q, hqj⟩ = H j ⟨q', hj⟩ :=
      Subtype.ext ((hagree i j q hi hqj).symm.trans hval)
    exact congrArg Subtype.val ((H j).injective hsame)
  · intro x
    obtain ⟨i, hi⟩ := hcov' x
    let q := (H i).symm ⟨x, hi⟩
    exact ⟨q.val, (hg i q).trans (congrArg Subtype.val ((H i).apply_symm_apply ⟨x, hi⟩))⟩

private structure RadialSeamPatch {P U Y : Type} [TopologicalSpace P] [TopologicalSpace U]
    [TopologicalSpace Y] (R : ℝ) (S : Set U) (T : Set Y) where
  parameters : Set P
  clopen : IsClopen parameters
  degree : ℕ
  positive : 0 < degree
  shift : C(↥parameters, ℂ)
  small : ∀ t, ‖shift t‖ < R
  source : S ≃ₜ {q : ↥parameters × ℂ // ‖q.2 ^ degree‖ ≤ R}
  target : T ≃ₜ {q : ↥parameters × ℂ // ‖shift q.1 + q.2 ^ degree‖ ≤ R}
  seam : {q : ↥parameters × ℂ // ‖q.2 ^ degree‖ = R} ≃ₜ
    {q : ↥parameters × ℂ // ‖shift q.1 + q.2 ^ degree‖ = R}
  seam_parameter : ∀ q, (seam q).val.1 = q.val.1

private def closedOuterRegion {c : B} (f : C c → OnePoint ℂ) (centre : Fin r → ℂ)
    (R : ℝ) : Set (C c) :=
  {y | ∀ (j : Fin r) (z : ℂ), f y = (z : OnePoint ℂ) → R ≤ dist z (centre j)}

private theorem isClosed_outerRegion {Y : Type} [TopologicalSpace Y]
    {g : Y → OnePoint ℂ} (hg : Continuous g) (centre : Fin r → ℂ) (R : ℝ) :
    IsClosed {y : Y | ∀ (j : Fin r) (z : ℂ), g y = (z : OnePoint ℂ) →
      R ≤ dist z (centre j)} := by
  let U (j : Fin r) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (centre j) R
  have hU : ∀ j, IsOpen (U j) :=
    fun j ↦ OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have heq : {y : Y | ∀ (j : Fin r) (z : ℂ), g y = (z : OnePoint ℂ) →
      R ≤ dist z (centre j)} = (g ⁻¹' ⋃ j, U j)ᶜ := by
    ext y
    constructor
    · intro hy hmem
      obtain ⟨j, z, hz, hz'⟩ := Set.mem_iUnion.mp hmem
      exact (not_lt_of_ge (hy j z hz'.symm)) hz
    · intro hy j z hz
      apply le_of_not_gt
      intro hlt
      exact hy (Set.mem_iUnion.mpr ⟨j, z, hlt, hz.symm⟩)
  rw [heq]
  exact ((isOpen_iUnion hU).preimage hg).isClosed_compl

private def closedOuterSource [TopologicalSpace B] (c : B) (V₁ : Set B) (R : ℝ) :
    Set (↥V₁ × C c) :=
  Prod.snd ⁻¹' closedOuterRegion (f c) (p (β c)) R

private def closedOuterTarget [TopologicalSpace B] (c : B) (V₁ : Set B) (R : ℝ) :
    Set {x : X // π x ∈ V₁} :=
  {x | ∀ (j : Fin r) (z : ℂ), σ x.val = (z : OnePoint ℂ) → R ≤ dist z (p (β c) j)}

private theorem closed_outer_isLocalHomeomorph [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ) {V : Set B}
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    IsLocalHomeomorph (fun x : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥V), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ // ∀ (j : Fin r) (z : ℂ),
        w = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)}))) := by
  let S : Set (OnePoint ℂ) := {w | ∀ (j : Fin r) (z : ℂ),
    w = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)}
  let T := V ×ˢ S
  let q : X → B × OnePoint ℂ := fun x ↦ (π x, σ x)
  change IsLocalHomeomorph (Homeomorph.Set.prod V S ∘ T.restrictPreimage q)
  apply (Homeomorph.Set.prod V S).isLocalHomeomorph.comp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  have hreg : σ x.val ∉ Set.range (fun j ↦ (p (β (π x.val)) j : OnePoint ℂ)) := by
    rintro ⟨j, hj⟩
    have hx := x.property.2 j _ hj.symm
    rw [dist_eq_norm] at hx
    exact (not_lt_of_ge hx) (hsmall _ x.property.1 j)
  obtain ⟨L, hxL, hL⟩ := local_projection_chart A hβ x.val hreg
  let U : Set (q ⁻¹' T) := Subtype.val ⁻¹' L.source
  refine ⟨U, (L.open_source.preimage continuous_subtype_val).mem_nhds hxL, ?_⟩
  have hEmb : Topology.IsOpenEmbedding (L.source.domRestrict q) := by
    have heq : L.source.domRestrict q = L.source.domRestrict L :=
      funext fun y ↦ hL y.property
    rw [heq]
    exact L.isOpenEmbedding_restrict
  let swap : U ≃ₜ ((L.source.domRestrict q) ⁻¹' T) :=
    { toFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _ }
  exact (hEmb.restrictPreimage T).comp swap.isOpenEmbedding

private theorem closed_outer_isProperMap [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hπ : IsProperMap π) (c : B) {ρ : ℝ}
    {V : Set B} :
    IsProperMap (fun x : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥V), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ // ∀ (j : Fin r) (z : ℂ),
        w = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)}))) := by
  letI := A.chart
  have hσ : Continuous σ := A.sphere_holomorphic.continuous
  have hgr : IsProperMap (fun x : X ↦ (x, σ x)) := by
    refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_graph hσ, ?_⟩
    have hR : Set.range (fun x : X ↦ (x, σ x)) = {q : X × OnePoint ℂ | q.2 = σ q.1} := by
      ext ⟨x, w⟩
      constructor
      · rintro ⟨y, hy⟩
        rw [Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        rfl
      · intro h
        exact ⟨x, Prod.ext rfl h.symm⟩
    rw [hR]
    exact isClosed_eq continuous_snd (hσ.comp continuous_fst)
  have hg : IsProperMap (fun x : X ↦ (π x, σ x)) := (hπ.prodMap isProperMap_id).comp hgr
  exact (Homeomorph.Set.prod V {w : OnePoint ℂ | ∀ (j : Fin r) (z : ℂ),
    w = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)}).isProperMap.comp
    (hg.restrictPreimage (V ×ˢ {w : OnePoint ℂ | ∀ (j : Fin r) (z : ℂ),
      w = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)}))

/-- Transport from the strict region by lifting the reversed collar paths.
If a path starts in the strict region and stays there, uniqueness recovers the
original map at its starting point. -/
private theorem extend_along_collar {U Y Z : Type}
    [TopologicalSpace U] [TopologicalSpace Y] [TopologicalSpace Z]
    {q : Y → Z} (hq : IsCoveringMap q) (S : Set U)
    (F : C(unitInterval × U, U)) (hF₀ : ∀ u, F (0, u) = u)
    (hF₁ : ∀ u, F (1, u) ∈ S)
    (hFS : ∀ t u, u ∈ S → F (t, u) ∈ S)
    (g : C(U, Z)) (φ : C(↥S, Y)) (hφ : ∀ u : S, q (φ u) = g u.val) :
    ∃ Φ : C(U, Y), (∀ u, q (Φ u) = g u) ∧ ∀ u : S, Φ u.val = φ u := by
  let H : C(unitInterval × U, Z) :=
    ⟨fun tu ↦ g (F (unitInterval.symm tu.1, tu.2)),
      g.continuous.comp (F.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩
  let j : C(U, Y) :=
    ⟨fun u ↦ φ ⟨F (1, u), hF₁ u⟩,
      φ.continuous.comp ((F.continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  have hH₀ (u : U) : H (0, u) = q (j u) := by
    change g (F (unitInterval.symm 0, u)) = q (φ ⟨F (1, u), hF₁ u⟩)
    rw [unitInterval.symm_zero, hφ]
  let L := hq.liftHomotopy H j hH₀
  have hL (t : unitInterval) (u : U) : q (L (t, u)) = H (t, u) :=
    congr_fun (hq.liftHomotopy_lifts H j hH₀) (t, u)
  have hL₀ (u : U) : L (0, u) = j u := hq.liftHomotopy_zero H j hH₀ u
  refine ⟨⟨fun u ↦ L (1, u), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · change q (L (1, u)) = g u
    rw [hL]
    change g (F (unitInterval.symm 1, u)) = g u
    rw [unitInterval.symm_one, hF₀]
  · let k : C(unitInterval, ↥S) :=
      ⟨fun t ↦ ⟨F (unitInterval.symm t, u.val), hFS _ _ u.property⟩,
        (F.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)).subtype_mk _⟩
    have he := hq.eq_of_comp_eq (A := unitInterval)
      (g₁ := fun t ↦ L (t, u.val)) (g₂ := fun t ↦ φ (k t))
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (φ.continuous.comp k.continuous)
      (funext fun t ↦ (hL t u.val).trans (hφ (k t)).symm) 0 (by
        rw [hL₀]
        change φ ⟨F (1, u.val), hF₁ u.val⟩ = φ ⟨F (unitInterval.symm 0, u.val), _⟩
        apply congrArg φ
        apply Subtype.ext
        rw [unitInterval.symm_zero])
    change L (1, u.val) = φ u
    rw [congr_fun he 1]
    apply congrArg φ
    apply Subtype.ext
    change F (unitInterval.symm 1, u.val) = u.val
    rw [unitInterval.symm_one, hF₀]

/-- A base collar induces a collar on the total space of a covering. -/
private theorem lift_covering_collar {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {q : Y → Z} (hq : IsCoveringMap q) (S : Set Z)
    (F : C(unitInterval × Z, Z)) (hF₀ : ∀ z, F (0, z) = z)
    (hF₁ : ∀ z, F (1, z) ∈ S) (hFS : ∀ t z, z ∈ S → F (t, z) ∈ S) :
    ∃ L : C(unitInterval × Y, Y), (∀ y, L (0, y) = y) ∧
      (∀ y, L (1, y) ∈ q ⁻¹' S) ∧
      (∀ t y, y ∈ q ⁻¹' S → L (t, y) ∈ q ⁻¹' S) := by
  let H : C(unitInterval × Y, Z) :=
    ⟨fun ty ↦ F (ty.1, q ty.2),
      F.continuous.comp (continuous_fst.prodMk (hq.continuous.comp continuous_snd))⟩
  let j : C(Y, Y) := ⟨id, continuous_id⟩
  have hH₀ (y : Y) : H (0, y) = q (j y) := hF₀ (q y)
  let L := hq.liftHomotopy H j hH₀
  have hL (t : unitInterval) (y : Y) : q (L (t, y)) = F (t, q y) :=
    congr_fun (hq.liftHomotopy_lifts H j hH₀) (t, y)
  refine ⟨L, hq.liftHomotopy_zero H j hH₀, fun y ↦ ?_, fun t y hy ↦ ?_⟩
  · change q (L (1, y)) ∈ S
    rw [hL]
    exact hF₁ (q y)
  · change q (L (t, y)) ∈ S
    rw [hL]
    exact hFS t (q y) hy

/-- Maps over a covering agree everywhere if they agree at the collar endpoints. -/
private theorem covering_maps_eq_of_collar {Y U Z : Type}
    [TopologicalSpace Y] [TopologicalSpace U] [TopologicalSpace Z]
    {q : Y → Z} (hq : IsCoveringMap q) {S : Set U}
    (L : C(unitInterval × U, U)) (hL₀ : ∀ u, L (0, u) = u)
    (hL₁ : ∀ u, L (1, u) ∈ S)
    (g₁ g₂ : C(U, Y)) (hbase : ∀ u, q (g₁ u) = q (g₂ u))
    (hstrict : ∀ u ∈ S, g₁ u = g₂ u) (u : U) : g₁ u = g₂ u := by
  have he := hq.eq_of_comp_eq (A := unitInterval)
    (g₁ := fun t ↦ g₁ (L (t, u))) (g₂ := fun t ↦ g₂ (L (t, u)))
    (g₁.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
    (g₂.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
    (funext fun t ↦ hbase (L (t, u))) 1 (hstrict _ (hL₁ u))
  have h := congr_fun he 0
  change g₁ (L (0, u)) = g₂ (L (0, u)) at h
  rwa [hL₀] at h

/-- An isomorphism of coverings over the strict region extends across a base collar. -/
private theorem extend_covering_iso_along_collar {U Y Z : Type}
    [TopologicalSpace U] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : U → Z} {q : Y → Z} (hp : IsCoveringMap p) (hq : IsCoveringMap q) (S : Set Z)
    (F : C(unitInterval × Z, Z)) (hF₀ : ∀ z, F (0, z) = z)
    (hF₁ : ∀ z, F (1, z) ∈ S) (hFS : ∀ t z, z ∈ S → F (t, z) ∈ S)
    (φ : (p ⁻¹' S) ≃ₜ (q ⁻¹' S)) (hφ : ∀ u, q (φ u).val = p u.val) :
    ∃ Φ : U ≃ₜ Y, (∀ u, q (Φ u) = p u) ∧ ∀ u : p ⁻¹' S, Φ u.val = (φ u).val := by
  obtain ⟨L, hL₀, hL₁, hLS⟩ := lift_covering_collar hp S F hF₀ hF₁ hFS
  obtain ⟨M, hM₀, hM₁, hMS⟩ := lift_covering_collar hq S F hF₀ hF₁ hFS
  let forward : C(↥(p ⁻¹' S), Y) := ⟨fun u ↦ (φ u).val,
    continuous_subtype_val.comp φ.continuous⟩
  let backward : C(↥(q ⁻¹' S), U) := ⟨fun y ↦ (φ.symm y).val,
    continuous_subtype_val.comp φ.symm.continuous⟩
  have hback (y : q ⁻¹' S) : p (backward y) = q y.val := by
    have h := hφ (φ.symm y)
    rw [φ.apply_symm_apply] at h
    exact h.symm
  obtain ⟨Φ, hΦ, hΦS⟩ := extend_along_collar hq (p ⁻¹' S) L hL₀ hL₁ hLS
    ⟨p, hp.continuous⟩ forward hφ
  obtain ⟨Ψ, hΨ, hΨS⟩ := extend_along_collar hp (q ⁻¹' S) M hM₀ hM₁ hMS
    ⟨q, hq.continuous⟩ backward hback
  have hleft (u : U) : Ψ (Φ u) = u := by
    refine covering_maps_eq_of_collar hp L hL₀ hL₁ (Ψ.comp Φ) (ContinuousMap.id U)
      (fun v ↦ (hΨ (Φ v)).trans (hΦ v)) ?_ u
    intro v hv
    change Ψ (Φ v) = v
    rw [hΦS ⟨v, hv⟩]
    change Ψ (φ ⟨v, hv⟩).val = v
    rw [hΨS (φ ⟨v, hv⟩)]
    change (φ.symm (φ ⟨v, hv⟩)).val = v
    rw [φ.symm_apply_apply]
  have hright (y : Y) : Φ (Ψ y) = y := by
    refine covering_maps_eq_of_collar hq M hM₀ hM₁ (Φ.comp Ψ) (ContinuousMap.id Y)
      (fun v ↦ (hΦ (Ψ v)).trans (hΨ v)) ?_ y
    intro v hv
    change Φ (Ψ v) = v
    rw [hΨS ⟨v, hv⟩]
    change Φ (φ.symm ⟨v, hv⟩).val = v
    rw [hΦS (φ.symm ⟨v, hv⟩)]
    change (φ (φ.symm ⟨v, hv⟩)).val = v
    rw [φ.apply_symm_apply]
  exact ⟨⟨⟨Φ, Ψ, hleft, hright⟩, Φ.continuous, Ψ.continuous⟩, hΦ, hΦS⟩

private theorem radial_collar_distance {a z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : R ≤ dist z a) (t : unitInterval) :
    dist (a + (1 + (t : ℝ) * max 0 (2 * R - dist z a) / dist z a) • (z - a)) a =
      dist z a + (t : ℝ) * max 0 (2 * R - dist z a) := by
  have hd : 0 < dist z a := lt_of_lt_of_le hR hz
  have ht : 0 ≤ (t : ℝ) := t.property.1
  have hs : 0 ≤ (1 + (t : ℝ) * max 0 (2 * R - dist z a) / dist z a) :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg ht (le_max_left _ _)) hd.le)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    ← dist_eq_norm, add_mul, one_mul, div_mul_cancel₀ _ hd.ne']

private theorem radial_collar_distance_bounds {a z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : R ≤ dist z a) (t : unitInterval) :
    let z' := a + (1 + (t : ℝ) * max 0 (2 * R - dist z a) / dist z a) • (z - a)
    dist z a ≤ dist z' a ∧
      (dist z a ≤ 2 * R → dist z' a ≤ 2 * R) ∧
      (t = 1 → 2 * R ≤ dist z' a) := by
  dsimp only
  rw [radial_collar_distance hR hz t]
  have ht : 0 ≤ (t : ℝ) := t.property.1
  refine ⟨le_add_of_nonneg_right (mul_nonneg ht (le_max_left _ _)), ?_, ?_⟩
  · intro h
    rw [max_eq_right (sub_nonneg.mpr h)]
    have hmul := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr h)
    linarith
  · rintro rfl
    change 2 * R ≤ dist z a + 1 * max 0 (2 * R - dist z a)
    have h := le_max_right 0 (2 * R - dist z a)
    linarith

private theorem separated_radial_collar {centre : Fin r → ℂ} {R : ℝ}
    (hR : 0 < R) (hsep : ∀ j k, j ≠ k → 12 * R < dist (centre j) (centre k))
    (j : Fin r) {z : ℂ} (hlower : R ≤ dist z (centre j))
    (hupper : dist z (centre j) ≤ 2 * R) (t : unitInterval) :
    let z' := centre j +
      (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) / dist z (centre j)) •
        (z - centre j)
    (∀ k, R ≤ dist z' (centre k)) ∧
      ((∀ k, R < dist z (centre k)) → ∀ k, R < dist z' (centre k)) ∧
      (t = 1 → ∀ k, R < dist z' (centre k)) := by
  dsimp only
  obtain ⟨hmono, hbound, hend⟩ := radial_collar_distance_bounds hR hlower t
  have hfar (k : Fin r) (hk : j ≠ k) :
      R < dist (centre j +
        (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) / dist z (centre j)) •
          (z - centre j)) (centre k) := by
    have htriangle := dist_triangle (centre j) (centre j +
      (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) / dist z (centre j)) •
        (z - centre j)) (centre k)
    rw [dist_comm (centre j) (centre j +
      (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) / dist z (centre j)) •
        (z - centre j))] at htriangle
    linarith only [htriangle, hsep j k hk, hbound hupper, hR]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    by_cases hk : j = k
    · subst k
      exact hlower.trans hmono
    · exact (hfar k hk).le
  · intro hz k
    by_cases hk : j = k
    · subst k
      exact (hz j).trans_le hmono
    · exact hfar k hk
  · intro ht k
    by_cases hk : j = k
    · subst k
      exact (show R < 2 * R by linarith).trans_le (hend ht)
    · exact hfar k hk

private theorem continuous_radial_collar_on_sphere (a : ℂ) {R : ℝ} (hR : 0 < R) :
    Continuous (fun q : unitInterval × OnePoint ℂ ↦ OnePoint.map
      (fun z ↦ a + (1 + (q.1 : ℝ) * max 0 (2 * R - dist z a) / max R (dist z a)) •
        (z - a)) q.2) := by
  let g : unitInterval × OnePoint ℂ → OnePoint ℂ := fun q ↦ OnePoint.map
    (fun z ↦ a + (1 + (q.1 : ℝ) * max 0 (2 * R - dist z a) / max R (dist z a)) •
      (z - a)) q.2
  rw [continuous_iff_continuousAt]
  rintro ⟨t, v⟩
  induction v using OnePoint.rec with
  | infty =>
    let U : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall a (2 * R))ᶜ
    have hU : IsOpen U :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    have hinf : (OnePoint.infty : OnePoint ℂ) ∈ U :=
      fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz
    have heq : (fun q : unitInterval × OnePoint ℂ ↦ q.2) =ᶠ[𝓝 (t, OnePoint.infty)] g := by
      filter_upwards [(isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ t, hinf⟩] with q hq
      obtain ⟨u, w⟩ := q
      induction w using OnePoint.rec with
      | infty => rfl
      | coe z =>
        have hz : ¬ dist z a ≤ 2 * R := fun h ↦ hq.2 ⟨z, h, rfl⟩
        change (z : OnePoint ℂ) = ((a +
          (1 + (u : ℝ) * max 0 (2 * R - dist z a) / max R (dist z a)) • (z - a) : ℂ) :
          OnePoint ℂ)
        rw [max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hz))), mul_zero, zero_div,
          add_zero, one_smul, add_sub_cancel]
    exact continuous_snd.continuousAt.congr heq
  | coe z =>
    have he : Topology.IsOpenEmbedding
        (Prod.map id ((↑) : ℂ → OnePoint ℂ) : unitInterval × ℂ → _) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    change ContinuousAt g (Prod.map id ((↑) : ℂ → OnePoint ℂ) (t, z))
    rw [← he.continuousAt_iff]
    have hd : Continuous (fun q : unitInterval × ℂ ↦ dist q.2 a) :=
      continuous_snd.dist continuous_const
    have hfactor : Continuous (fun q : unitInterval × ℂ ↦
        1 + (q.1 : ℝ) * max 0 (2 * R - dist q.2 a) / max R (dist q.2 a)) :=
      continuous_const.add
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.max (continuous_const.sub hd))).div
          (continuous_const.max hd) (fun q ↦ (hR.trans_le (le_max_left _ _)).ne'))
    exact (OnePoint.continuous_coe.comp
      (continuous_const.add (hfactor.smul (continuous_snd.sub continuous_const)))).continuousAt

private theorem exists_outer_base_collar (centre : Fin r → ℂ) {R : ℝ}
    (hR : 0 < R) (hsep : ∀ j k, j ≠ k → 12 * R < dist (centre j) (centre k)) :
    let Z : Set (OnePoint ℂ) := {v | ∀ j (z : ℂ), v = (z : OnePoint ℂ) → R ≤ dist z (centre j)}
    let S : Set Z := {v | ∀ j (z : ℂ), v.val = (z : OnePoint ℂ) → R < dist z (centre j)}
    ∃ F : C(unitInterval × Z, Z), (∀ v, F (0, v) = v) ∧
      (∀ v, F (1, v) ∈ S) ∧ (∀ t v, v ∈ S → F (t, v) ∈ S) := by
  classical
  dsimp only
  let Z : Set (OnePoint ℂ) := {v | ∀ j (z : ℂ), v = (z : OnePoint ℂ) → R ≤ dist z (centre j)}
  let strict (k : Fin r) (v : Z) : Prop :=
    ∀ z : ℂ, v.val = (z : OnePoint ℂ) → R < dist z (centre k)
  let g (j : Fin r) (t : unitInterval) (v : OnePoint ℂ) :=
    OnePoint.map (fun z ↦ centre j +
      (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) / max R (dist z (centre j))) •
        (z - centre j)) v
  have hlocal (j : Fin r) (t : unitInterval) (v : Z) :
      g j t v.val ∈ Z ∧
      (∀ k (z : ℂ), g j t v.val = (z : OnePoint ℂ) →
        (strict k v ∨ (t = 1 ∧ k = j)) → R < dist z (centre k)) := by
    obtain ⟨v, hv⟩ := v
    induction v using OnePoint.rec with
    | infty =>
      exact ⟨fun _ z hz ↦ (OnePoint.coe_ne_infty z hz.symm).elim,
        fun _ z hz _ ↦ (OnePoint.coe_ne_infty z hz.symm).elim⟩
    | coe z =>
      have hj := hv j z rfl
      by_cases hz : dist z (centre j) ≤ 2 * R
      · let w := centre j +
          (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) / dist z (centre j)) •
            (z - centre j)
        have hg : g j t (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
          change ((centre j +
            (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) /
              max R (dist z (centre j))) • (z - centre j) : ℂ) : OnePoint ℂ) = _
          rw [max_eq_right hj]
        rw [hg]
        obtain ⟨hclosed, _, hend⟩ := separated_radial_collar hR hsep j hj hz t
        refine ⟨fun k u hu ↦ ?_, fun k u hu h ↦ ?_⟩
        · have he := OnePoint.coe_injective hu
          subst u
          exact hclosed k
        · have he := OnePoint.coe_injective hu
          subst u
          obtain ⟨hmono, hbound, _⟩ := radial_collar_distance_bounds hR hj t
          by_cases hk : j = k
          · subst k
            rcases h with hs | ht
            · exact (hs z rfl).trans_le hmono
            · exact hend ht.1 j
          · have htriangle := dist_triangle (centre j) w (centre k)
            rw [dist_comm (centre j) w] at htriangle
            have hw : dist w (centre j) ≤ 2 * R := hbound hz
            linarith only [htriangle, hsep j k hk, hw, hR]
      · have hg : g j t (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
          change ((centre j +
            (1 + (t : ℝ) * max 0 (2 * R - dist z (centre j)) /
              max R (dist z (centre j))) • (z - centre j) : ℂ) : OnePoint ℂ) = _
          rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hz)), mul_zero, zero_div,
            add_zero, one_smul, add_sub_cancel]
        rw [hg]
        refine ⟨hv, fun k u hu h ↦ ?_⟩
        rcases h with hs | ⟨_, rfl⟩
        · exact hs u hu
        · have he := OnePoint.coe_injective hu
          subst u
          exact (show R ≤ 2 * R by linarith).trans_lt (lt_of_not_ge hz)
  let G (j : Fin r) : C(unitInterval × Z, Z) :=
    ⟨fun tv ↦ ⟨g j tv.1 tv.2.val, (hlocal j tv.1 tv.2).1⟩,
      ((continuous_radial_collar_on_sphere (centre j) hR).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hzero (j : Fin r) (v : Z) : G j (0, v) = v := by
    apply Subtype.ext
    change g j 0 v.val = v.val
    generalize v.val = u
    induction u using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change ((centre j +
        (1 + (0 : ℝ) * max 0 (2 * R - dist z (centre j)) /
          max R (dist z (centre j))) • (z - centre j) : ℂ) : OnePoint ℂ) = _
      rw [zero_mul, zero_div, add_zero, one_smul, add_sub_cancel]
  have hfinite (J : Finset (Fin r)) :
      ∃ F : C(unitInterval × Z, Z), (∀ v, F (0, v) = v) ∧
        ∀ t v k, (strict k v ∨ (t = 1 ∧ k ∈ J)) → strict k (F (t, v)) := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨⟨Prod.snd, continuous_snd⟩, fun _ ↦ rfl,
        fun _ _ _ h ↦ h.elim id (fun h' ↦ (Finset.notMem_empty _ h'.2).elim)⟩
    | @insert j J _ ih =>
      obtain ⟨F, hF₀, hF⟩ := ih
      let F' : C(unitInterval × Z, Z) :=
        ⟨fun tv ↦ G j (tv.1, F tv), (G j).continuous.comp
          (continuous_fst.prodMk F.continuous)⟩
      refine ⟨F', fun v ↦ ?_, fun t v k hk z hz ↦ ?_⟩
      · change G j (0, F (0, v)) = v
        rw [hF₀, hzero]
      · apply (hlocal j t (F (t, v))).2 k z hz
        rcases hk with hs | ⟨ht, hk⟩
        · exact Or.inl (hF t v k (Or.inl hs))
        · rcases Finset.mem_insert.mp hk with he | he
          · exact Or.inr ⟨ht, he⟩
          · exact Or.inl (hF t v k (Or.inr ⟨ht, he⟩))
  obtain ⟨F, hF₀, hF⟩ := hfinite Finset.univ
  exact ⟨F, hF₀, fun v k ↦ hF 1 v k (Or.inr ⟨rfl, Finset.mem_univ k⟩),
    fun t v hv k ↦ hF t v k (Or.inl (hv k))⟩

private theorem outer_covering_base_change {Y Z P : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace P]
    {q : Y → Z} (hq : IsCoveringMap q) {g : P → Z} (hg : Continuous g) :
    IsCoveringMap (fun x : {x : P × Y // q x.2 = g x.1} ↦ x.val.1) := by
  let X := {x : P × Y // q x.2 = g x.1}
  let proj : X → P := fun x ↦ x.val.1
  let snd : X → Y := fun x ↦ x.val.2
  have hp : Continuous proj := continuous_fst.comp continuous_subtype_val
  have hs : Continuous snd := continuous_snd.comp continuous_subtype_val
  intro a
  obtain ⟨hD, U, haU, hU, _, E, hE⟩ := hq (g a)
  let V := g ⁻¹' U
  let I := q ⁻¹' {g a}
  let yU (x : proj ⁻¹' V) : q ⁻¹' U := ⟨snd x.val, by
    change q (snd x.val) ∈ U
    rw [show q (snd x.val) = g (proj x.val) from x.val.property]
    exact x.property⟩
  let xU (u : V) : U := ⟨g u.val, u.property⟩
  let back (ui : V × I) := E.symm (xU ui.1, ui.2)
  have hback (ui : V × I) : q (back ui).val = g ui.1.val := by
    have h := hE (back ui)
    change (E (E.symm (xU ui.1, ui.2))).1.val = q (back ui).val at h
    rw [E.apply_symm_apply] at h
    exact h.symm
  let H : (proj ⁻¹' V) ≃ₜ V × I :=
    { toFun := fun x ↦ (⟨proj x.val, x.property⟩, (E (yU x)).2)
      invFun := fun ui ↦ ⟨⟨(ui.1.val, (back ui).val), hback ui⟩, ui.1.property⟩
      left_inv := fun x ↦ by
        have h : (xU ⟨proj x.val, x.property⟩, (E (yU x)).2) = E (yU x) := by
          apply Prod.ext
          · exact Subtype.ext (x.val.property.symm.trans (hE (yU x)).symm)
          · rfl
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        · change (E.symm (xU ⟨proj x.val, x.property⟩, (E (yU x)).2)).val = snd x.val
          rw [h, E.symm_apply_apply]
      right_inv := fun ui ↦ by
        refine Prod.ext ?_ ?_
        · rfl
        · change (E (E.symm (xU ui.1, ui.2))).2 = ui.2
          rw [E.apply_symm_apply]
      continuous_toFun := ((hp.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp (E.continuous.comp
          ((hs.comp continuous_subtype_val).subtype_mk _)))
      continuous_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (E.symm.continuous.comp
          ((((hg.comp continuous_subtype_val).subtype_mk _).comp continuous_fst).prodMk
            continuous_snd)))).subtype_mk _).subtype_mk _ }
  have hV : IsOpen V := hU.preimage hg
  have heven : IsEvenlyCovered proj a I :=
    ⟨hD, V, haU, hV, hV.preimage hp, H, fun _ ↦ rfl⟩
  exact heven.to_isEvenlyCovered_preimage

/-- Extend the strict outer transport along the unramified collar to its inner boundary.
Source: the family collar construction. -/
private theorem closed_outer_transport_step [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val)
    {V₁ : Set B} (hV₁ : IsOpen V₁) (hcV₁ : c ∈ V₁) (hV₁V : V₁ ⊆ V) :
    ∃ H₀ : closedOuterSource (β := β) (f := f) (p := p) c V₁ (ρ / 2) ≃ₜ
        closedOuterTarget (β := β) (π := π) (σ := σ) (p := p) c V₁ (ρ / 2),
      (∀ q, π (H₀ q).val.val = q.val.1.val) ∧
      (∀ q, σ (H₀ q).val.val = f c q.val.2) ∧
      ∀ (q) (hq : q.val.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2)),
        (H₀ q).val.val = (Ψ (⟨q.val.1.val, hV₁V q.val.1.property⟩, ⟨q.val.2, hq⟩)).val := by
  have hsmall₁ : ∀ t ∈ V₁, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2 :=
    fun t ht ↦ hsmall t (hV₁V ht)
  have hcover := isCoveringMap_of_isLocalHomeomorph_of_isProperMap_aux
    (closed_outer_isLocalHomeomorph A hβ c hρ hsmall₁)
    (closed_outer_isProperMap A hπ c (ρ := ρ) (V := V₁))
  let Z : Set (OnePoint ℂ) := {v | ∀ (j : Fin r) (z : ℂ),
    v = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)}
  let U := closedOuterSource (β := β) (f := f) (p := p) c V₁ (ρ / 2)
  let Y := closedOuterTarget (β := β) (π := π) (σ := σ) (p := p) c V₁ (ρ / 2)
  let q : Y → ↥V₁ × Z := fun y ↦
    (⟨π y.val.val, y.val.property⟩, ⟨σ y.val.val, y.property⟩)
  let b : U → ↥V₁ × Z := fun u ↦ (u.val.1, ⟨f c u.val.2, u.property⟩)
  let flatten : Y ≃ₜ {x : X // π x ∈ V₁ ∧ ∀ (j : Fin r) (z : ℂ),
      σ x = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)} :=
    { toFun := fun y ↦ ⟨y.val.val, y.val.property, y.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hq : IsCoveringMap q := hcover.comp_homeomorph flatten
  let g : ↥V₁ × Z → ↥V₁ × Z := fun v ↦ (⟨c, hcV₁⟩, v.2)
  have hg : Continuous g := continuous_const.prodMk continuous_snd
  let L := {x : (↥V₁ × Z) × Y // q x.2 = g x.1}
  have hfibre (l : L) : π l.val.2.val.val = c :=
    congrArg (fun z : ↥V₁ × Z ↦ z.1.val) l.property
  let y (l : L) := (e c).symm ⟨l.val.2.val.val, hfibre l⟩
  have hy (l : L) : f c (y l) = l.val.1.2.val := by
    rw [← A.sphere_fibre, Homeomorph.apply_symm_apply]
    exact congrArg (fun z : ↥V₁ × Z ↦ z.2.val) l.property
  have he (u : U) : σ (e c u.val.2).val = f c u.val.2 := A.sphere_fibre c u.val.2
  let eu (u : U) : Y :=
    ⟨⟨(e c u.val.2).val, (e c u.val.2).property.symm ▸ hcV₁⟩,
      fun j z hz ↦ u.property j z ((he u).symm.trans hz)⟩
  let h : U ≃ₜ L :=
    { toFun := fun u ↦ ⟨(b u, eu u), Prod.ext
        (Subtype.ext (e c u.val.2).property) (Subtype.ext (he u))⟩
      invFun := fun l ↦ ⟨(l.val.1.1, y l), fun j z hz ↦
        l.val.1.2.property j z ((hy l).symm.trans hz)⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        · change (e c).symm ((e c) u.val.2) = u.val.2
          exact (e c).symm_apply_apply _
      right_inv := fun l ↦ by
        apply Subtype.ext
        apply Prod.ext
        · exact Prod.ext rfl (Subtype.ext (hy l))
        · apply Subtype.ext
          apply Subtype.ext
          change (e c ((e c).symm ⟨l.val.2.val.val, hfibre l⟩)).val = l.val.2.val.val
          rw [Homeomorph.apply_symm_apply]
      continuous_toFun := by
        letI := A.chart
        have hc : Continuous (fun u : U ↦ f c u.val.2) :=
          (((A.sphere_holomorphic.continuous.comp continuous_subtype_val).comp
            (e c).continuous).comp (continuous_snd.comp continuous_subtype_val)).congr
              (fun u ↦ he u)
        have hb : Continuous b :=
          (continuous_fst.comp continuous_subtype_val).prodMk (hc.subtype_mk _)
        have heu : Continuous eu :=
          ((continuous_subtype_val.comp ((e c).continuous.comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _).subtype_mk _
        exact (hb.prodMk heu).subtype_mk _
      continuous_invFun := by
        have hcy : Continuous y := (e c).symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
        exact ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          hcy).subtype_mk _ }
  have hb : IsCoveringMap b := (outer_covering_base_change hq hg).comp_homeomorph h
  let S : Set (↥V₁ × Z) := {v | ∀ (j : Fin r) (z : ℂ),
    v.2.val = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}
  have hsepR (j k : Fin r) (hjk : j ≠ k) :
      12 * (ρ / 2) < dist (p (β c) j) (p (β c) k) := by
    rw [dist_eq_norm]
    linarith only [hsep j k hjk]
  obtain ⟨G, hG₀, hG₁, hGS⟩ :=
    exists_outer_base_collar (p (β c)) (half_pos hρ) hsepR
  let F : C(unitInterval × (↥V₁ × Z), ↥V₁ × Z) :=
    ⟨fun tv ↦ (tv.2.1, G (tv.1, tv.2.2)), (continuous_fst.comp continuous_snd).prodMk
      (G.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  have hF₀ (z : ↥V₁ × Z) : F (0, z) = z := Prod.ext rfl (hG₀ z.2)
  have hF₁ (z : ↥V₁ × Z) : F (1, z) ∈ S := hG₁ z.2
  have hFS (t : unitInterval) (z : ↥V₁ × Z) (hz : z ∈ S) : F (t, z) ∈ S := hGS t z.2 hz
  let i (u : b ⁻¹' S) : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) :=
    (⟨u.val.val.1.val, hV₁V u.val.val.1.property⟩, ⟨u.val.val.2, u.property⟩)
  let includeTarget (x : q ⁻¹' S) : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
      σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} :=
    ⟨x.val.val.val, hV₁V x.val.val.property, x.property⟩
  have hback (x : q ⁻¹' S) : (Ψ.symm (includeTarget x)).1.val ∈ V₁ := by
    have hx := hΨπ (Ψ.symm (includeTarget x))
    rw [Ψ.apply_symm_apply] at hx
    exact hx ▸ x.val.val.property
  let φ : (b ⁻¹' S) ≃ₜ (q ⁻¹' S) :=
    { toFun := fun u ↦
        ⟨⟨⟨(Ψ (i u)).val, (hΨπ (i u)).symm ▸ u.val.val.1.property⟩,
          fun j z hz ↦ ((Ψ (i u)).property.2 j z hz).le⟩, (Ψ (i u)).property.2⟩
      invFun := fun x ↦
        ⟨⟨(⟨(Ψ.symm (includeTarget x)).1.val, hback x⟩, (Ψ.symm (includeTarget x)).2.val),
          fun j z hz ↦ ((Ψ.symm (includeTarget x)).2.property j z hz).le⟩, (Ψ.symm (includeTarget x)).2.property⟩
      left_inv := fun u ↦ by
        have hi := Ψ.symm_apply_apply (i u)
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (Subtype.ext (congrArg (fun v ↦ v.1.val) hi))
          (congrArg (fun v ↦ v.2.val) hi)
      right_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        have hx := congrArg (fun y ↦ y.val) (Ψ.apply_symm_apply (includeTarget x))
        exact hx
      continuous_toFun := by
        have hi : Continuous i := by
          have hc := continuous_subtype_val.comp
            (continuous_subtype_val : Continuous (Subtype.val : (b ⁻¹' S) → U))
          exact ((continuous_subtype_val.comp (continuous_fst.comp hc)).subtype_mk _).prodMk
            ((continuous_snd.comp hc).subtype_mk _)
        exact (((continuous_subtype_val.comp (Ψ.continuous.comp hi)).subtype_mk
          _).subtype_mk _).subtype_mk _
      continuous_invFun := by
        have hj : Continuous includeTarget := (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        have hx := Ψ.symm.continuous.comp hj
        exact ((((continuous_subtype_val.comp (continuous_fst.comp hx)).subtype_mk _).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp hx))).subtype_mk _).subtype_mk _ }
  have hφ (u : b ⁻¹' S) : q (φ u).val = b u.val :=
    Prod.ext (Subtype.ext (hΨπ (i u))) (Subtype.ext (hΨσ (i u)))
  obtain ⟨H, hH, hHS⟩ := extend_covering_iso_along_collar hb hq S F hF₀ hF₁ hFS φ hφ
  refine ⟨H, fun u ↦ congrArg (fun z : ↥V₁ × Z ↦ z.1.val) (hH u),
    fun u ↦ congrArg (fun z : ↥V₁ × Z ↦ z.2.val) (hH u), fun u hu ↦ ?_⟩
  exact congrArg (fun y : Y ↦ y.val.val) (hHS ⟨u, hu⟩)

private theorem closed_outer_iff_on_inner_disc {v : OnePoint ℂ} {z : ℂ}
    (hv : v = (z : OnePoint ℂ)) {centre : Fin r → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖centre j - centre j'‖)
    (j : Fin r) (hz : dist z (centre j) ≤ ρ / 2) :
    (∀ (k : Fin r) (w : ℂ), v = (w : OnePoint ℂ) → ρ / 2 ≤ dist w (centre k)) ↔
      dist z (centre j) = ρ / 2 := by
  constructor
  · intro h
    exact le_antisymm hz (h j z hv)
  · intro h k w hw
    have heq : z = w := OnePoint.coe_injective (hv.symm.trans hw)
    subst w
    by_cases hk : j = k
    · subst k
      exact h.ge
    · have hfar := hsep j k hk
      rw [← dist_eq_norm] at hfar
      have htriangle := dist_triangle (centre j) z (centre k)
      rw [dist_comm (centre j) z, h] at htriangle
      linarith

/-- An open chart is relatively closed on a region covered by disjoint open charts.
Intersecting with a closed subregion therefore gives a closed patch in the ambient space. -/
private theorem isClosed_chart_patch {Y I : Type*} [TopologicalSpace Y]
    {W : I → Set Y} (hopen : ∀ i, IsOpen (W i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (W i) (W j)))
    {K : Set Y} (hK : IsClosed K) (hcover : K ⊆ ⋃ j, W j) (i : I) :
    IsClosed (K ∩ W i) := by
  have heq : K ∩ W i = K ∩ (⋃ j : {j : I // j ≠ i}, W j.val)ᶜ := by
    ext y
    constructor
    · rintro ⟨hyK, hyi⟩
      refine ⟨hyK, ?_⟩
      intro hy
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hdisj j.property) hyj hyi
    · rintro ⟨hyK, hy⟩
      obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (hcover hyK)
      by_cases hji : j = i
      · exact ⟨hyK, hji ▸ hyj⟩
      · exact False.elim (hy (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩))
  rw [heq]
  exact hK.inter (isOpen_iUnion (fun j : {j : I // j ≠ i} ↦ hopen j.val)).isClosed_compl

/-- A connected seam fibre lies in a single member of a disjoint open chart cover. -/
private theorem seam_fibre_mem_chart {Y I : Type*} [TopologicalSpace Y]
    {W : I → Set Y} (hopen : ∀ i, IsOpen (W i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (W i) (W j)))
    {K : Set Y} (hK : IsPreconnected K) (hcover : K ⊆ ⋃ j, W j)
    {i : I} {y : Y} (hy : y ∈ K) (hyi : y ∈ W i) :
    K ⊆ W i := by
  classical
  intro z hz
  obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp (hcover hz)
  by_cases hji : j = i
  · exact hji ▸ hzj
  · let U : Set Y := ⋃ k : {k : I // k ≠ i}, W k.val
    have hKU : K ⊆ W i ∪ U := by
      intro x hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcover hx)
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hxk)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hki⟩, hxk⟩)
    obtain ⟨x, _, hxi, hxU⟩ :=
      hK (W i) U (hopen i) (isOpen_iUnion (fun k ↦ hopen k.val)) hKU
        ⟨y, hy, hyi⟩ ⟨z, hz, Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hzj⟩⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    exact False.elim (Set.disjoint_left.mp (hdisj k.property) hxk hxi)

/-- The chart containing a continuous seam section is locally constant. -/
private theorem isClopen_seam_locus {P Y I : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {W : I → Set Y} (hopen : ∀ i, IsOpen (W i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (W i) (W j)))
    {sectionPoint : P → Y} (hsection : Continuous sectionPoint)
    (hcover : ∀ t, sectionPoint t ∈ ⋃ i, W i) (i : I) :
    IsClopen (sectionPoint ⁻¹' W i) := by
  refine ⟨?_, (hopen i).preimage hsection⟩
  have h : (sectionPoint ⁻¹' W i)ᶜ = ⋃ j : {j : I // j ≠ i}, sectionPoint ⁻¹' W j.val := by
    ext t
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover t)
      have hji : j ≠ i := fun e ↦ ht (e ▸ hj)
      exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
    · intro ht hi
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
      exact Set.disjoint_left.mp (hdisj j.property) hj hi
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion (fun j ↦ (hopen j.val).preimage hsection)

/-- A displaced power circle is connected because it is the continuous image of
the centred power circle under multiplication by a root of the displacement factor. -/
private theorem isPreconnected_shifted_power_circle {k : ℕ} (hk : 0 < k)
    {d : ℂ} {R : ℝ} (hd : ‖d‖ < R) :
    IsPreconnected {z : ℂ | ‖d + z ^ k‖ = R} := by
  have hR : 0 < R := (norm_nonneg d).trans_lt hd
  let K : Set ℂ := {z | ‖z ^ k‖ = R}
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (R : ℂ) hk
  have hnu : ‖u ^ k‖ = R := by rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hK : IsPreconnected K := by
    have hEq : K = Metric.sphere (0 : ℂ) ‖u‖ := by
      ext z
      change ‖z ^ k‖ = R ↔ dist z 0 = ‖u‖
      rw [dist_zero_right, ← hnu, norm_pow, norm_pow]
      exact ⟨(pow_left_inj₀ (norm_nonneg z) (norm_nonneg u) hk.ne').mp, fun h ↦ congrArg (· ^ k) h⟩
    rw [hEq]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ (norm_nonneg _)).isPreconnected
  let a (z : ℂ) := 1 - d / z ^ k
  let b (z : ℂ) := a z ^ ((k : ℂ)⁻¹)
  have ha (z : ℂ) (hz : z ∈ K) : 0 < (a z).re := by
    have hn : ‖d / z ^ k‖ < 1 := by
      rw [norm_div, show ‖z ^ k‖ = R from hz]
      exact (div_lt_iff₀ hR).mpr (by rwa [one_mul])
    dsimp [a]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hn)
  have hb (z : ℂ) : b z ^ k = a z := Complex.cpow_nat_inv_pow _ hk.ne'
  have hcb : ContinuousOn b K := by
    intro z hz
    have hz' : z ^ k ≠ 0 := norm_pos_iff.mp (show 0 < ‖z ^ k‖ from
      (show ‖z ^ k‖ = R from hz).symm ▸ hR)
    have ha' : ContinuousAt a z := continuousAt_const.sub
      (continuousAt_const.div (continuous_id.continuousAt.pow k) hz')
    have hexp : 0 < ((k : ℂ)⁻¹).re := by
      rw [Complex.inv_re, Complex.natCast_re]
      exact div_pos (by exact_mod_cast hk) (Complex.normSq_pos.mpr (by exact_mod_cast hk.ne'))
    exact ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl (ha z hz).le) hexp).comp
      ha').continuousWithinAt
  let F (z : ℂ) := b z * z
  have hF (z : ℂ) (hz : z ∈ K) : d + F z ^ k = z ^ k := by
    have hn : z ^ k ≠ 0 := norm_pos_iff.mp (show 0 < ‖z ^ k‖ from
      (show ‖z ^ k‖ = R from hz).symm ▸ hR)
    dsimp [F]
    rw [mul_pow, hb]
    dsimp [a]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn]
    abel
  have hEq : F '' K = {z : ℂ | ‖d + z ^ k‖ = R} := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      change ‖d + F v ^ k‖ = R
      rw [hF v hv]
      exact hv
    · intro hz
      change ‖d + z ^ k‖ = R at hz
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (d + z ^ k) hk
      have hvK : v ∈ K := show ‖v ^ k‖ = R from hv.symm ▸ hz
      have hbv : b v ≠ 0 := by
        intro h
        have hp := hb v
        rw [h, zero_pow hk.ne'] at hp
        have hpos := ha v hvK
        rw [← hp, Complex.zero_re] at hpos
        exact (lt_irrefl 0 hpos)
      have hroot : (z / b v) ^ k = v ^ k := by
        rw [div_pow]
        apply (div_eq_iff (pow_ne_zero k hbv)).2
        have h := hF v hvK
        change d + (b v * v) ^ k = v ^ k at h
        rw [mul_pow, mul_comm] at h
        calc
          z ^ k = v ^ k - d := by rw [hv]; abel
          _ = v ^ k * b v ^ k := by
            have hs := congrArg (fun x : ℂ ↦ x - d) h
            exact hs.symm.trans (by abel)
      have harg : a (z / b v) = a v := by simp only [a, hroot]
      refine ⟨z / b v, show ‖(z / b v) ^ k‖ = R from hroot.symm ▸ hvK, ?_⟩
      change a (z / b v) ^ ((k : ℂ)⁻¹) * (z / b v) = z
      rw [harg]
      exact mul_div_cancel₀ _ hbv
  rw [← hEq]
  exact hK.image F (hcb.mul continuous_id.continuousOn)

/-- A bijective root coordinate on a closed patch has continuous inverse over
a proper parameter projection. -/
private theorem closed_root_chart {Y P : Type*} [TopologicalSpace Y] [TopologicalSpace P]
    {q : Y → P} (hq : IsProperMap q) {K : Set Y} (hK : IsClosed K)
    {w : K → ℂ} (hw : Continuous w) {M : Set (P × ℂ)}
    (hM : ∀ x : K, (q x.val, w x) ∈ M)
    (hbij : Function.Bijective (fun x : K ↦ (⟨(q x.val, w x), hM x⟩ : M))) :
    ∃ H : K ≃ₜ M, ∀ x : K, (H x).val = (q x.val, w x) := by
  let F (x : K) : P × ℂ := (q x.val, w x)
  have hc : Continuous F := (hq.continuous.comp continuous_subtype_val).prodMk hw
  have hg : IsProperMap (fun x : K ↦ (x, w x)) := by
    refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_graph hw, ?_⟩
    have heq : Set.range (fun x : K ↦ (x, w x)) = {p : K × ℂ | p.2 = w p.1} := by
      ext ⟨x, z⟩
      constructor
      · rintro ⟨y, hy⟩
        rw [Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        rfl
      · intro h
        exact ⟨x, Prod.ext rfl h.symm⟩
    rw [heq]
    exact isClosed_eq continuous_snd (hw.comp continuous_fst)
  have hp : IsProperMap F :=
    (((hq.comp hK.isClosedEmbedding_subtypeVal.isProperMap).prodMap isProperMap_id).comp hg)
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
    (hc.subtype_mk _) (hp.isClosedMap.codRestrict hM), fun _ ↦ rfl⟩

/-- A fixed-parameter boundary of a closed root chart inherits connectedness
from its coordinate circle. -/
private theorem isPreconnected_chart_seam {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {R : ℝ} {k : ℕ} (hk : 0 < k) (d : P → ℂ) (t : P) (hd : ‖d t‖ < R)
    (S K : Set Y) (b : Y → P)
    (H : K ≃ₜ {z : P × ℂ // ‖d z.1 + z.2 ^ k‖ ≤ R})
    (hbase : ∀ x : K, (H x).val.1 = b x.val)
    (hseam : ∀ x : K, x.val ∈ S ↔ ‖d (H x).val.1 + (H x).val.2 ^ k‖ = R) :
    IsPreconnected {x : S | x.val ∈ K ∧ b x.val = t} := by
  let M : Set ℂ := {z | ‖d t + z ^ k‖ = R}
  let g (z : M) : {v : P × ℂ // ‖d v.1 + v.2 ^ k‖ ≤ R} := ⟨(t, z.val), z.property.le⟩
  let j (z : M) : S := ⟨(H.symm (g z)).val, by
    apply (hseam _).2
    rw [H.apply_symm_apply]
    exact z.property⟩
  have hj : Continuous j :=
    (continuous_subtype_val.comp (H.symm.continuous.comp
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))).subtype_mk _
  have heq : Set.range j = {x : S | x.val ∈ K ∧ b x.val = t} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(H.symm (g z)).property, ?_⟩
      rw [← hbase, H.apply_symm_apply]
    · rintro ⟨hxK, hxt⟩
      let u : K := ⟨x.val, hxK⟩
      have hu : (H u).val.1 = t := (hbase u).trans hxt
      let z : M := ⟨(H u).val.2, by
        change ‖d t + (H u).val.2 ^ k‖ = R
        rw [← hu]
        exact (hseam u).1 x.property⟩
      have hz : g z = H u := Subtype.ext (Prod.ext hu.symm rfl)
      refine ⟨z, Subtype.ext ?_⟩
      change (H.symm (g z)).val = x.val
      rw [hz, H.symm_apply_apply]
  rw [← heq]
  letI : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_shifted_power_circle hk hd)
  exact isPreconnected_range hj

/-- A nonzero complex value has exactly as many roots as the positive power degree. -/
private theorem card_power_fibre {k : ℕ} (hk : 0 < k) {a : ℂ} (ha : a ≠ 0) :
    Nat.card {z : ℂ // z ^ k = a} = k := by
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a hk
  have hnu : u ≠ 0 := fun h ↦ ha (by rw [← hu, h, zero_pow hk.ne'])
  let F (v : rootsOfUnity k ℂ) : {z : ℂ // z ^ k = a} :=
    ⟨(v.val : ℂ) * u, by
      have hv := congrArg (fun x : ℂˣ ↦ (x : ℂ)) ((mem_rootsOfUnity k _).1 v.property)
      rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
      rw [mul_pow, hv, one_mul, hu]⟩
  have hF : Function.Bijective F := by
    constructor
    · intro v w h
      have h' := congrArg Subtype.val h
      apply Subtype.ext
      apply Units.ext
      exact mul_right_cancel₀ hnu h'
    · intro z
      have hz : z.val ≠ 0 := fun h ↦ ha (by rw [← z.property, h, zero_pow hk.ne'])
      let v : ℂˣ := Units.mk0 (z.val / u) (div_ne_zero hz hnu)
      have hv : v ∈ rootsOfUnity k ℂ := by
        apply (mem_rootsOfUnity k _).2
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        change (z.val / u) ^ k = 1
        rw [div_pow, z.property, hu, div_self ha]
      exact ⟨⟨v, hv⟩, Subtype.ext (div_mul_cancel₀ _ hnu)⟩
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm.trans (Complex.card_rootsOfUnity k)

/-- Restrict a root chart and its coordinate model to a parameter locus. -/
private def restrict_root_chart {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {K : Set Y} {M : Set (P × ℂ)} (H : K ≃ₜ M)
    (b : Y → P) (hbase : ∀ x : K, (H x).val.1 = b x.val)
    (L : Set P) :
    (K ∩ b ⁻¹' L : Set Y) ≃ₜ {z : L × ℂ // (z.1.val, z.2) ∈ M} where
  toFun x := ⟨(⟨(H ⟨x.val, x.property.1⟩).val.1, (hbase _).symm ▸ x.property.2⟩,
    (H ⟨x.val, x.property.1⟩).val.2), (H ⟨x.val, x.property.1⟩).property⟩
  invFun z := ⟨(H.symm ⟨(z.val.1.val, z.val.2), z.property⟩).val,
    (H.symm _).property, by
      change b (H.symm ⟨(z.val.1.val, z.val.2), z.property⟩).val ∈ L
      rw [← hbase, H.apply_symm_apply]
      exact z.val.1.property⟩
  left_inv x := by
    apply Subtype.ext
    change (H.symm (H ⟨x.val, x.property.1⟩)).val = x.val
    exact congrArg (fun y : K ↦ y.val) (H.symm_apply_apply ⟨x.val, x.property.1⟩)
  right_inv z := by
    have h := H.apply_symm_apply (⟨(z.val.1.val, z.val.2), z.property⟩ : M)
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x : M ↦ x.val.1) h))
      (congrArg (fun x : M ↦ x.val.2) h))
  continuous_toFun := by
    have h := continuous_subtype_val.comp (H.continuous.comp (continuous_subtype_val.subtype_mk (fun x : (K ∩ b ⁻¹' L : Set Y) ↦ x.property.1)))
    exact (((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h)).subtype_mk _
  continuous_invFun := by
    have h₀ : Continuous (fun z : {z : L × ℂ // (z.1.val, z.2) ∈ M} ↦ z.val) :=
      continuous_subtype_val
    have h := ((continuous_subtype_val.comp (continuous_fst.comp h₀)).prodMk
      (continuous_snd.comp h₀)).subtype_mk (fun z ↦ z.property)
    exact (continuous_subtype_val.comp (H.symm.continuous.comp h)).subtype_mk _

/-- A filled chart restricts to a chart of its intersection with the outer region. -/
private def root_boundary_chart {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {K S : Set Y} {F : P × ℂ → ℝ} {R : ℝ}
    (H : K ≃ₜ {z : P × ℂ // F z ≤ R})
    (hseam : ∀ x : K, x.val ∈ S ↔ F (H x).val = R) :
    {x : S // x.val ∈ K} ≃ₜ {z : P × ℂ // F z = R} where
  toFun x := ⟨(H ⟨x.val.val, x.property⟩).val, (hseam _).1 x.val.property⟩
  invFun z := ⟨⟨(H.symm ⟨z.val, z.property.le⟩).val, (hseam _).2 (by
    rw [H.apply_symm_apply]
    exact z.property)⟩, (H.symm _).property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (H.symm ⟨(H ⟨x.val.val, x.property⟩).val, _⟩).val = x.val.val
    exact congrArg Subtype.val (H.symm_apply_apply ⟨x.val.val, x.property⟩)
  right_inv z := by
    apply Subtype.ext
    change (H (H.symm ⟨z.val, z.property.le⟩)).val = z.val
    exact congrArg Subtype.val (H.apply_symm_apply ⟨z.val, z.property.le⟩)
  continuous_toFun := by
    have h := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x : {x : S // x.val ∈ K} ↦ x.property)
    exact (continuous_subtype_val.comp (H.continuous.comp h)).subtype_mk _
  continuous_invFun :=
    (((continuous_subtype_val.comp (H.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _).subtype_mk _)

set_option maxHeartbeats 400000 in
/-- Match each clopen source and target root-chart pair using the closed outer transport.
Source: the component-pair construction. -/
private theorem matched_radial_patches_step [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    {V₁ : Set B} (hV₁ : IsOpen V₁) (hcV₁ : c ∈ V₁) (hV₁V : V₁ ⊆ V)
    {m : ℕ} {idx : Fin m → Fin r} {n : Fin m → ℕ} {W : Fin m → Set X} {w : Fin m → X → ℂ}
    (hW : ∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k))
    (hdisj : Pairwise (fun k k' ↦ Disjoint (W k) (W k')))
    (hσW : ∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
      σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ))
    (hinj : ∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x')
    (hsurj : ∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
      ∃ x ∈ W k, π x = t ∧ w k x = z)
    (hcov : ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
      dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k)
    (H₀ : closedOuterSource (β := β) (f := f) (p := p) c V₁ (ρ / 2) ≃ₜ
      closedOuterTarget (β := β) (π := π) (σ := σ) (p := p) c V₁ (ρ / 2))
    (hH₀π : ∀ q, π (H₀ q).val.val = q.val.1.val)
    (hH₀σ : ∀ q, σ (H₀ q).val.val = f c q.val.2) :
    let S₀ := closedOuterSource (β := β) (f := f) (p := p) c V₁ (ρ / 2)
    let T₀ := closedOuterTarget (β := β) (π := π) (σ := σ) (p := p) c V₁ (ρ / 2)
    ∃ (a : ℕ) (S : Fin a → Set (↥V₁ × C c)) (T : Fin a → Set {x : X // π x ∈ V₁})
      (D : ∀ i, RadialSeamPatch (P := ↥V₁) (ρ / 2) (S i) (T i)),
      (∀ i, IsClosed (S i) ∧ IsClosed (T i)) ∧
      (∀ q, q ∈ S₀ ∨ ∃ i, q ∈ S i) ∧ (∀ x, x ∈ T₀ ∨ ∃ i, x ∈ T i) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
      (∀ i (q : S i), ((D i).source q).val.1.val = q.val.1) ∧
      (∀ i (x : T i), ((D i).target x).val.1.val.val = π x.val.val) ∧
      (∀ i (q : S i), q.val ∈ S₀ ↔ ‖((D i).source q).val.2 ^ (D i).degree‖ = ρ / 2) ∧
      (∀ i (x : T i), x.val ∈ T₀ ↔
        ‖(D i).shift ((D i).target x).val.1 + ((D i).target x).val.2 ^ (D i).degree‖ =
          ρ / 2) ∧
      ∀ i (q : S i) (hq : q.val ∈ S₀)
        (hb : ‖((D i).source q).val.2 ^ (D i).degree‖ = ρ / 2),
        ∃ hx : (H₀ ⟨q.val, hq⟩).val ∈ T i,
          ((D i).target ⟨(H₀ ⟨q.val, hq⟩).val, hx⟩).val =
            ((D i).seam ⟨((D i).source q).val, hb⟩).val := by
  classical
  have hsourceBoundary (q : ↥V₁ × C c) (j : Fin r) (z : ℂ)
      (hz : f c q.2 = (z : OnePoint ℂ)) (hd : dist z (p (β c) j) ≤ ρ / 2) :
      q ∈ closedOuterSource (β := β) (f := f) (p := p) c V₁ (ρ / 2) ↔
        dist z (p (β c) j) = ρ / 2 := by
    exact closed_outer_iff_on_inner_disc hz hρ hsep j hd
  have htargetBoundary (x : {x : X // π x ∈ V₁}) (j : Fin r) (z : ℂ)
      (hz : σ x.val = (z : OnePoint ℂ)) (hd : dist z (p (β c) j) ≤ ρ / 2) :
      x ∈ closedOuterTarget (β := β) (π := π) (σ := σ) (p := p) c V₁ (ρ / 2) ↔
        dist z (p (β c) j) = ρ / 2 := by
    exact closed_outer_iff_on_inner_disc hz hρ hsep j hd
  letI := A.chart
  have hσ : Continuous σ := A.sphere_holomorphic.continuous
  let targetDisc (j : Fin r) : Set {x : X // π x ∈ V₁} :=
    (σ ∘ Subtype.val) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (p (β c) j) (ρ / 2))
  have htargetDiscClosed (j : Fin r) : IsClosed (targetDisc j) :=
    ((isCompact_closedBall (p (β c) j) (ρ / 2)).image OnePoint.continuous_coe).isClosed.preimage
      (hσ.comp continuous_subtype_val)
  have htargetDiscCover (j : Fin r) :
      targetDisc j ⊆ ⋃ k, (Subtype.val : {x : X // π x ∈ V₁} → X) ⁻¹' W k := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨k, _, hk⟩ := hcov x.val x.property j z hzx.symm
      ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hρ))
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have htargetPatchClosed (j : Fin r) (k : Fin m) :
      IsClosed (targetDisc j ∩ (Subtype.val : {x : X // π x ∈ V₁} → X) ⁻¹' W k) :=
    isClosed_chart_patch (fun l ↦ (hW l).2.1.preimage continuous_subtype_val)
      (fun _ _ h ↦ Disjoint.preimage _ (hdisj h)) (htargetDiscClosed j) (htargetDiscCover j) k
  have htargetIndex (j : Fin r) (k : Fin m) (x : {x : X // π x ∈ V₁})
      (hx : x ∈ targetDisc j) (hk : x.val ∈ W k) : idx k = j := by
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨l, hl, hxl⟩ := hcov x.val x.property j z hzx.symm
      ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hρ))
    by_cases hkl : k = l
    · exact hkl.symm ▸ hl
    · exact False.elim (Set.disjoint_left.mp (hdisj hkl) hk hxl)
  let Y := {x : X // π x ∈ V₁}
  let q (x : Y) : ↥V₁ := ⟨π x.val, x.property⟩
  have hq : IsProperMap q := hπ.restrictPreimage V₁
  let targetPatch (k : Fin m) : Set Y := targetDisc (idx k) ∩ Subtype.val ⁻¹' W k
  let shift (k : Fin m) (t : ↥V₁) := p (β t.val) (idx k) - p (β c) (idx k)
  let targetModel (k : Fin m) : Set (↥V₁ × ℂ) := {z | ‖shift k z.1 + z.2 ^ n k‖ ≤ ρ / 2}
  have htargetNorm (k : Fin m) (x : targetPatch k) :
      (q x.val, w k x.val.val) ∈ targetModel k := by
    obtain ⟨z, hz, hzx⟩ := x.property.1
    have he := OnePoint.coe_injective (hzx.trans (hσW k _ x.property.2).2)
    have hnorm := Metric.mem_closedBall.mp hz
    rw [he, dist_eq_norm] at hnorm
    change ‖p (β (π x.val.val)) (idx k) - p (β c) (idx k) + w k x.val.val ^ n k‖ ≤ ρ / 2
    convert hnorm using 2 <;> abel
  have htargetChart (k : Fin m) : ∃ H : targetPatch k ≃ₜ targetModel k,
      ∀ x : targetPatch k, (H x).val = (q x.val, w k x.val.val) := by
    apply closed_root_chart hq (htargetPatchClosed (idx k) k)
      (((hW k).2.2.comp_continuous (continuous_subtype_val.comp continuous_subtype_val))
        (fun x ↦ x.property.2)) (htargetNorm k)
    constructor
    · intro x y h
      have hqxy := congrArg (fun z : targetModel k ↦ z.val.1.val) h
      have hwxy := congrArg (fun z : targetModel k ↦ z.val.2) h
      exact Subtype.ext (Subtype.ext (hinj k _ x.property.2 _ y.property.2 hqxy hwxy))
    · intro z
      have hlt : ‖p (β z.val.1.val) (idx k) + z.val.2 ^ n k - p (β c) (idx k)‖ < ρ := by
        have hn := z.property
        change ‖p (β z.val.1.val) (idx k) - p (β c) (idx k) + z.val.2 ^ n k‖ ≤ ρ / 2 at hn
        rw [show p (β z.val.1.val) (idx k) + z.val.2 ^ n k - p (β c) (idx k) =
          p (β z.val.1.val) (idx k) - p (β c) (idx k) + z.val.2 ^ n k by abel]
        exact hn.trans_lt (half_lt_self hρ)
      obtain ⟨x, hx, hπx, hwx⟩ := hsurj k _ z.val.1.property _ hlt
      have hd : dist (p (β (π x)) (idx k) + w k x ^ n k) (p (β c) (idx k)) ≤ ρ / 2 := by
        rw [hπx, hwx, dist_eq_norm]
        change ‖p (β z.val.1.val) (idx k) + z.val.2 ^ n k - p (β c) (idx k)‖ ≤ ρ / 2
        rw [show p (β z.val.1.val) (idx k) + z.val.2 ^ n k - p (β c) (idx k) =
          shift k z.val.1 + z.val.2 ^ n k by dsimp [shift]; abel]
        exact z.property
      let x' : targetPatch k := ⟨⟨x, (hσW k x hx).1⟩,
        ⟨⟨_, Metric.mem_closedBall.mpr hd, (hσW k x hx).2.symm⟩, hx⟩⟩
      exact ⟨x', Subtype.ext (Prod.ext (Subtype.ext hπx) hwx)⟩
  let P := ↥V₁
  let ref (u : P × C c) : Y := ⟨(e c u.2).val, (e c u.2).property.symm ▸ hcV₁⟩
  have href : Continuous ref :=
    (continuous_subtype_val.comp ((e c).continuous.comp continuous_snd)).subtype_mk _
  let sourcePatch (k : Fin m) : Set (P × C c) := ref ⁻¹' targetPatch k
  let sourceModel (k : Fin m) : Set (P × ℂ) := {z | ‖z.2 ^ n k‖ ≤ ρ / 2}
  have hrefσ (k : Fin m) (u : sourcePatch k) :
      f c u.val.2 = ((p (β c) (idx k) + w k (ref u.val).val ^ n k : ℂ) : OnePoint ℂ) := by
    rw [← A.sphere_fibre c u.val.2]
    have h := (hσW k _ u.property.2).2
    change σ (e c u.val.2).val =
      ((p (β (π (e c u.val.2).val)) (idx k) + w k (e c u.val.2).val ^ n k : ℂ) : OnePoint ℂ) at h
    rw [(e c u.val.2).property] at h
    exact h
  have hsourceNorm (k : Fin m) (u : sourcePatch k) :
      (u.val.1, w k (ref u.val).val) ∈ sourceModel k := by
    obtain ⟨z, hz, hzx⟩ := u.property.1
    have he : z = p (β c) (idx k) + w k (ref u.val).val ^ n k :=
      OnePoint.coe_injective (hzx.trans ((A.sphere_fibre c u.val.2).trans (hrefσ k u)))
    have hd := Metric.mem_closedBall.mp hz
    rw [he, dist_eq_norm, add_sub_cancel_left] at hd
    exact hd
  have hsourceChart (k : Fin m) : ∃ H : sourcePatch k ≃ₜ sourceModel k,
      ∀ u : sourcePatch k, (H u).val = (u.val.1, w k (ref u.val).val) := by
    apply closed_root_chart isProperMap_fst_of_compactSpace
      ((htargetPatchClosed (idx k) k).preimage href)
      ((hW k).2.2.comp_continuous (continuous_subtype_val.comp (href.comp continuous_subtype_val))
        (fun u ↦ u.property.2)) (hsourceNorm k)
    constructor
    · intro u v h
      have hp := congrArg (fun z : sourceModel k ↦ z.val.1) h
      have hw := congrArg (fun z : sourceModel k ↦ z.val.2) h
      have hx := hinj k _ u.property.2 _ v.property.2
        ((e c u.val.2).property.trans (e c v.val.2).property.symm) hw
      exact Subtype.ext (Prod.ext hp ((e c).injective (Subtype.ext hx)))
    · intro z
      have hlt : ‖p (β c) (idx k) + z.val.2 ^ n k - p (β c) (idx k)‖ < ρ := by
        rw [add_sub_cancel_left]
        exact z.property.trans_lt (half_lt_self hρ)
      obtain ⟨x, hx, hπx, hwx⟩ := hsurj k c hcV₁ _ hlt
      let y := (e c).symm ⟨x, hπx⟩
      have hy : (e c y).val = x := congrArg Subtype.val ((e c).apply_symm_apply ⟨x, hπx⟩)
      have hm : (z.val.1, y) ∈ sourcePatch k := by
        change ref (z.val.1, y) ∈ targetPatch k
        have he : ref (z.val.1, y) = ⟨x, (hσW k x hx).1⟩ := Subtype.ext hy
        rw [he]
        refine ⟨⟨_, Metric.mem_closedBall.mpr ?_, (hσW k x hx).2.symm⟩, hx⟩
        rw [hπx, hwx, dist_eq_norm, add_sub_cancel_left]
        exact z.property
      exact ⟨⟨(z.val.1, y), hm⟩, Subtype.ext (Prod.ext rfl ((congrArg (w k) hy).trans hwx))⟩
  choose SChart hSChart using hsourceChart
  choose TChart hTChart using htargetChart
  have hshift (k : Fin m) : Continuous (shift k) := by
    have hp : Continuous (fun t : P ↦ p (β t.val)) :=
      A.branch_analytic.continuousOn.comp_continuous (hβ.continuous.comp continuous_subtype_val)
        (fun t ↦ ⟨t.val, rfl⟩)
    exact ((continuous_apply (idx k)).comp hp).sub continuous_const
  have hshiftSmall (k : Fin m) (t : P) : ‖shift k t‖ < ρ / 2 :=
    hsmall t.val (hV₁V t.property) (idx k)
  have hsourceSeam (k : Fin m) (u : sourcePatch k) :
      u.val ∈ closedOuterSource (β := β) (f := f) (p := p) c V₁ (ρ / 2) ↔
        ‖(SChart k u).val.2 ^ n k‖ = ρ / 2 := by
    rw [hSChart]
    have hd : dist (p (β c) (idx k) + w k (ref u.val).val ^ n k) (p (β c) (idx k)) ≤ ρ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hsourceNorm k u
    rw [hsourceBoundary u.val (idx k) _ (hrefσ k u) hd, dist_eq_norm, add_sub_cancel_left]
  have htargetSeam (k : Fin m) (x : targetPatch k) :
      x.val ∈ closedOuterTarget (β := β) (π := π) (σ := σ) (p := p) c V₁ (ρ / 2) ↔
        ‖shift k (TChart k x).val.1 + (TChart k x).val.2 ^ n k‖ = ρ / 2 := by
    rw [hTChart]
    have he : p (β (π x.val.val)) (idx k) + w k x.val.val ^ n k - p (β c) (idx k) =
        shift k (q x.val) + w k x.val.val ^ n k := by dsimp [shift, q]; abel
    have hd : dist (p (β (π x.val.val)) (idx k) + w k x.val.val ^ n k) (p (β c) (idx k)) ≤ ρ / 2 := by
      rw [dist_eq_norm, he]
      exact htargetNorm k x
    rw [htargetBoundary x.val (idx k) _ (hσW k _ x.property.2).2 hd, dist_eq_norm, he]
  let S₀ := closedOuterSource (β := β) (f := f) (p := p) c V₁ (ρ / 2)
  let T₀ := closedOuterTarget (β := β) (π := π) (σ := σ) (p := p) c V₁ (ρ / 2)
  let sOpen (k : Fin m) : Set S₀ := {u | (ref u.val).val ∈ W k}
  let tOpen (k : Fin m) : Set T₀ := {x | x.val.val ∈ W k}
  have hsOpen (k : Fin m) : IsOpen (sOpen k) :=
    (hW k).2.1.preimage (continuous_subtype_val.comp (href.comp continuous_subtype_val))
  have htOpen (k : Fin m) : IsOpen (tOpen k) :=
    (hW k).2.1.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hsDisj : Pairwise (fun i j ↦ Disjoint (sOpen i) (sOpen j)) :=
    fun _ _ h ↦ Disjoint.preimage _ (hdisj h)
  have htDisj : Pairwise (fun i j ↦ Disjoint (tOpen i) (tOpen j)) :=
    fun _ _ h ↦ Disjoint.preimage _ (hdisj h)
  let sFibre (i : Fin m) (t : P) : Set S₀ := {u | u.val ∈ sourcePatch i ∧ u.val.1 = t}
  let tFibre (j : Fin m) (t : P) : Set T₀ := {x | x.val ∈ targetPatch j ∧ q x.val = t}
  have hsConn (i : Fin m) (t : P) : IsPreconnected (sFibre i t) := by
    let H := (SChart i).trans (Homeomorph.setCongr (show sourceModel i =
        {z : P × ℂ | ‖(fun _ : P ↦ (0 : ℂ)) z.1 + z.2 ^ n i‖ ≤ ρ / 2} by
      ext z
      simp only [sourceModel, Set.mem_setOf_eq, zero_add]))
    exact isPreconnected_chart_seam (hW i).1 (fun _ ↦ 0) t
      (by rw [norm_zero]; exact half_pos hρ) S₀ (sourcePatch i) Prod.fst H
      (fun u ↦ congrArg Prod.fst (hSChart i u))
      (fun u ↦ by
        change u.val ∈ S₀ ↔ ‖0 + (SChart i u).val.2 ^ n i‖ = ρ / 2
        rw [zero_add]
        exact hsourceSeam i u)
  have htConn (j : Fin m) (t : P) : IsPreconnected (tFibre j t) :=
    isPreconnected_chart_seam (hW j).1 (shift j) t (hshiftSmall j t)
      T₀ (targetPatch j) q (TChart j) (fun x ↦ congrArg Prod.fst (hTChart j x)) (htargetSeam j)
  have hbase (u : S₀) : q (H₀ u).val = u.val.1 := Subtype.ext (hH₀π u)
  have hforwardDisc (i : Fin m) (t : P) (u : S₀) (hu : u ∈ sFibre i t) :
      (H₀ u).val ∈ targetDisc (idx i) := by
    obtain ⟨z, hz, hzx⟩ := hu.1.1
    exact ⟨z, hz, hzx.trans ((A.sphere_fibre c u.val.2).trans (hH₀σ u).symm)⟩
  have hbackDisc (j : Fin m) (t : P) (x : T₀) (hx : x ∈ tFibre j t) :
      ref (H₀.symm x).val ∈ targetDisc (idx j) := by
    obtain ⟨z, hz, hzx⟩ := hx.1.1
    have h := hH₀σ (H₀.symm x)
    rw [H₀.apply_symm_apply] at h
    exact ⟨z, hz, hzx.trans (h.trans (A.sphere_fibre c (H₀.symm x).val.2).symm)⟩
  have hforwardCover (i : Fin m) (t : P) : H₀ '' sFibre i t ⊆ ⋃ j, tOpen j := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (htargetDiscCover _ (hforwardDisc i t u hu))
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hbackCover (j : Fin m) (t : P) : H₀.symm '' tFibre j t ⊆ ⋃ i, sOpen i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (htargetDiscCover _ (hbackDisc j t x hx))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hreferencePoint (i : Fin m) : ∃ z : ℂ, ‖z ^ n i‖ = ρ / 2 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ρ / 2 : ℝ) : ℂ) (hW i).1
    exact ⟨z, by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]⟩
  choose zref hzref using hreferencePoint
  let mark (i : Fin m) (t : P) : sourceModel i := ⟨(t, zref i), (hzref i).le⟩
  let sectionPoint (i : Fin m) (t : P) : S₀ := ⟨((SChart i).symm (mark i t)).val, by
    apply (hsourceSeam i _).2
    rw [(SChart i).apply_symm_apply]
    exact hzref i⟩
  have hsection (i : Fin m) : Continuous (sectionPoint i) :=
    ((continuous_subtype_val.comp ((SChart i).symm.continuous.comp
      ((continuous_id.prodMk continuous_const).subtype_mk _))).subtype_mk _)
  have hsectionMem (i : Fin m) (t : P) : sectionPoint i t ∈ sFibre i t := by
    refine ⟨((SChart i).symm (mark i t)).property, ?_⟩
    have h := congrArg Prod.fst (hSChart i ((SChart i).symm (mark i t)))
    rw [(SChart i).apply_symm_apply] at h
    exact h.symm
  let locus (i j : Fin m) : Set P := (H₀ ∘ sectionPoint i) ⁻¹' tOpen j
  have hclopen (i j : Fin m) : IsClopen (locus i j) :=
    isClopen_seam_locus htOpen htDisj (H₀.continuous.comp (hsection i))
      (fun t ↦ hforwardCover i t ⟨sectionPoint i t, hsectionMem i t, rfl⟩) j
  have hindex (i j : Fin m) (t : P) (ht : t ∈ locus i j) : idx j = idx i :=
    htargetIndex _ j _ (hforwardDisc i t _ (hsectionMem i t)) ht
  have hpairForward (i j : Fin m) (t : P) (ht : t ∈ locus i j)
      (u : S₀) (hu : u ∈ sFibre i t) : H₀ u ∈ tFibre j t := by
    have h := seam_fibre_mem_chart htOpen htDisj
      ((hsConn i t).image H₀ H₀.continuous.continuousOn) (hforwardCover i t)
      (show H₀ (sectionPoint i t) ∈ H₀ '' sFibre i t from
        ⟨_, hsectionMem i t, rfl⟩) ht
    refine ⟨⟨?_, h ⟨u, hu, rfl⟩⟩, (hbase u).trans hu.2⟩
    rw [hindex i j t ht]
    exact hforwardDisc i t u hu
  have hpairBack (i j : Fin m) (t : P) (ht : t ∈ locus i j)
      (x : T₀) (hx : x ∈ tFibre j t) : H₀.symm x ∈ sFibre i t := by
    have hy := hpairForward i j t ht _ (hsectionMem i t)
    have hmark : sectionPoint i t ∈ H₀.symm '' tFibre j t :=
      ⟨_, hy, H₀.symm_apply_apply _⟩
    have h := seam_fibre_mem_chart hsOpen hsDisj
      ((htConn j t).image H₀.symm H₀.symm.continuous.continuousOn) (hbackCover j t)
      hmark (show sectionPoint i t ∈ sOpen i from (hsectionMem i t).1.2)
    have hb := hbase (H₀.symm x)
    rw [H₀.apply_symm_apply] at hb
    refine ⟨⟨?_, h ⟨x, hx, rfl⟩⟩, hb.symm.trans hx.2⟩
    rw [← hindex i j t ht]
    exact hbackDisc j t x hx
  have hdegree (i j : Fin m) (t : P) (ht : t ∈ locus i j) : n i = n j := by
    let a := zref i ^ n i
    let b := a - shift j t
    have ha : ‖a‖ = ρ / 2 := hzref i
    have han : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ half_pos hρ)
    have hbn : b ≠ 0 := by
      intro hb
      have h := sub_eq_zero.mp hb
      exact (hshiftSmall j t).ne (h ▸ ha)
    let U := {z : ℂ // z ^ n i = a}
    let Z := {z : ℂ // z ^ n j = b}
    have hU (z : U) : ‖z.val ^ n i‖ = ρ / 2 := z.property.symm ▸ ha
    have hZ (z : Z) : ‖shift j t + z.val ^ n j‖ = ρ / 2 := by
      rw [z.property, show shift j t + b = a by dsimp [b]; abel]
      exact ha
    let I (z : U) : sourceModel i := ⟨(t, z.val), (hU z).le⟩
    let J (z : Z) : targetModel j := ⟨(t, z.val), (hZ z).le⟩
    let src (z : U) : S₀ := ⟨((SChart i).symm (I z)).val,
      (hsourceSeam i _).2 (by rw [(SChart i).apply_symm_apply]; exact hU z)⟩
    let tgt (z : Z) : T₀ := ⟨((TChart j).symm (J z)).val,
      (htargetSeam j _).2 (by rw [(TChart j).apply_symm_apply]; exact hZ z)⟩
    have hs (z : U) : src z ∈ sFibre i t := by
      refine ⟨((SChart i).symm (I z)).property, ?_⟩
      have h := congrArg Prod.fst (hSChart i ((SChart i).symm (I z)))
      rw [(SChart i).apply_symm_apply] at h
      exact h.symm
    have hx (z : Z) : tgt z ∈ tFibre j t := by
      refine ⟨((TChart j).symm (J z)).property, ?_⟩
      have h := congrArg Prod.fst (hTChart j ((TChart j).symm (J z)))
      rw [(TChart j).apply_symm_apply] at h
      exact h.symm
    have heq (u : S₀) (hu : u ∈ sFibre i t) (x : T₀) (hx' : x ∈ tFibre j t)
        (h : H₀ u = x) :
        w j x.val.val ^ n j = w i (ref u.val).val ^ n i - shift j t := by
      have hσeq := hH₀σ u
      rw [h, (hσW j _ hx'.1.2).2, hrefσ i ⟨u.val, hu.1⟩] at hσeq
      have he := OnePoint.coe_injective hσeq
      have hπx : π x.val.val = t.val := congrArg Subtype.val hx'.2
      rw [hπx, hindex i j t ht] at he
      dsimp only [shift]
      rw [hindex i j t ht]
      linear_combination he
    let F (z : U) : Z := ⟨w j (H₀ (src z)).val.val, by
      rw [heq (src z) (hs z) _ (hpairForward i j t ht _ (hs z)) rfl]
      have hz := congrArg Prod.snd (hSChart i ((SChart i).symm (I z)))
      rw [(SChart i).apply_symm_apply] at hz
      change z.val = w i (ref (src z).val).val at hz
      rw [← hz, z.property]⟩
    have hF : Function.Bijective F := by
      constructor
      · intro z z' h
        have hz := hpairForward i j t ht _ (hs z)
        have hz' := hpairForward i j t ht _ (hs z')
        have hπx : π (H₀ (src z)).val.val = π (H₀ (src z')).val.val :=
          congrArg Subtype.val (hz.2.trans hz'.2.symm)
        have he := hinj j _ hz.1.2 _ hz'.1.2 hπx (congrArg Subtype.val h)
        have hsx := congrArg Subtype.val
          (H₀.injective (Subtype.ext (Subtype.ext he)))
        have hcoord : (SChart i).symm (I z) = (SChart i).symm (I z') := Subtype.ext hsx
        exact Subtype.ext (congrArg (fun x : sourceModel i ↦ x.val.2)
          ((SChart i).symm.injective hcoord))
      · intro z
        let u := H₀.symm (tgt z)
        have hu := hpairBack i j t ht _ (hx z)
        have hp : w i (ref u.val).val ^ n i = a := by
          have h := heq u hu (tgt z) (hx z) (H₀.apply_symm_apply _)
          have hz := congrArg Prod.snd (hTChart j ((TChart j).symm (J z)))
          rw [(TChart j).apply_symm_apply] at hz
          change z.val = w j (tgt z).val.val at hz
          rw [← hz, z.property] at h
          dsimp [b] at h
          linear_combination -h
        let z' : U := ⟨w i (ref u.val).val, hp⟩
        have hcoord : I z' = SChart i ⟨u.val, hu.1⟩ := by
          apply Subtype.ext
          rw [hSChart]
          exact Prod.ext hu.2.symm rfl
        have hu' : src z' = u := by
          apply Subtype.ext
          change ((SChart i).symm (I z')).val = u.val
          rw [hcoord, (SChart i).symm_apply_apply]
        refine ⟨z', Subtype.ext ?_⟩
        change w j (H₀ (src z')).val.val = z.val
        rw [hu', H₀.apply_symm_apply]
        have hz := congrArg Prod.snd (hTChart j ((TChart j).symm (J z)))
        rw [(TChart j).apply_symm_apply] at hz
        exact hz.symm
    exact (card_power_fibre (hW i).1 han).symm.trans
      ((Nat.card_congr (Equiv.ofBijective F hF)).trans (card_power_fibre (hW j).1 hbn))
  have hfindTarget (i : Fin m) (t : P) : ∃ j, t ∈ locus i j := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
      (hforwardCover i t ⟨sectionPoint i t, hsectionMem i t, rfl⟩)
    exact ⟨j, hj⟩
  have hsourceUnique (i j j' : Fin m) (t : P) (h : t ∈ locus i j) (h' : t ∈ locus i j') :
      j = j' := by
    by_contra hne
    exact Set.disjoint_left.mp (htDisj hne) h h'
  have htargetNonempty (j : Fin m) (t : P) : (tFibre j t).Nonempty := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((ρ / 2 : ℝ) : ℂ) - shift j t) (hW j).1
    have hnorm : ‖shift j t + z ^ n j‖ = ρ / 2 := by
      rw [hz, show shift j t + (((ρ / 2 : ℝ) : ℂ) - shift j t) =
        ((ρ / 2 : ℝ) : ℂ) by abel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
    let v : targetModel j := ⟨(t, z), hnorm.le⟩
    let x := (TChart j).symm v
    have hx : x.val ∈ T₀ := by
      apply (htargetSeam j x).2
      rw [(TChart j).apply_symm_apply]
      exact hnorm
    refine ⟨⟨x.val, hx⟩, x.property, ?_⟩
    have h := congrArg Prod.fst (hTChart j x)
    change (TChart j ((TChart j).symm v)).val.1 = q x.val at h
    rw [(TChart j).apply_symm_apply] at h
    exact h.symm
  have hfindSource (j : Fin m) (t : P) : ∃ i, t ∈ locus i j := by
    obtain ⟨x, hx⟩ := htargetNonempty j t
    let u := H₀.symm x
    have hd := hbackDisc j t x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (htargetDiscCover _ hd)
    have hidx := htargetIndex _ i _ hd hi
    have hb := hbase u
    change q (H₀ (H₀.symm x)).val = u.val.1 at hb
    rw [H₀.apply_symm_apply] at hb
    have hu : u ∈ sFibre i t := ⟨⟨hidx.symm ▸ hd, hi⟩, hb.symm.trans hx.2⟩
    obtain ⟨j', hj'⟩ := hfindTarget i t
    have h := hpairForward i j' t hj' u hu
    change H₀ (H₀.symm x) ∈ tFibre j' t at h
    rw [H₀.apply_symm_apply] at h
    by_cases he : j' = j
    · exact ⟨i, he ▸ hj'⟩
    · exact False.elim (Set.disjoint_left.mp (htDisj he)
        (show x ∈ tOpen j' from h.1.2) (show x ∈ tOpen j from hx.1.2))
  have htargetUnique (i i' j : Fin m) (t : P) (h : t ∈ locus i j) (h' : t ∈ locus i' j) :
      i = i' := by
    by_contra hne
    obtain ⟨x, hx⟩ := htargetNonempty j t
    exact Set.disjoint_left.mp (hsDisj hne)
      (show H₀.symm x ∈ sOpen i from (hpairBack i j t h x hx).1.2)
      (show H₀.symm x ∈ sOpen i' from (hpairBack i' j t h' x hx).1.2)
  let Pair := {ij : Fin m × Fin m // n ij.1 = n ij.2}
  let L (ij : Pair) : Set P := locus ij.val.1 ij.val.2
  let S (ij : Pair) : Set (P × C c) := sourcePatch ij.val.1 ∩ Prod.fst ⁻¹' L ij
  let T (ij : Pair) : Set Y := targetPatch ij.val.2 ∩ q ⁻¹' L ij
  let δ (ij : Pair) : C(↥(L ij), ℂ) :=
    ⟨fun t ↦ shift ij.val.2 t.val, (hshift _).comp continuous_subtype_val⟩
  let SC (ij : Pair) : S ij ≃ₜ {z : ↥(L ij) × ℂ // ‖z.2 ^ n ij.val.1‖ ≤ ρ / 2} :=
    restrict_root_chart (SChart ij.val.1) Prod.fst
      (fun u ↦ congrArg Prod.fst (hSChart ij.val.1 u)) (L ij)
  have hmodel (ij : Pair) :
      {z : ↥(L ij) × ℂ | (z.1.val, z.2) ∈ targetModel ij.val.2} =
        {z : ↥(L ij) × ℂ | ‖δ ij z.1 + z.2 ^ n ij.val.1‖ ≤ ρ / 2} := by
    apply Set.ext
    intro z
    change ‖shift ij.val.2 z.1.val + z.2 ^ n ij.val.2‖ ≤ ρ / 2 ↔
      ‖shift ij.val.2 z.1.val + z.2 ^ n ij.val.1‖ ≤ ρ / 2
    rw [ij.property]
  let TC (ij : Pair) : T ij ≃ₜ {z : ↥(L ij) × ℂ // ‖δ ij z.1 + z.2 ^ n ij.val.1‖ ≤ ρ / 2} :=
    (restrict_root_chart (TChart ij.val.2) q
      (fun x ↦ congrArg Prod.fst (hTChart ij.val.2 x)) (L ij)).trans
      (Homeomorph.setCongr (hmodel ij))
  have hSC (ij : Pair) (u : S ij) : (SC ij u).val.1.val = u.val.1 :=
    congrArg Prod.fst (hSChart ij.val.1 ⟨u.val, u.property.1⟩)
  have hTC (ij : Pair) (x : T ij) : (TC ij x).val.1.val = q x.val :=
    congrArg Prod.fst (hTChart ij.val.2 ⟨x.val, x.property.1⟩)
  have hsSeam (ij : Pair) (u : S ij) :
      u.val ∈ S₀ ↔ ‖(SC ij u).val.2 ^ n ij.val.1‖ = ρ / 2 :=
    hsourceSeam ij.val.1 ⟨u.val, u.property.1⟩
  have htSeam (ij : Pair) (x : T ij) :
      x.val ∈ T₀ ↔ ‖δ ij (TC ij x).val.1 + (TC ij x).val.2 ^ n ij.val.1‖ = ρ / 2 := by
    change x.val ∈ T₀ ↔ ‖shift ij.val.2 (TChart ij.val.2 ⟨x.val, x.property.1⟩).val.1 +
      (TChart ij.val.2 ⟨x.val, x.property.1⟩).val.2 ^ n ij.val.1‖ = ρ / 2
    rw [ij.property]
    exact htargetSeam ij.val.2 ⟨x.val, x.property.1⟩
  have hrestrict (ij : Pair) (u : S₀) : u.val ∈ S ij ↔ (H₀ u).val ∈ T ij := by
    constructor
    · rintro ⟨hu, ht⟩
      have hx := hpairForward ij.val.1 ij.val.2 u.val.1 ht u ⟨hu, rfl⟩
      refine ⟨hx.1, ?_⟩
      change q (H₀ u).val ∈ L ij
      rw [hbase]
      exact ht
    · rintro ⟨hx, ht⟩
      have hu := hpairBack ij.val.1 ij.val.2 (q (H₀ u).val) ht (H₀ u) ⟨hx, rfl⟩
      rw [H₀.symm_apply_apply] at hu
      refine ⟨hu.1, ?_⟩
      change u.val.1 ∈ L ij
      rw [← hbase u]
      exact ht
  let seam (ij : Pair) :=
    (root_boundary_chart (SC ij) (hsSeam ij)).symm.trans
      ((H₀.subtype (hrestrict ij)).trans (root_boundary_chart (TC ij) (htSeam ij)))
  have hseam (ij : Pair) (u : S ij) (hu : u.val ∈ S₀)
      (hb : ‖(SC ij u).val.2 ^ n ij.val.1‖ = ρ / 2) :
      ∃ hx : (H₀ ⟨u.val, hu⟩).val ∈ T ij,
        (TC ij ⟨(H₀ ⟨u.val, hu⟩).val, hx⟩).val =
          (seam ij ⟨(SC ij u).val, hb⟩).val := by
    let u' : {u : S₀ // u.val ∈ S ij} := ⟨⟨u.val, hu⟩, u.property⟩
    have he : root_boundary_chart (SC ij) (hsSeam ij) u' = ⟨(SC ij u).val, hb⟩ := rfl
    refine ⟨(hrestrict ij _).1 u.property, ?_⟩
    change _ = (root_boundary_chart (TC ij) (htSeam ij)
      (H₀.subtype (hrestrict ij) ((root_boundary_chart (SC ij) (hsSeam ij)).symm
        ⟨(SC ij u).val, hb⟩))).val
    rw [← he, (root_boundary_chart (SC ij) (hsSeam ij)).symm_apply_apply] <;> rfl
  let D (ij : Pair) : RadialSeamPatch (P := P) (ρ / 2) (S ij) (T ij) := {
    parameters := L ij
    clopen := hclopen _ _
    degree := n ij.val.1
    positive := (hW _).1
    shift := δ ij
    small := fun t ↦ hshiftSmall _ t.val
    source := SC ij
    target := TC ij
    seam := seam ij
    seam_parameter := by
      intro z
      let u' := (root_boundary_chart (SC ij) (hsSeam ij)).symm z
      let u : S ij := ⟨u'.val.val, u'.property⟩
      have hcoord : (SC ij u).val = z.val := congrArg Subtype.val
        ((root_boundary_chart (SC ij) (hsSeam ij)).apply_symm_apply z)
      apply Subtype.ext
      change (TC ij ⟨(H₀ u'.val).val, (hrestrict ij _).1 u'.property⟩).val.1.val = z.val.1.val
      rw [hTC, hbase]
      exact (hSC ij u).symm.trans (congrArg (fun z : ↥(L ij) × ℂ ↦ z.1.val) hcoord) }
  let a := Nat.card Pair
  let en : Fin a ≃ Pair := (Finite.equivFin Pair).symm
  refine ⟨a, S ∘ en, T ∘ en, fun i ↦ D (en i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨((htargetPatchClosed _ _).preimage href).inter ((D (en i)).clopen.isClosed.preimage continuous_fst),
      (htargetPatchClosed _ _).inter ((D (en i)).clopen.isClosed.preimage hq.continuous)⟩
  · intro u
    by_cases hu : u ∈ S₀
    · exact Or.inl hu
    · change ¬ (∀ (j : Fin r) (z : ℂ), f c u.2 = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)) at hu
      push_neg at hu
      obtain ⟨j, z, hz, hd⟩ := hu
      have hr : ref u ∈ targetDisc j := ⟨z, Metric.mem_closedBall.mpr hd.le,
        hz.symm.trans (A.sphere_fibre c u.2).symm⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (htargetDiscCover j hr)
      have hidx := htargetIndex j i _ hr hi
      obtain ⟨k, hk⟩ := hfindTarget i u.1
      let ij : Pair := ⟨(i, k), hdegree i k u.1 hk⟩
      refine Or.inr ⟨en.symm ij, ?_⟩
      change u ∈ S (en (en.symm ij))
      rw [en.apply_symm_apply]
      exact ⟨⟨hidx.symm ▸ hr, hi⟩, hk⟩
  · intro x
    by_cases hx : x ∈ T₀
    · exact Or.inl hx
    · change ¬ (∀ (j : Fin r) (z : ℂ), σ x.val = (z : OnePoint ℂ) → ρ / 2 ≤ dist z (p (β c) j)) at hx
      push_neg at hx
      obtain ⟨j, z, hz, hd⟩ := hx
      have hr : x ∈ targetDisc j := ⟨z, Metric.mem_closedBall.mpr hd.le, hz.symm⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (htargetDiscCover j hr)
      have hidx := htargetIndex j k _ hr hk
      obtain ⟨i, hi⟩ := hfindSource k (q x)
      let ij : Pair := ⟨(i, k), hdegree i k (q x) hi⟩
      refine Or.inr ⟨en.symm ij, ?_⟩
      change x ∈ T (en (en.symm ij))
      rw [en.apply_symm_apply]
      exact ⟨⟨hidx.symm ▸ hr, hk⟩, hi⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro u hu hv
    change u ∈ S (en i) at hu
    change u ∈ S (en j) at hv
    have he : (en i).val.1 = (en j).val.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hu.1.2 hv.1.2
    have he' := hsourceUnique (en i).val.1 _ _ u.1 hu.2
      (show u.1 ∈ locus (en i).val.1 (en j).val.2 from he.symm ▸ hv.2)
    exact hij (en.injective (Subtype.ext (Prod.ext he he')))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x ∈ T (en i) at hx
    change x ∈ T (en j) at hy
    have he : (en i).val.2 = (en j).val.2 := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hx.1.2 hy.1.2
    have he' := htargetUnique _ _ (en i).val.2 (q x) hx.2
      (show q x ∈ locus (en j).val.1 (en i).val.2 from he.symm ▸ hy.2)
    exact hij (en.injective (Subtype.ext (Prod.ext he' he)))
  · exact fun i ↦ hSC (en i)
  · exact fun i x ↦ congrArg Subtype.val (hTC (en i) x)
  · exact fun i ↦ hsSeam (en i)
  · exact fun i ↦ htSeam (en i)
  · exact fun i ↦ hseam (en i)

private theorem radial_seam_patches_step [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val)
    {V₁ : Set B} (hV₁ : IsOpen V₁) (hcV₁ : c ∈ V₁) (hV₁V : V₁ ⊆ V)
    {m : ℕ} {idx : Fin m → Fin r} {n : Fin m → ℕ} {W : Fin m → Set X} {w : Fin m → X → ℂ}
    (hW : ∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k))
    (hdisj : Pairwise (fun k k' ↦ Disjoint (W k) (W k')))
    (hσW : ∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
      σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ))
    (hinj : ∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x')
    (hsurj : ∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
      ∃ x ∈ W k, π x = t ∧ w k x = z)
    (hcov : ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
      dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k) :
    ∃ (S₀ : Set (↥V₁ × C c))
      (T₀ : Set {x : X // π x ∈ V₁}) (H₀ : S₀ ≃ₜ T₀)
      (a : ℕ) (S : Fin a → Set (↥V₁ × C c)) (T : Fin a → Set {x : X // π x ∈ V₁})
      (D : ∀ i, RadialSeamPatch (P := ↥V₁) (ρ / 2) (S i) (T i)),
      IsClosed S₀ ∧ IsClosed T₀ ∧
      S₀ = Prod.snd ⁻¹' closedOuterRegion (f c) (p (β c)) (ρ / 2) ∧
      (∀ q : S₀, π (H₀ q).val.val = q.val.1.val) ∧
      (∀ (q : S₀) (hq : q.val.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2)),
        (H₀ q).val.val = (Ψ (⟨q.val.1.val, hV₁V q.val.1.property⟩, ⟨q.val.2, hq⟩)).val) ∧
      (∀ i, IsClosed (S i) ∧ IsClosed (T i)) ∧
      (∀ q, q ∈ S₀ ∨ ∃ i, q ∈ S i) ∧ (∀ x, x ∈ T₀ ∨ ∃ i, x ∈ T i) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
      (∀ i (q : S i), ((D i).source q).val.1.val = q.val.1) ∧
      (∀ i (x : T i), ((D i).target x).val.1.val.val = π x.val.val) ∧
      (∀ i (q : S i), q.val ∈ S₀ ↔ ‖((D i).source q).val.2 ^ (D i).degree‖ = ρ / 2) ∧
      (∀ i (x : T i), x.val ∈ T₀ ↔
        ‖(D i).shift ((D i).target x).val.1 + ((D i).target x).val.2 ^ (D i).degree‖ =
          ρ / 2) ∧
      ∀ i (q : S i) (hq : q.val ∈ S₀)
        (hb : ‖((D i).source q).val.2 ^ (D i).degree‖ = ρ / 2),
        ∃ hx : (H₀ ⟨q.val, hq⟩).val ∈ T i,
          ((D i).target ⟨(H₀ ⟨q.val, hq⟩).val, hx⟩).val =
            ((D i).seam ⟨((D i).source q).val, hb⟩).val := by
  obtain ⟨H₀, hH₀π, hH₀σ, hH₀Ψ⟩ :=
    closed_outer_transport_step A hβ hπ c hρ hsep hV hcV hsmall Ψ hΨπ hΨσ hV₁ hcV₁ hV₁V
  obtain ⟨a, S, T, D, hclosed, hcover, hcover', hpair, hpair', hsource, htarget, hseam,
      hseam', hmatch⟩ :=
    matched_radial_patches_step A hβ hπ c hρ hsep hV hcV hsmall hV₁ hcV₁ hV₁V
      hW hdisj hσW hinj hsurj hcov H₀ hH₀π hH₀σ
  letI := A.chart
  have hσ : Continuous σ := A.sphere_holomorphic.continuous
  have hf : Continuous (f c) :=
    (hσ.comp (continuous_subtype_val.comp (e c).continuous)).congr (A.sphere_fibre c)
  exact ⟨_, _, H₀, a, S, T, D,
    (isClosed_outerRegion hf (p (β c)) _).preimage continuous_snd,
    isClosed_outerRegion (hσ.comp continuous_subtype_val) (p (β c)) _,
    rfl, hH₀π, hH₀Ψ, hclosed, hcover, hcover', hpair, hpair', hsource, htarget, hseam, hseam',
    hmatch⟩

theorem radial_extension_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val)
    {V₁ : Set B} (hV₁ : IsOpen V₁) (hcV₁ : c ∈ V₁) (hV₁V : V₁ ⊆ V)
    {m : ℕ} {idx : Fin m → Fin r} {n : Fin m → ℕ} {W : Fin m → Set X} {w : Fin m → X → ℂ}
    (hW : ∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k))
    (hdisj : Pairwise (fun k k' ↦ Disjoint (W k) (W k')))
    (hσW : ∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
      σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ))
    (hinj : ∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x')
    (hsurj : ∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
      ∃ x ∈ W k, π x = t ∧ w k x = z)
    (hcov : ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
      dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k) :
    ∃ h : ↥V₁ × C c → X, Continuous h ∧ (∀ q, π (h q) = q.1.val) ∧ Function.Injective h ∧
      (∀ x, π x ∈ V₁ → ∃ q, h q = x) ∧
      ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (h q) = f c q.2 := by
  classical
  obtain ⟨S₀, T₀, H₀, a, S, T, D, hS₀, _, houter, hH₀π, hH₀Ψ, hclosed,
    hcovS, hcovT, hdisjS, hdisjT, hsource, htarget, hseamS, hseamT, hseam⟩ :=
    radial_seam_patches_step A hβ hπ c hρ hsep hV hcV hsmall Ψ hΨπ hΨσ
      hV₁ hcV₁ hV₁V hW hdisj hσW hinj hsurj hcov
  have hradial (i : Fin a) :=
    HodgeLean.Foundations.Library.Topology.DiscCoverExtension.parametrized_radial_disc_extension
      (D i).positive (half_pos hρ) (D i).shift (D i).small (D i).seam (D i).seam_parameter
  choose R hRπ hRseam using hradial
  have hRboundary (i : Fin a) (q : {q : ↥((D i).parameters) × ℂ // ‖q.2 ^ (D i).degree‖ = ρ / 2}) :
      (R i ⟨q.val, q.property.le⟩).val = ((D i).seam q).val := by
    have hs : ‖((1 : ℝ) • q.val.2) ^ (D i).degree‖ ≤ ρ / 2 := by
      rw [one_smul]
      exact q.property.le
    have h := hRseam i q 1 hs
    change (R i ⟨(q.val.1, (1 : ℝ) • q.val.2), hs⟩).val.2 =
      (1 : ℝ) • ((D i).seam q).val.2 at h
    apply Prod.ext
    · exact (hRπ i ⟨q.val, q.property.le⟩).trans ((D i).seam_parameter q).symm
    · simpa only [one_smul, Prod.eta] using h
  let L (i : Fin a) := (D i).source.trans ((R i).trans (D i).target.symm)
  have hLπ (i : Fin a) (q : S i) : π (L i q).val.val = q.val.1.val := by
    have ht := htarget i (L i q)
    change ((D i).target ((D i).target.symm (R i ((D i).source q)))).val.1.val.val =
      π (L i q).val.val at ht
    rw [Homeomorph.apply_symm_apply] at ht
    exact ht.symm.trans (congrArg Subtype.val
      ((congrArg Subtype.val (hRπ i ((D i).source q))).trans (hsource i q)))
  have hagree (i : Fin a) (q : S i) (hq : q.val ∈ S₀) :
      (L i q).val = (H₀ ⟨q.val, hq⟩).val := by
    have hb := (hseamS i q).mp hq
    obtain ⟨hx, heq⟩ := hseam i q hq hb
    have hr : R i ((D i).source q) = (D i).target ⟨(H₀ ⟨q.val, hq⟩).val, hx⟩ :=
      Subtype.ext ((hRboundary i ⟨((D i).source q).val, hb⟩).trans heq.symm)
    change ((D i).target.symm (R i ((D i).source q))).val = _
    rw [hr, Homeomorph.symm_apply_apply]
  have hboundary (i : Fin a) (q : S i) : (L i q).val ∈ T₀ → q.val ∈ S₀ := by
    intro hx
    let y := (D i).target (L i q)
    have hy := (hseamT i (L i q)).mp hx
    let b := (D i).seam.symm ⟨y.val, hy⟩
    have heq : R i ⟨b.val, b.property.le⟩ = y := by
      apply Subtype.ext
      exact (hRboundary i b).trans (congrArg Subtype.val ((D i).seam.apply_symm_apply ⟨y.val, hy⟩))
    have hy' : y = R i ((D i).source q) :=
      (D i).target.apply_symm_apply _
    have hq := (R i).injective (heq.trans hy')
    apply (hseamS i q).mpr
    exact (congrArg (fun z : {z : ↥((D i).parameters) × ℂ // ‖z.2 ^ (D i).degree‖ ≤ ρ / 2} ↦
      ‖z.val.2 ^ (D i).degree‖) hq).symm.trans b.property
  let S' : Option (Fin a) → Set (↥V₁ × C c) := fun i ↦ i.elim S₀ S
  let T' : Option (Fin a) → Set {x : X // π x ∈ V₁} := fun i ↦ i.elim T₀ T
  let H' : ∀ i, S' i ≃ₜ T' i := fun i ↦ Option.rec H₀ L i
  have hcross (i : Fin a) (q : S₀) (hq : (H₀ q).val ∈ T i) : q.val ∈ S i := by
    let z := (L i).symm ⟨(H₀ q).val, hq⟩
    have hz : (L i z).val = (H₀ q).val := congrArg Subtype.val ((L i).apply_symm_apply _)
    have hz₀ : z.val ∈ S₀ := hboundary i z (hz.symm ▸ (H₀ q).property)
    have heq : (⟨z.val, hz₀⟩ : S₀) = q :=
      H₀.injective (Subtype.ext ((hagree i z hz₀).symm.trans hz))
    exact congrArg Subtype.val heq ▸ z.property
  obtain ⟨g, hg, hbij, hgpatch⟩ := paste_closed_patches S' T' H'
    (fun i ↦ Option.rec hS₀ (fun j ↦ (hclosed j).1) i)
    (fun q ↦ (hcovS q).elim (fun h ↦ ⟨none, h⟩) (fun ⟨i, h⟩ ↦ ⟨some i, h⟩))
    (fun x ↦ (hcovT x).elim (fun h ↦ ⟨none, h⟩) (fun ⟨i, h⟩ ↦ ⟨some i, h⟩))
    (by
      intro i j q hi hj
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some j => exact (hagree j ⟨q, hj⟩ hi).symm
      | some i =>
        cases j with
        | none => exact hagree i ⟨q, hi⟩ hj
        | some j =>
          by_cases hij : i = j
          · subst j
            rfl
          · exact False.elim (Set.disjoint_left.mp (hdisjS hij) hi hj))
    (by
      intro i j q hq
      cases i with
      | none =>
        cases j with
        | none => exact q.property
        | some j => exact hcross j q hq
      | some i =>
        cases j with
        | none => exact hboundary i q hq
        | some j =>
          by_cases hij : i = j
          · subst j
            exact q.property
          · exact False.elim (Set.disjoint_left.mp (hdisjT hij) (L i q).property hq))
  refine ⟨fun q ↦ (g q).val, hg.subtype_val, ?_, ?_, ?_, ?_⟩
  · intro q
    rcases hcovS q with h | ⟨i, h⟩
    · exact (congrArg (fun x : {x : X // π x ∈ V₁} ↦ π x.val) (hgpatch none ⟨q, h⟩)).trans
        (hH₀π ⟨q, h⟩)
    · exact (congrArg (fun x : {x : X // π x ∈ V₁} ↦ π x.val) (hgpatch (some i) ⟨q, h⟩)).trans
        (hLπ i ⟨q, h⟩)
  · exact Subtype.val_injective.comp hbij.injective
  · intro x hx
    obtain ⟨q, hq⟩ := hbij.surjective ⟨x, hx⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  · intro q hq
    have hq₀ : q ∈ S₀ := by
      rw [houter]
      exact fun j z hz ↦ (hq j z hz).le
    exact (congrArg σ ((congrArg Subtype.val (hgpatch none ⟨q, hq₀⟩)).trans
      (hH₀Ψ ⟨q, hq₀⟩ hq))).trans (hΨσ _)

theorem homeomorph_of_continuous_bijective_over_aux {P K Y : Type} [TopologicalSpace P]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [T2Space Y]
    {h : P × K → Y} (hc : Continuous h) (hb : Function.Bijective h) {g : Y → P}
    (hg : Continuous g) (hgh : ∀ q, g (h q) = q.1) :
    ∃ Φ : P × K ≃ₜ Y, ⇑Φ = h := by
  have hp : IsProperMap (g ∘ h) := by
    have hfst : g ∘ h = Prod.fst := funext hgh
    rw [hfst]
    exact isProperMap_fst_of_compactSpace
  have hcl : IsClosedMap h := (isProperMap_of_comp_of_t2 hc hg hp).isClosedMap
  exact ⟨(Equiv.ofBijective h hb).toHomeomorphOfContinuousClosed hc hcl, rfl⟩

#print axioms outer_isLocalHomeomorph_aux
#print axioms covering_trivial_of_contraction_aux
#print axioms exists_moving_discs_aux
#print axioms disc_root_unnormalization_step
#print axioms fixed_disc_target_normalization
#print axioms fixed_disc_inner_clopen_partition
#print axioms fixed_disc_inner_power_pathConnected
#print axioms fixed_disc_match_inner_components
#print axioms fixed_disc_covering_components_step
#print axioms normalized_disc_components_step
#print axioms radial_seam_patches_step
#print axioms radial_extension_aux

end HodgeLean.Foundations.Program.HurwitzFamilyTrivialisationProofs
