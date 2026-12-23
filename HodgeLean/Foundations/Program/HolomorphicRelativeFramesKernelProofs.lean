module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesKernelDefs
public import HodgeLean.Foundations.Program.RelativeFrameChartsLocal
public import HodgeLean.Foundations.Program.RelativeFrameOperator
public import HodgeLean.Foundations.Library.Mathlib.FredholmAnalytic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Relative forms from the kernel of a family plumbing datum: proofs
The `HolomorphicFamilyAtlas` forms of the bodies of `rf5_relForm_of_kernel_aux` and
`rf5_relForm_extend_aux` (`RelativeFrameChartsProofs.lean`), with the helpers of
`RelativeFrameChartsLemmas` that concern the product total restated for the total space of an
atlas.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HolomorphicRelativeFramesKernelProofs

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

/-! ## Charts of the total space of an atlas -/

/-- A point of a fibre in a chart of the atlas has first chart coordinate its base coordinate
(`rf5_fibre_fst` for an atlas). -/
theorem fibre_fst (A : HolomorphicFamilyAtlas E β π C e)
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ A.chart.atlas) {b : B} {y : C b}
    (hy : (e b y).val ∈ φ.source) : (φ (e b y).val).1 = β b := by
  rw [A.fibred φ hφ _ hy, (e b y).property]

/-- A chart point over the base coordinate of `b` is the image of a point of `C b`. -/
theorem exists_fibre_point (A : HolomorphicFamilyAtlas E β π C e) (hβ : Function.Injective β)
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ A.chart.atlas) {p : E × ℂ}
    (hp : p ∈ φ.target) {b : B} (hb : β b = p.1) : ∃ y : C b, (e b y).val = φ.symm p := by
  have hπ : π (φ.symm p) = b := by
    apply hβ
    rw [← A.fibred φ hφ _ (φ.map_target hp), φ.right_inv hp, hb]
  exact ⟨(e b).symm ⟨φ.symm p, hπ⟩, by rw [Homeomorph.apply_symm_apply]⟩

/-- Vertical chain rule on a fibre of an atlas (`rf5_fibre_mfderiv` for an atlas): the
differential along `C b` of a function `G` of the total space is its vertical derivative in the
chart `φ` times the differential of the vertical coordinate of `φ`. -/
theorem fibre_mfderiv (A : HolomorphicFamilyAtlas E β π C e)
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ A.chart.atlas) (b : B)
    {G : X → ℂ} {y : C b} (hy : (e b y).val ∈ φ.source)
    (hG : AnalyticAt ℂ (G ∘ φ.symm) (φ (e b y).val))
    {g : C b → ℂ} (hg : g =ᶠ[𝓝 y] fun z ↦ G (e b z).val) (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g y v) =
      fderiv ℂ (G ∘ φ.symm) (φ (e b y).val) ((0 : E), (1 : ℂ)) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y v) := by
  letI := A.chart
  haveI := A.manifold
  have hfib : ∀ z : C b, (e b z).val ∈ φ.source →
      ((β b, (φ (e b z).val).2) : E × ℂ) = φ (e b z).val := by
    intro z hz
    refine Prod.ext ?_ rfl
    exact (fibre_fst A hφ hz).symm
  have hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : C b ↦ (φ (e b z).val).2) y :=
      (contDiff_snd.contMDiff.contMDiffAt).comp y
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ) hy).comp y
          (A.holomorphic_fibre b).contMDiffAt)
    exact h1.mdifferentiableAt (by simp)
  have hpr : HasDerivAt (fun s : ℂ ↦ ((β b, s) : E × ℂ)) ((0 : E), (1 : ℂ)) (φ (e b y).val).2 :=
    (hasDerivAt_const _ (β b)).prodMk (hasDerivAt_id _)
  have hd : HasDerivAt (fun s : ℂ ↦ (G ∘ φ.symm) (β b, s))
      (fderiv ℂ (G ∘ φ.symm) (φ (e b y).val) ((0 : E), (1 : ℂ))) (φ (e b y).val).2 := by
    have h2 := hG.differentiableAt.hasFDerivAt
    rw [← hfib y hy] at h2
    have h3 := h2.comp_hasDerivAt (φ (e b y).val).2 hpr
    rw [hfib y hy] at h3
    exact h3
  have hcont : Continuous fun z : C b ↦ (e b z).val := continuous_subtype_val.comp (e b).continuous
  have hev : g =ᶠ[𝓝 y] (fun s : ℂ ↦ (G ∘ φ.symm) (β b, s)) ∘
      (fun z : C b ↦ (φ (e b z).val).2) := by
    filter_upwards [hg, hcont.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hy)]
      with z hz hzs
    rw [hz]
    simp only [Function.comp, hfib z hzs, φ.left_inv hzs]
  rw [rf5_mfderiv_comp_apply hψ hd.differentiableAt hev v, hd.deriv]

/-- The vertical derivative `∂_z` of a function analytic near a point of `E × ℂ` is analytic
there (`rf5_vertical_analyticAt` for `E`). -/
theorem vertical_analyticAt {f : E × ℂ → ℂ} {p : E × ℂ} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun q ↦ fderiv ℂ f q ((0 : E), (1 : ℂ))) p :=
  (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _ |>.comp hf.fderiv

/-- Joint analyticity of the evaluation of an analytic family of bounded holomorphic functions,
indexed by a finite-dimensional space (`rf5_extendBdd_analyticAt` for `E`, through a linear
equivalence `E ≃ ℂ^k` and `b63r_eval_analytic`). -/
theorem extendBdd_analyticAt [FiniteDimensional ℂ E] {V : Set ℂ} (hV : IsOpen V) {W : Set E}
    (hW : IsOpen W) {k : E → b63r_bddHol V} (hk : AnalyticOnNhd ℂ k W) {s : E} {z : ℂ}
    (hs : s ∈ W) (hz : z ∈ V) :
    AnalyticAt ℂ (fun q : E × ℂ ↦ rf4_extendBdd (k q.1) q.2) (s, z) := by
  classical
  let L : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hW' : IsOpen (L.symm ⁻¹' W) := hW.preimage L.symm.continuous
  have hk' : AnalyticOnNhd ℂ (k ∘ L.symm) (L.symm ⁻¹' W) := fun t ht ↦
    (hk (L.symm t) ht).comp ((L.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E).analyticAt t)
  have hLs : L s ∈ L.symm ⁻¹' W := by
    show L.symm (L s) ∈ W
    rw [L.symm_apply_apply]
    exact hs
  have h := b63r_eval_analytic hV _ hW' (k ∘ L.symm) hk' (L s, z) ⟨hLs, hz⟩
  have hM : AnalyticAt ℂ (fun q : E × ℂ ↦ ((L : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)) q.1, q.2))
      (s, z) :=
    (((L : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).analyticAt _).comp analyticAt_fst).prod
      analyticAt_snd
  refine (h.comp_of_eq hM rfl).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, rf4_extendBdd]

/-! ## The glued form in a chart of the atlas -/

/-- The outer coefficient in a chart of the atlas: on the outer piece `i` of a fibre over `U`,
the glued form of any source data is `α_i(U_i) ∂_z U_i` times the differential of the vertical
coordinate, with `U_i` the outer coordinate `outerTot i` read in the chart. -/
theorem outer_glue_eq (A : HolomorphicFamilyAtlas E β π C e) {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D)
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ A.chart.atlas) (b : U) (κ : rf4_Src D)
    (y : C b) (hy : (e b y).val ∈ φ.source) (i : Fin D.P.n) (hi : (e b y).val ∈ F.outerSrc i)
    (hi' : F.outerTot i (e b y).val ∈ D.P.piece i) (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    rf4_glue (F.S b) κ ⟨y, v⟩ = rf4_extendBdd (κ.1.val i) (F.outerTot i (e b y).val) *
      fderiv ℂ (F.outerTot i ∘ φ.symm) (φ (e b y).val) ((0 : E), (1 : ℂ)) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y v) := by
  classical
  have hsrc : (F.S b).h.symm y ∈ (D.P.chart i).source := (F.outer_source b i y).mpr hi
  have heq : D.P.chart i ((F.S b).h.symm y) = F.outerTot i (e b y).val := F.outer_eq b i y hsrc
  have hpc : D.P.chart i ((F.S b).h.symm y) ∈ D.P.piece i := heq ▸ hi'
  have hO : ∃ j, (F.S b).h.symm y ∈ (D.P.chart j).source ∧
      D.P.chart j ((F.S b).h.symm y) ∈ D.P.piece j := ⟨i, hsrc, hpc⟩
  have hc := Classical.choose_spec hO
  have hp : φ (e b y).val ∈ φ.target ∩ φ.symm ⁻¹' F.outerSrc i :=
    ⟨φ.map_source hy, by rw [Set.mem_preimage, φ.left_inv hy]; exact hi⟩
  have hOT : AnalyticAt ℂ (F.outerTot i ∘ φ.symm) (φ (e b y).val) :=
    (F.outer_analytic i φ hφ).analyticAt
      ((φ.isOpen_inter_preimage_symm (F.outerSrc_open i)).mem_nhds hp)
  have hev : (fun z ↦ D.P.chart i ((F.S b).h.symm z)) =ᶠ[𝓝 y]
      fun z ↦ F.outerTot i (e b z).val := by
    filter_upwards [(F.S b).h.symm.continuous.continuousAt.preimage_mem_nhds
      ((D.P.chart i).open_source.mem_nhds hsrc)] with z hz
    exact F.outer_eq b i z hz
  have hd := fibre_mfderiv A hφ b hy hOT hev v
  simp only [rf4_glue, hO, ↓reduceDIte]
  rw [rf5_outer_compat (F.S b) κ.1 y _ i hc.1 hc.2 hsrc hpc v, hd, heq]
  exact (mul_assoc _ _ _).symm

/-- The sector coefficient in a chart of the atlas: on the inner piece of disc `x` of a fibre over
`U`, the glued form of a kernel element of `δ_{ε(β b)}` is the sector coefficient in the disc
coordinate `wTot x` read in the chart, times `∂_z` of that coordinate and the differential of the
vertical coordinate (`rf5_glue_eq_sector` and the vertical chain rule). -/
theorem inner_glue_eq (A : HolomorphicFamilyAtlas E β π C e) {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D)
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ A.chart.atlas) (b : U) (κ : rf4_Src D)
    (hκ : κ ∈ (rf4_delta D (F.ε (β b))).ker)
    (y : C b) (hy : (e b y).val ∈ φ.source) (x : Fin D.m) (hx : (e b y).val ∈ F.wSrc x)
    (hx' : F.wTot x (e b y).val ∈ rf4_innerDisc (D.deg x) D.r (F.ε (β b) x))
    (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    rf4_glue (F.S b) κ ⟨y, v⟩ = rf4_sectorCoeff (D.deg x) (fun j ↦ rf4_extendBdd (κ.2 x j))
        (D.c x + F.ε (β b) x) (F.wTot x (e b y).val) *
      fderiv ℂ (F.wTot x ∘ φ.symm) (φ (e b y).val) ((0 : E), (1 : ℂ)) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y v) := by
  have hyw : y ∈ ((F.S b).w x).source := (F.w_source b x y).mpr hx
  have hweq : (F.S b).w x y = F.wTot x (e b y).val := F.w_eq b x y hyw
  have hyD : (F.S b).w x y ∈ rf4_innerDisc (D.deg x) D.r (F.ε (β b) x) := hweq ▸ hx'
  have hp : φ (e b y).val ∈ φ.target ∩ φ.symm ⁻¹' F.wSrc x :=
    ⟨φ.map_source hy, by rw [Set.mem_preimage, φ.left_inv hy]; exact hx⟩
  have hWT : AnalyticAt ℂ (F.wTot x ∘ φ.symm) (φ (e b y).val) :=
    (F.w_analytic x φ hφ).analyticAt ((φ.isOpen_inter_preimage_symm (F.wSrc_open x)).mem_nhds hp)
  have hev : ((F.S b).w x : C b → ℂ) =ᶠ[𝓝 y] fun z ↦ F.wTot x (e b z).val :=
    Filter.eventually_of_mem (((F.S b).w x).open_source.mem_nhds hyw) fun z hz ↦ F.w_eq b x z hz
  have hd := fibre_mfderiv A hφ b hy hWT hev v
  rw [rf5_glue_eq_sector_aux (F.S b) κ hκ x y hyw hyD v]
  change rf4_sectorCoeff (D.deg x) (fun j ↦ rf4_extendBdd (κ.2 x j)) (D.c x + F.ε (β b) x)
      ((F.S b).w x y) * (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ((F.S b).w x) y v) = _
  rw [hd, hweq]
  ring

/-- The vertical coordinate of a chart of the atlas has nonvanishing differential on every fibre
over `U`: near each point a stationary outer chart or a disc coordinate of the plumbing is an
analytic function of the total space, whose fibre differential is its vertical derivative times
that of the vertical coordinate. -/
theorem vertical_mfderiv_ne_zero (A : HolomorphicFamilyAtlas E β π C e) {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D)
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ A.chart.atlas) (b : U) (y : C b)
    (hy : (e b y).val ∈ φ.source) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y (1 : ℂ)) ≠ 0 := by
  intro h0
  rcases (F.S b).cover y with hO | ⟨x, z, hz, hzy⟩
  · obtain ⟨i, w, hw, hwq⟩ := mem_iUnion.mp ((Set.ext_iff.mp D.P.covers _).mp hO)
    have hwt : w ∈ (D.P.chart i).target := D.P.contained i (subset_closure hw)
    have hi : (F.S b).h.symm y ∈ (D.P.chart i).source := hwq ▸ (D.P.chart i).map_target hwt
    have hsrc : (e b y).val ∈ F.outerSrc i := (F.outer_source b i y).mp hi
    have hp : φ (e b y).val ∈ φ.target ∩ φ.symm ⁻¹' F.outerSrc i :=
      ⟨φ.map_source hy, by rw [Set.mem_preimage, φ.left_inv hy]; exact hsrc⟩
    have hOT : AnalyticAt ℂ (F.outerTot i ∘ φ.symm) (φ (e b y).val) :=
      (F.outer_analytic i φ hφ).analyticAt
        ((φ.isOpen_inter_preimage_symm (F.outerSrc_open i)).mem_nhds hp)
    have hev : ((F.S b).h.symm.toOpenPartialHomeomorph ≫ₕ D.P.chart i : C b → ℂ) =ᶠ[𝓝 y]
        fun z ↦ F.outerTot i (e b z).val := by
      filter_upwards [(F.S b).h.symm.continuous.continuousAt.preimage_mem_nhds
        ((D.P.chart i).open_source.mem_nhds hi)] with z hz
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        Homeomorph.toOpenPartialHomeomorph_apply]
      exact F.outer_eq b i z hz
    have hd := fibre_mfderiv A hφ b hy hOT hev (1 : ℂ)
    refine rf5_mfderiv_atlas_ne_zero ((F.S b).stationary i) (y := y) (by simpa using hi) ?_
    rw [hd, h0, mul_zero]
  · have hzt := (F.S b).w_target x (subset_closure hz)
    have hyw : y ∈ ((F.S b).w x).source := hzy ▸ ((F.S b).w x).map_target hzt
    have hp : φ (e b y).val ∈ φ.target ∩ φ.symm ⁻¹' F.wSrc x :=
      ⟨φ.map_source hy, by rw [Set.mem_preimage, φ.left_inv hy]; exact (F.w_source b x y).mp hyw⟩
    have hWT : AnalyticAt ℂ (F.wTot x ∘ φ.symm) (φ (e b y).val) :=
      (F.w_analytic x φ hφ).analyticAt
        ((φ.isOpen_inter_preimage_symm (F.wSrc_open x)).mem_nhds hp)
    have hd := fibre_mfderiv A hφ b hy hWT (g := (F.S b).w x)
      (Filter.eventually_of_mem (((F.S b).w x).open_source.mem_nhds hyw)
        fun z hz ↦ F.w_eq b x z hz) (1 : ℂ)
    refine rf5_mfderiv_atlas_ne_zero ((F.S b).w_mem x) hyw ?_
    rw [hd, h0, mul_zero]

/-! ## The two units -/

/-- Body of `relForm_of_kernel_atlas` (unit ii.1): the port of `rf5_relForm_of_kernel_aux`. -/
theorem relForm_of_kernel_atlas_aux [FiniteDimensional ℂ E]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Function.Injective β)
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} {U : Set B} (F : AtlasFamilyPlumbing A U D)
    {Ω : Set E} (hΩ : IsOpen Ω) (k : E → rf4_Src D) (hk : AnalyticOnNhd ℂ k Ω)
    (hker : ∀ b : U, β b ∈ Ω → k (β b) ∈ (rf4_delta D (F.ε (β b))).ker) :
    atlasRelGlue F Ω k ∈ relForm A (U ∩ β ⁻¹' Ω) := by
  classical
  refine ⟨fun b ↦ ?_, fun φ hφ ↦ ?_⟩
  · by_cases hb : b ∈ U ∧ β b ∈ Ω
    · obtain ⟨L, hL⟩ := rf4_kernel_equiv (F.S ⟨b, hb.1⟩)
      have h := hL ⟨k (β b), hker ⟨b, hb.1⟩ hb.2⟩
      rw [atlasRelGlue_of_mem F k hb.1 hb.2, ← h]
      exact (L _).property
    · rw [atlasRelGlue_of_not_mem F k hb]
      exact (b3_HolForm ℂ _).zero_mem
  letI := A.chart
  haveI := A.manifold
  -- the outer and sector coefficients, and the glued coefficient `a`
  let ai : Fin D.P.n → E × ℂ → ℂ := fun i p ↦
    rf4_extendBdd ((k p.1).1.val i) (F.outerTot i (φ.symm p)) *
      fderiv ℂ (F.outerTot i ∘ φ.symm) p ((0 : E), (1 : ℂ))
  let a2 : Fin D.m → E × ℂ → ℂ := fun x p ↦
    rf4_sectorCoeff (D.deg x) (fun j ↦ rf4_extendBdd ((k p.1).2 x j)) (D.c x + F.ε p.1 x)
        (F.wTot x (φ.symm p)) * fderiv ℂ (F.wTot x ∘ φ.symm) p ((0 : E), (1 : ℂ))
  let cond : Fin D.P.n → E × ℂ → Prop := fun i p ↦
    φ.symm p ∈ F.outerSrc i ∧ F.outerTot i (φ.symm p) ∈ D.P.piece i
  let inner : Fin D.m → E × ℂ → Prop := fun x p ↦
    φ.symm p ∈ F.wSrc x ∧ F.wTot x (φ.symm p) ∈ rf4_innerDisc (D.deg x) D.r (F.ε p.1 x)
  let a : E × ℂ → ℂ := fun p ↦
    if h : ∃ i, cond i p then ai (Classical.choose h) p
    else if h : ∃ x, inner x p then a2 (Classical.choose h) p else 0
  -- on a fibre over `U`, the glued form against the outer and the sector coefficients
  have hF1 : ∀ (b : U) (y : C b) (hy : (e b y).val ∈ φ.source) (i : Fin D.P.n),
      cond i (φ (e b y).val) → ∀ v : TangentSpace 𝓘(ℂ, ℂ) y,
        rf4_glue (F.S b) (k (β b)) ⟨y, v⟩ = ai i (φ (e b y).val) * (show ℂ from
          mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y v) := by
    intro b y hy i hc v
    have hc' : (e b y).val ∈ F.outerSrc i ∧ F.outerTot i (e b y).val ∈ D.P.piece i := by
      have h := hc
      simp only [cond, φ.left_inv hy] at h
      exact h
    rw [outer_glue_eq A F hφ b _ y hy i hc'.1 hc'.2 v]
    simp only [ai, φ.left_inv hy, fibre_fst A hφ hy]
  have hF2 : ∀ (b : U), β b ∈ Ω → ∀ (y : C b) (hy : (e b y).val ∈ φ.source) (x : Fin D.m),
      inner x (φ (e b y).val) → ∀ v : TangentSpace 𝓘(ℂ, ℂ) y,
        rf4_glue (F.S b) (k (β b)) ⟨y, v⟩ = a2 x (φ (e b y).val) * (show ℂ from
          mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y v) := by
    intro b hbΩ y hy x hin v
    have hin' : (e b y).val ∈ F.wSrc x ∧
        F.wTot x (e b y).val ∈ rf4_innerDisc (D.deg x) D.r (F.ε (β b) x) := by
      have h := hin
      simp only [inner, φ.left_inv hy, fibre_fst A hφ hy] at h
      exact h
    rw [inner_glue_eq A F hφ b _ (hker b hbΩ) y hy x hin'.1 hin'.2 v]
    simp only [a2, φ.left_inv hy, fibre_fst A hφ hy]
  -- every fibre point over `U` is in an outer piece or an inner piece
  have hcov : ∀ (b : U) (y : C b), (e b y).val ∈ φ.source →
      (∃ i, cond i (φ (e b y).val)) ∨ ∃ x, inner x (φ (e b y).val) := by
    intro b y hy
    rcases (F.S b).cover y with hO2 | ⟨x, z, hz, hzy⟩
    · left
      obtain ⟨i, w, hw, hwq⟩ := mem_iUnion.mp ((Set.ext_iff.mp D.P.covers _).mp hO2)
      have hwt : w ∈ (D.P.chart i).target := D.P.contained i (subset_closure hw)
      have hi : (F.S b).h.symm y ∈ (D.P.chart i).source :=
        hwq ▸ (D.P.chart i).map_target hwt
      refine ⟨i, ?_, ?_⟩
      · rw [φ.left_inv hy]
        exact (F.outer_source b i y).mp hi
      · rw [φ.left_inv hy, ← F.outer_eq b i y hi, ← hwq, (D.P.chart i).right_inv hwt]
        exact hw
    · right
      have hzt := (F.S b).w_target x (subset_closure hz)
      have hyw : y ∈ ((F.S b).w x).source := hzy ▸ ((F.S b).w x).map_target hzt
      refine ⟨x, ?_, ?_⟩
      · rw [φ.left_inv hy]
        exact (F.w_source b x y).mp hyw
      · rw [φ.left_inv hy, fibre_fst A hφ hy, ← F.w_eq b x y hyw, ← hzy,
          ((F.S b).w x).right_inv hzt]
        exact hz
  -- the glued form in the chart
  have hid : ∀ (b : U), β b ∈ Ω → ∀ (y : C b), (e b y).val ∈ φ.source →
      ∀ v : TangentSpace 𝓘(ℂ, ℂ) y,
        rf4_glue (F.S b) (k (β b)) ⟨y, v⟩ = a (φ (e b y).val) * (show ℂ from
          mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y v) := by
    intro b hbΩ y hy v
    by_cases hO : ∃ i, cond i (φ (e b y).val)
    · simp only [a, hO, ↓reduceDIte]
      exact hF1 b y hy _ (Classical.choose_spec hO) v
    · have hin : ∃ x, inner x (φ (e b y).val) := (hcov b y hy).resolve_left hO
      simp only [a, hO, hin, ↓reduceDIte]
      exact hF2 b hbΩ y hy _ (Classical.choose_spec hin) v
  -- chart points of fibres over `U ∩ β⁻¹ Ω`
  have hpt : ∀ q ∈ φ.target ∩ Prod.fst ⁻¹' (β '' (U ∩ β ⁻¹' Ω)),
      ∃ (b : U) (y : C b), β b ∈ Ω ∧ (e b y).val ∈ φ.source ∧ φ (e b y).val = q := by
    rintro q ⟨hqt, b, ⟨hbU, hbΩ⟩, hbq⟩
    obtain ⟨y, hy⟩ := exists_fibre_point A hβ hφ hqt hbq
    refine ⟨⟨b, hbU⟩, y, hbΩ, ?_, ?_⟩
    · change (e b y).val ∈ φ.source
      rw [hy]
      exact φ.map_target hqt
    · change φ (e b y).val = q
      rw [hy, φ.right_inv hqt]
  -- `a` agrees with any coefficient that represents the glued form at the same point
  have hagree : ∀ q ∈ φ.target ∩ Prod.fst ⁻¹' (β '' (U ∩ β ⁻¹' Ω)), ∀ f : E × ℂ → ℂ,
      (∀ (b : U) (y : C b), β b ∈ Ω → (e b y).val ∈ φ.source → φ (e b y).val = q →
        rf4_glue (F.S b) (k (β b)) ⟨y, (1 : ℂ)⟩ = f q * (show ℂ from
          mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) y (1 : ℂ))) →
      a q = f q := by
    intro q hq f hf
    obtain ⟨b, y, hbΩ, hy, rfl⟩ := hpt q hq
    have h1 := hid b hbΩ y hy (1 : ℂ)
    rw [hf b y hbΩ hy rfl] at h1
    exact (mul_right_cancel₀ (vertical_mfderiv_ne_zero A F hφ b y hy) h1).symm
  refine ⟨a, fun p₀ hp₀ ↦ ?_, fun b hb y hy v ↦ ?_⟩
  · obtain ⟨b₀, y₀, hb₀Ω, hy₀, hpy₀⟩ := hpt p₀ hp₀
    have hpt₀ : p₀ ∈ φ.target := hp₀.1
    have hp₀Ω : p₀.1 ∈ Ω := by rw [← hpy₀, fibre_fst A hφ hy₀]; exact hb₀Ω
    have hp₀U : p₀.1 ∈ β '' U := ⟨b₀, b₀.property, by rw [← hpy₀, fibre_fst A hφ hy₀]⟩
    rcases hcov b₀ y₀ hy₀ with ⟨i, hi⟩ | ⟨x, hx⟩
    · rw [hpy₀] at hi
      have hN : IsOpen ((φ.target ∩ φ.symm ⁻¹' F.outerSrc i) ∩
          (F.outerTot i ∘ φ.symm) ⁻¹' D.P.piece i) :=
        (F.outer_analytic i φ hφ).continuousOn.isOpen_inter_preimage
          (φ.isOpen_inter_preimage_symm (F.outerSrc_open i)) (D.P.isOpen i)
      have hp₀N : p₀ ∈ (φ.target ∩ φ.symm ⁻¹' F.outerSrc i) ∩
          (F.outerTot i ∘ φ.symm) ⁻¹' D.P.piece i := ⟨⟨hpt₀, hi.1⟩, hi.2⟩
      have hOT : AnalyticAt ℂ (F.outerTot i ∘ φ.symm) p₀ :=
        (F.outer_analytic i φ hφ).analyticAt
          ((φ.isOpen_inter_preimage_symm (F.outerSrc_open i)).mem_nhds ⟨hpt₀, hi.1⟩)
      have hk1 : AnalyticOnNhd ℂ (fun s ↦ (k s).1.val i) Ω := fun s hs ↦
        (((rf2_bddForm_coeff D.P i).comp
          (ContinuousLinearMap.fst ℂ (rf2_bddForm D.P) (rf4_Disc D))).analyticAt _).comp (hk s hs)
      have hpair : AnalyticAt ℂ (fun q : E × ℂ ↦ (q.1, (F.outerTot i ∘ φ.symm) q)) p₀ :=
        analyticAt_fst.prod hOT
      have hai : AnalyticAt ℂ (ai i) p₀ :=
        ((extendBdd_analyticAt (D.P.isOpen i) hΩ hk1 hp₀Ω hi.2).comp_of_eq hpair rfl).mul
          (vertical_analyticAt hOT)
      have hag : ∀ q ∈ φ.target ∩ Prod.fst ⁻¹' (β '' (U ∩ β ⁻¹' Ω)),
          q ∈ (φ.target ∩ φ.symm ⁻¹' F.outerSrc i) ∩ (F.outerTot i ∘ φ.symm) ⁻¹' D.P.piece i →
          a q = ai i q := by
        intro q hq hqN
        refine hagree q hq (ai i) fun b y _ hy hyq ↦ ?_
        rw [← hyq]
        exact hF1 b y hy i (by rw [hyq]; exact ⟨hqN.1.2, hqN.2⟩) (1 : ℂ)
      refine hai.analyticWithinAt.congr_of_eventuallyEq ?_ (hag p₀ hp₀ hp₀N)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hN.mem_nhds hp₀N)] with q hq hqN
      exact hag q hq hqN
    · rw [hpy₀] at hx
      have hWp : AnalyticAt ℂ (F.wTot x ∘ φ.symm) p₀ :=
        (F.w_analytic x φ hφ).analyticAt
          ((φ.isOpen_inter_preimage_symm (F.wSrc_open x)).mem_nhds ⟨hpt₀, hx.1⟩)
      have hεp : AnalyticAt ℂ (fun q : E × ℂ ↦ F.ε q.1 x) p₀ :=
        ((ContinuousLinearMap.proj x : (Fin D.m → ℂ) →L[ℂ] ℂ).analyticAt _).comp
          ((F.ε_analytic p₀.1 hp₀U).comp analyticAt_fst)
      have ha2 : AnalyticAt ℂ (a2 x) p₀ := by
        show AnalyticAt ℂ (fun p : E × ℂ ↦ rf4_sectorCoeff (D.deg x)
          (fun j ↦ rf4_extendBdd ((k p.1).2 x j)) (D.c x + F.ε p.1 x) ((F.wTot x ∘ φ.symm) p) *
            fderiv ℂ (F.wTot x ∘ φ.symm) p ((0 : E), (1 : ℂ))) p₀
        refine AnalyticAt.mul ?_ (vertical_analyticAt hWp)
        unfold rf4_sectorCoeff
        refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ ↦ (hWp.pow _).mul ?_)
        have he' : AnalyticOnNhd ℂ (fun s ↦ (k s).2 x j) Ω := fun s hs ↦
          (((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj x).comp
            (ContinuousLinearMap.snd ℂ (rf2_bddForm D.P) (rf4_Disc D)))).analyticAt _).comp
            (hk s hs)
        have hball : D.c x + F.ε p₀.1 x + (F.wTot x ∘ φ.symm) p₀ ^ D.deg x ∈
            Metric.ball (D.c x) (2 * D.r) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have : D.c x + F.ε p₀.1 x + (F.wTot x ∘ φ.symm) p₀ ^ D.deg x - D.c x =
              (F.wTot x ∘ φ.symm) p₀ ^ D.deg x + F.ε p₀.1 x := by ring
          rw [this]
          exact hx.2
        have hpair : AnalyticAt ℂ (fun q : E × ℂ ↦
            (q.1, D.c x + F.ε q.1 x + (F.wTot x ∘ φ.symm) q ^ D.deg x)) p₀ :=
          analyticAt_fst.prod ((analyticAt_const.add hεp).add (hWp.pow _))
        exact (extendBdd_analyticAt Metric.isOpen_ball hΩ he' hp₀Ω hball).comp_of_eq hpair rfl
      have hU2 : IsOpen (φ.target ∩ φ.symm ⁻¹' F.wSrc x) :=
        φ.isOpen_inter_preimage_symm (F.wSrc_open x)
      have hcont : ContinuousAt (fun q : E × ℂ ↦
          ‖(F.wTot x ∘ φ.symm) q ^ D.deg x + F.ε q.1 x‖) p₀ :=
        ((hWp.continuousAt.pow _).add hεp.continuousAt).norm
      have hev : ∀ᶠ q in 𝓝 p₀, q ∈ φ.target ∩ φ.symm ⁻¹' F.wSrc x ∧
          ‖(F.wTot x ∘ φ.symm) q ^ D.deg x + F.ε q.1 x‖ < 2 * D.r :=
        Filter.Eventually.and (hU2.mem_nhds ⟨hpt₀, hx.1⟩)
          (hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hx.2))
      have hag : ∀ q ∈ φ.target ∩ Prod.fst ⁻¹' (β '' (U ∩ β ⁻¹' Ω)), inner x q →
          a q = a2 x q := by
        intro q hq hqx
        refine hagree q hq (a2 x) fun b y hbΩ hy hyq ↦ ?_
        rw [← hyq]
        exact hF2 b hbΩ y hy x (by rw [hyq]; exact hqx) (1 : ℂ)
      refine ha2.analyticWithinAt.congr_of_eventuallyEq ?_ (hag p₀ hp₀ hx)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with q hq hq'
      exact hag q hq ⟨hq'.1.2, hq'.2⟩
  · rw [atlasRelGlue_of_mem F k hb.1 hb.2]
    exact hid ⟨b, hb.1⟩ hb.2 y hy v

/-- Body of `relForm_extension_of_plumbing_of_finrank` (unit ii.2): the port of
`rf5_relForm_extend_aux`, with the rank input `hrank` in place of
`b63e_holForm_finrank_homeomorph` and the base coordinate carried to `ℂ^k` by a linear
equivalence. -/
theorem relForm_extension_of_plumbing_of_finrank_aux [FiniteDimensional ℂ E]
    [TopologicalSpace B]
    [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} {U : Set B} (hU : IsOpen U)
    (F : AtlasFamilyPlumbing A U D) {c : B} (hc : c ∈ U)
    (hrank : ∀ᶠ b in 𝓝 c,
      Module.finrank ℂ (b3_HolForm ℂ (C b)) = Module.finrank ℂ (b3_HolForm ℂ (C c)))
    (η : b3_HolForm ℂ (C c)) :
    ∃ W : Set B, IsOpen W ∧ c ∈ W ∧ W ⊆ U ∧ ∃ θ : relForm A W, relFormAt θ c = η := by
  classical
  obtain ⟨R, hR, hRo, hcR⟩ := eventually_nhds_iff.1 hrank
  have hΩ0 : IsOpen (β '' (U ∩ R)) := hβ.isOpenMap _ (hU.inter hRo)
  let L : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let V' : Set (Fin (Module.finrank ℂ E) → ℂ) := L.symm ⁻¹' (β '' (U ∩ R))
  have hV'o : IsOpen V' := hΩ0.preimage L.symm.continuous
  let T : (Fin (Module.finrank ℂ E) → ℂ) → rf4_Src D →L[ℂ] rf4_Tgt D := fun s ↦
    rf4_delta D (F.ε (L.symm s))
  have hT : AnalyticOnNhd ℂ T V' := by
    intro s hs
    obtain ⟨b, hbV, hb⟩ := hs
    let bU : U := ⟨b, hbV.1⟩
    have hb' : β bU = L.symm s := hb
    have hεa : AnalyticAt ℂ F.ε (L.symm s) := F.ε_analytic _ ⟨b, hbV.1, hb⟩
    have hsmall : F.ε (L.symm s) ∈ rf4_polydisc D.m D.r := by
      rw [← hb']
      exact (F.S bU).small
    exact ((rf4_delta_analytic D _ hsmall).comp hεa).comp_of_eq
      ((L.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E).analyticAt s) rfl
  have hd : ∀ s ∈ V', Module.finrank ℂ (T s).ker = Module.finrank ℂ (b3_HolForm ℂ (C c)) := by
    intro s hs
    obtain ⟨b, hbV, hb⟩ := hs
    let bU : U := ⟨b, hbV.1⟩
    have hb' : β bU = L.symm s := hb
    have h1 := (rf4_ker_finrank (F.S bU)).2
    rw [hb'] at h1
    change Module.finrank ℂ (rf4_delta D (F.ε (L.symm s))).ker = _
    rw [h1]
    exact hR b hbV.2
  have hTb : ∀ b : B, T (L (β b)) = rf4_delta D (F.ε (β b)) := fun b ↦ by
    simp only [T, ContinuousLinearEquiv.symm_apply_apply]
  have hs₀ : L (β c) ∈ V' := ⟨c, ⟨hc, hcR⟩, (L.symm_apply_apply _).symm⟩
  have hF0 : (T (L (β c))).IsFredholm := by
    rw [hTb]
    exact rf4_delta_isFredholm (F.S ⟨c, hc⟩)
  obtain ⟨W', hW', hsW', -, f, hf, hfr⟩ :=
    b63r_analytic_kernel_frame V' hV'o T hT (L (β c)) hs₀ hF0 hd
  obtain ⟨Φ, hΦ⟩ := rf4_kernel_equiv (F.S ⟨c, hc⟩)
  have hk₀ : ((Φ.symm η : (rf4_delta D (F.ε (β c))).ker) : rf4_Src D) ∈
      Submodule.span ℂ (Set.range fun i ↦ f i (L (β c))) := by
    rw [(hfr (L (β c)) hsW').2, hTb]
    exact (Φ.symm η).property
  obtain ⟨cf, hcf⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hk₀
  let kk : E → rf4_Src D := fun x ↦ ∑ i, cf i • f i (L x)
  let Ω : Set E := L ⁻¹' W'
  have hΩ : IsOpen Ω := hW'.preimage L.continuous
  have hkk : AnalyticOnNhd ℂ kk Ω := fun x hx ↦
    Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_const (v := cf i)).smul
      ((hf i (L x) hx).comp ((L : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).analyticAt x))
  have hker : ∀ b : U, β b ∈ Ω → kk (β b) ∈ (rf4_delta D (F.ε (β b))).ker := by
    intro b hb
    have hmem : kk (β b) ∈ Submodule.span ℂ (Set.range fun i ↦ f i (L (β b))) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [(hfr (L (β b)) hb).2, hTb] at hmem
    exact hmem
  refine ⟨U ∩ β ⁻¹' Ω, hU.inter (hΩ.preimage hβ.continuous), ⟨hc, hsW'⟩,
    Set.inter_subset_left,
    ⟨atlasRelGlue F Ω kk, relForm_of_kernel_atlas_aux A hβ.injective F hΩ kk hkk hker⟩, ?_⟩
  apply Subtype.ext
  change atlasRelGlue F Ω kk c = (η : TangentBundle 𝓘(ℂ, ℂ) (C c) → ℂ)
  have hη : (η : TangentBundle 𝓘(ℂ, ℂ) (C c) → ℂ) = rf4_glue (F.S ⟨c, hc⟩) (Φ.symm η) := by
    rw [← hΦ, Φ.apply_symm_apply]
  rw [atlasRelGlue_of_mem F kk hc hsW', hη]
  exact congrArg _ hcf

end HodgeLean.Foundations.Program.HolomorphicRelativeFramesKernelProofs
