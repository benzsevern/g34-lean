module

public import HodgeLean.Adapters.NormalConeB4aGysinComponentChartDimension
public import HodgeLean.Adapters.NormalConeB4aGysinLocalDimension

@[expose] public section

/-! # Reformulated bridge of A3-B4a: dimension of a source flattened by a chart

Let `f : X ⟶ Y` be injective on complex points and `Φ` a holomorphic chart of `Y(ℂ)` into
`ℂⁿ × ℂᶜ` whose normal coordinate vanishes on the image of `f`. A smooth source has relative
dimension at most `n` at every point over the chart, every irreducible component of `X` whose
closure meets the chart has dimension at most `n`, and one open of `X` of dimension at most `n`
contains every point over the chart. Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §5.4;
Hartshorne, *Algebraic Geometry*, Exercise II.3.20. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- A smooth source injective on complex points, whose image has vanishing normal coordinate in a
holomorphic chart, has relative dimension at most the tangential dimension of the chart. -/
theorem a3b4g_smooth_source_flat_dimension_le
    (X Y : Over (Spec (CommRingCat.of ℂ))) (d n c : ℕ)
    [SmoothOfRelativeDimension d X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) (hf : Function.Injective (Point.map f))
    (Φ : OpenPartialHomeomorph (ComplexPoint Y) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart Y.hom Φ)
    (hflat : ∀ x : ComplexPoint X, Point.map f x ∈ Φ.source → (Φ (Point.map f x)).2 = 0)
    (x : ComplexPoint X) (hx : Point.map f x ∈ Φ.source) : d ≤ n := by
  let e := chartAt (Fin d → ℂ) x
  let V := Point.map f ⁻¹' Φ.source
  let U := e.target ∩ e.symm ⁻¹' V
  have hU : IsOpen U := e.isOpen_inter_preimage_symm
    (Φ.open_source.preimage (Point.continuous_map f))
  have hxs : x ∈ e.source := mem_chart_source (Fin d → ℂ) x
  have hne : U.Nonempty := by
    refine ⟨e x, e.map_source hxs, ?_⟩
    change Point.map f (e.symm (e x)) ∈ Φ.source
    rwa [e.left_inv hxs]
  let F : (Fin d → ℂ) → ((Fin n → ℂ) × (Fin 0 → ℂ)) :=
    fun a => ((Φ (Point.map f (e.symm a))).1, 0)
  have hF : AnalyticOnNhd ℂ F U := by
    intro a ha
    have h := a3b4a_gysin_smooth_source_coordinate_parametrization X Y d n c f Φ hΦ x a ha
    exact (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin c → ℂ)).analyticAt _ |>.comp h
      |>.prod analyticAt_const
  have hfin : ∀ a, {z | z ∈ U ∧ F z = a}.Finite := by
    intro a
    apply Set.Subsingleton.finite
    intro u hu v hv
    apply e.symm.injOn hu.1.1 hv.1.1
    apply hf
    apply Φ.injOn hu.1.2 hv.1.2
    have h0 : F u = F v := hu.2.trans hv.2.symm
    have h1 := congrArg Prod.fst h0
    exact Prod.ext (by simpa [F] using h1) ((hflat _ hu.1.2).trans (hflat _ hv.1.2).symm)
  simpa using a3b4a_gysin_finite_fibre_product_dimension_le U hU hne F hF hfin

/-- Every irreducible component of a source flattened by a holomorphic chart, whose closure meets
the chart, has dimension at most the tangential dimension of the chart. -/
theorem a3b4g_component_dimension_in_flat_chart
    (X Y : Over (Spec (CommRingCat.of ℂ))) [IsNoetherian X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) (hf : Function.Injective (Point.map f)) (ξ : X.left) {n c : ℕ}
    (Φ : OpenPartialHomeomorph (ComplexPoint Y) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart Y.hom Φ)
    (hflat : ∀ x : ComplexPoint X, Point.map f x ∈ Φ.source → (Φ (Point.map f x)).2 = 0)
    (x : ComplexPoint X) (hx : Point.map f x ∈ Φ.source)
    (hxξ : x.underlying ∈ closure ({ξ} : Set X.left)) :
    topologicalKrullDim (cycleComponent X.left ξ) ≤ (n : ℕ) := by
  let C := Over.mk (cycleComponentι X.left ξ ≫ X.hom)
  let i : C ⟶ X := Over.homMk (cycleComponentι X.left ξ) rfl
  letI : IsIntegral C.left := inferInstanceAs (IsIntegral (cycleComponent X.left ξ))
  letI : LocallyOfFiniteType C.hom :=
    inferInstanceAs (LocallyOfFiniteType (cycleComponentι X.left ξ ≫ X.hom))
  letI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι X.left ξ))
  letI : IsSeparated C.hom :=
    inferInstanceAs (IsSeparated (cycleComponentι X.left ξ ≫ X.hom))
  letI : NoetherianSpace C.left := i.left.isClosedEmbedding.isInducing.noetherianSpace
  have hxrange : x ∈ Set.range (Point.map i) := by
    rw [ComplexPoint.range_map_of_isImmersion_of_comm X C i]
    change x.underlying ∈ Set.range (cycleComponentι X.left ξ)
    rwa [range_cycleComponentι]
  obtain ⟨z, hz⟩ := hxrange
  let A := C.hom.smoothLocus
  letI : Nonempty A :=
    ⟨⟨genericPoint C.left, C.hom.genericPoint_mem_smoothLocus_of_perfectField⟩⟩
  have hdense := HodgeLean.Foundations.AnalyticDivisorAlgebraic24.gaga24_dense_overOpen C A
  have hO : IsOpen (Point.map (i ≫ f) ⁻¹' Φ.source) :=
    Φ.open_source.preimage (Point.continuous_map (i ≫ f))
  have hzO : z ∈ Point.map (i ≫ f) ⁻¹' Φ.source := by
    change Point.map f (Point.map i z) ∈ Φ.source
    rwa [hz]
  obtain ⟨w, hwA, hwO⟩ := hdense.inter_nhds_nonempty (hO.mem_nhds hzO)
  letI : IsIntegral A.toScheme := isIntegral_of_isOpenImmersion A.ι
  letI : Smooth (A.ι ≫ C.hom) := C.hom.smooth_restrict_smoothLocus
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension (A.ι ≫ C.hom)
  letI : SmoothOfRelativeDimension d (A.ι ≫ C.hom) := hd
  let S := ComplexPoint.openScheme C A
  let j : S ⟶ C := ComplexPoint.openInclusion C A
  let g : S ⟶ Y := j ≫ i ≫ f
  letI : SmoothOfRelativeDimension d S.hom := hd
  letI : LocallyOfFiniteType S.hom := inferInstanceAs (LocallyOfFiniteType (A.ι ≫ C.hom))
  letI : NoetherianSpace A.toScheme := A.ι.isOpenEmbedding.isInducing.noetherianSpace
  letI : NoetherianSpace S.left := inferInstanceAs (NoetherianSpace A.toScheme)
  letI : QuasiCompact S.hom := inferInstance
  letI : IsSeparated S.hom := inferInstanceAs (IsSeparated (A.ι ≫ C.hom))
  letI : Mono i := Over.mono_of_mono_left i
  letI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion A.ι)
  letI : Mono j := Over.mono_of_mono_left j
  let wa := (ComplexPoint.openHomeomorph C A).symm ⟨w, hwA⟩
  have hwmap : Point.map j wa = w :=
    congrArg Subtype.val ((ComplexPoint.openHomeomorph C A).apply_symm_apply ⟨w, hwA⟩)
  have hgmap : ∀ v, Point.map g v = Point.map f (Point.map i (Point.map j v)) := fun _ => rfl
  have hginj : Function.Injective (Point.map g) := by
    intro a b hab
    rw [hgmap, hgmap] at hab
    exact ComplexPoint.map_injective_of_mono j (ComplexPoint.map_injective_of_mono i (hf hab))
  have hgflat : ∀ v : ComplexPoint S, Point.map g v ∈ Φ.source → (Φ (Point.map g v)).2 = 0 := by
    intro v hv
    rw [hgmap] at hv ⊢
    exact hflat _ hv
  have hgw : Point.map g wa ∈ Φ.source := by
    rw [hgmap, hwmap]
    exact hwO
  have hdchart : d ≤ n := a3b4g_smooth_source_flat_dimension_le S Y d n c g hginj Φ hΦ hgflat wa hgw
  exact (a3b4a_gysin_integral_dimension_bound_of_smooth_open C A d).trans
    (by exact_mod_cast hdchart)

/-- One open of a source flattened by a holomorphic chart contains every point over the chart and
has dimension at most the tangential dimension of the chart. -/
theorem a3b4g_flat_chart_region
    (X Y : Over (Spec (CommRingCat.of ℂ))) [IsNoetherian X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) (hf : Function.Injective (Point.map f)) {n c : ℕ}
    (Φ : OpenPartialHomeomorph (ComplexPoint Y) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart Y.hom Φ)
    (hflat : ∀ x : ComplexPoint X, Point.map f x ∈ Φ.source → (Φ (Point.map f x)).2 = 0) :
    ∃ W : X.left.Opens, (∀ x : ComplexPoint X, Point.map f x ∈ Φ.source → x.underlying ∈ W) ∧
      topologicalKrullDim W.toScheme ≤ (n : ℕ) := by
  classical
  let B : Set X.left := {ξ | ξ ∈ genericPoints X.left ∧
    ¬ ∃ x : ComplexPoint X, Point.map f x ∈ Φ.source ∧ x.underlying ∈ closure ({ξ} : Set X.left)}
  have hB : B.Finite :=
    (genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := X.left))).subset
      (fun _ h => h.1)
  have hclosed : IsClosed (⋃ ξ ∈ B, closure ({ξ} : Set X.left)) :=
    hB.isClosed_biUnion (fun _ _ => isClosed_closure)
  let W : X.left.Opens := ⟨(⋃ ξ ∈ B, closure ({ξ} : Set X.left))ᶜ, hclosed.isOpen_compl⟩
  have hcontain : ∀ x : ComplexPoint X, Point.map f x ∈ Φ.source → x.underlying ∈ W := by
    intro x hx hxB
    obtain ⟨ξ, hξ, hxξ⟩ := Set.mem_iUnion₂.mp hxB
    exact hξ.2 ⟨x, hx, hxξ⟩
  have hheight : ∀ y ∈ W, (↑(Order.height y) : WithBot ℕ∞) ≤ n := by
    intro y hy
    let K : irreducibleComponents X.left :=
      ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
    let ξ := (genericPoints.ofComponent K).val
    have hξ : ξ ∈ genericPoints X.left := (genericPoints.ofComponent K).property
    have hyξ : y ∈ closure ({ξ} : Set X.left) := by
      change y ∈ closure ({(genericPoints.ofComponent K).val} : Set X.left)
      rw [(genericPoints.isGenericPoint_ofComponent K).def]
      exact mem_irreducibleComponent
    have hmeet : ∃ x : ComplexPoint X, Point.map f x ∈ Φ.source ∧
        x.underlying ∈ closure ({ξ} : Set X.left) := by
      by_contra hn
      exact hy (Set.mem_iUnion₂.mpr ⟨ξ, ⟨hξ, hn⟩, hyξ⟩)
    obtain ⟨x, hx, hxξ⟩ := hmeet
    have hξheight : (↑(Order.height ξ) : WithBot ℕ∞) ≤ n := by
      simpa only [topologicalKrullDim_cycleComponent] using
        a3b4g_component_dimension_in_flat_chart X Y f hf ξ Φ hΦ hflat x hx hxξ
    have hle : y ≤ ξ := Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr hyξ)
    exact (WithBot.coe_le_coe.mpr (Order.height_mono hle)).trans hξheight
  have hiff : ∀ a b, W.ι a ≤ W.ι b ↔ a ≤ b := by
    intro a b
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact W.ι.isOpenEmbedding.isInducing.specializes_iff
  have hstrict : StrictMono W.ι := fun a b hab =>
    lt_iff_le_not_ge.mpr ⟨(hiff a b).mpr hab.le, fun h => hab.not_ge ((hiff b a).mp h)⟩
  refine ⟨W, hcontain, ?_⟩
  rw [Scheme.topologicalKrullDim_eq_orderKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  exact (WithBot.coe_le_coe.mpr
    (Order.height_le_height_apply_of_strictMono W.ι hstrict y)).trans (hheight (W.ι y) y.2)

end HodgeLean.Adapters
