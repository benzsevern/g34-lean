module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackChartsDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusLieChartsDefs
public import HodgeLean.Adapters.UniformizationBiholomorphic

/-! # Normalizing a smooth pullback chart against the actual fibre exponential

The local product charts supply the group operations via the morphisms over the base.
The derivative of the exponential in each vertical chart determines the frame.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace Filter
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj ContDiff MonoidalCategory Topology

namespace HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts

open RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open SmoothPullbackCharts

private theorem ofSection_fibre {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (b : B)
    (x : ComplexPoint (b1_complexFiber A (q b)).total) :
    ofSection q b (b1_fiber_complexPoints_group A (q b) x) = pointInPullback A q b x :=
  Subtype.ext rfl

private theorem section_inj {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    {X : Over M.left} (q : B → ComplexPoint M) (b : B) :
    Function.Injective (fun x : Over.mk (q b).left ⟶ X ↦ ofSection q b x) := by
  intro x y h
  exact Over.OverMorphism.ext (congrArg (fun p : Pullback M X q ↦ p.1.2.left) h)

private theorem fibrePoint_continuous {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (b : B) :
    Continuous (pointInPullback A q b) := by
  obtain ⟨e, he⟩ := relTorus_fibreHomeomorph M A (q b)
  have hi : Continuous (relTorus_fibreIncl M A (q b)) :=
    (continuous_subtype_val.comp e.continuous).congr (fun x ↦ he x)
  exact (continuous_const.prodMk hi).subtype_mk _

private theorem hasFDerivAt_equiv_of_localInverse {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : OpenPartialHomeomorph V W) {v : V} (hv : v ∈ e.source)
    (hf : DifferentiableAt ℂ e v) (hg : DifferentiableAt ℂ e.symm (e v)) :
    ∃ L : V ≃L[ℂ] W, HasFDerivAt e (L : V →L[ℂ] W) v := by
  let f := fderiv ℂ e v
  let g := fderiv ℂ e.symm (e v)
  have hf' : HasFDerivAt e f v := hf.hasFDerivAt
  have hg' : HasFDerivAt e.symm g (e v) := hg.hasFDerivAt
  have hl : HasFDerivAt (id : V → V) (g.comp f) v := by
    apply (hg'.comp v hf').congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hv] with w hw
    exact (e.left_inv hw).symm
  have hr : HasFDerivAt (id : W → W) (f.comp g) (e v) := by
    have hf'' : HasFDerivAt e f (e.symm (e v)) := by rw [e.left_inv hv]; exact hf'
    apply (hf''.comp (e v) hg').congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source hv)] with w hw
    exact (e.right_inv hw).symm
  let L := ContinuousLinearEquiv.equivOfInverse f g
    (fun w ↦ DFunLike.congr_fun (hl.unique (hasFDerivAt_id v)) w)
    (fun w ↦ DFunLike.congr_fun (hr.unique (hasFDerivAt_id (e v))) w)
  exact ⟨L, hf'⟩

private theorem normalizeVertical {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : W → V} (L : W ≃L[ℂ] V) (hL : HasFDerivAt f (L : W →L[ℂ] V) 0) :
    HasFDerivAt (fun v ↦ f (L.symm v)) (ContinuousLinearMap.id ℂ V) 0 := by
  have hz : L.symm (0 : V) = 0 := map_zero _
  have h' : HasFDerivAt f (L : W →L[ℂ] V) (L.symm 0) := hz.symm ▸ hL
  have hf := h'.comp 0 ((L.symm : V →L[ℂ] W).hasFDerivAt (x := 0))
  have he : (L : W →L[ℂ] V).comp (L.symm : V →L[ℂ] W) = ContinuousLinearMap.id ℂ V :=
    ContinuousLinearMap.ext L.apply_symm_apply
  rw [he] at hf
  exact hf

private theorem section_powers {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (x : ComplexPoint (b1_complexFiber A σ).total) (n : ℕ) :
    b1_fiber_complexPoints_group A σ x ≫ (𝟙 A.total) ^ n =
      b1_fiber_complexPoints_group A σ (x ^ n) := by
  rw [MonObj.comp_pow, Category.comp_id, map_pow]

/-- Normalize the vertical coordinates of the section chart using the exponential of each smooth
commutative fibre.
Source: Conrad, Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic (2005), §7.1
(checked against source in the relative exponential specification). -/
theorem normalizedLieCharts_of_sectionCharts_smooth
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    {r : ℕ} (D : SectionCharts E A.total q η[A.total] r) :
    let exp (b : B) :
        (Fin (fibreDimension A (q b)) → ℂ) →+ Additive (ComplexPoint (b1_complexFiber A (q b)).total) :=
      let Y := (b1_complexFiber A (q b)).total
      letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
      letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
        (complexSelfProductIntegral_of_isIntegral Y)
      complexExponentialHom Y (fibreDimension A (q b))
    ∃ frame : ∀ b, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ),
      Nonempty (AnalyticLieCharts E (Fin r → ℂ)
        (fun b ↦ (exp b).comp (frame b).toLinearMap.toAddMonoidHom)
        (fun b x ↦ pointInPullback A q b x.toMul) (fun x ↦ x.1.1)) := by
  classical
  intro exp
  have verticalDerivative (b : B) :
      ∃ L : (Fin (fibreDimension A (q b)) → ℂ) ≃L[ℂ] (Fin r → ℂ),
        HasFDerivAt (fun v ↦ (D.chart.symm (pointInPullback A q b (exp b v).toMul)).2)
          (L : (Fin (fibreDimension A (q b)) → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
    let Y := (b1_complexFiber A (q b)).total
    let d := fibreDimension A (q b)
    let _ : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
    let _ : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
      (complexSelfProductIntegral_of_isIntegral Y)
    let nativeDimension : SmoothOfRelativeDimension d Y.hom := inferInstance
    let _ : SmoothOfRelativeDimension d Y.hom := nativeDimension
    let _ : SmoothOfRelativeDimension d (Fibre A.total (q b)).hom :=
      show SmoothOfRelativeDimension d Y.hom from nativeDimension
    obtain ⟨k, hk, hke, hka, hk'⟩ := D.fibre_chart b d
    have h1 : (1 : ComplexPoint Y) ∈ k.source := by
      apply hk
      exact (b1_fiber_complexPoints_group A (q b)).map_one
    obtain ⟨e, he, heq, hes⟩ := spec_complexExponential_localBiholomorph Y d 0
    have he1 : e 0 = (1 : ComplexPoint Y) := by
      have h := (heq he).symm
      change e 0 = (complexExponentialHom Y d 0).toMul at h
      rw [map_zero] at h
      exact h
    let j := e.trans k
    have hk0 : e 0 ∈ k.source := by
      rw [he1]
      exact h1
    have hj : (0 : Fin d → ℂ) ∈ j.source := ⟨he, hk0⟩
    have hea : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e e.source :=
      (spec_contMDiff_complexExponential Y d).contMDiffOn.congr (fun _ hv ↦ (heq hv).symm)
    have hja : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin r → ℂ) ω j 0 :=
      ((hka _ hj.2).contMDiffAt (k.open_source.mem_nhds hj.2)).comp _
        ((hea _ he).contMDiffAt (e.open_source.mem_nhds he))
    have hjt := j.map_source hj
    have hjs : ContMDiffAt 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, Fin d → ℂ) ω j.symm (j 0) :=
      ((hes _ hjt.2).contMDiffAt (e.open_target.mem_nhds hjt.2)).comp _
        ((hk' _ hjt.1).contMDiffAt (k.open_target.mem_nhds hjt.1))
    obtain ⟨L, hL⟩ := hasFDerivAt_equiv_of_localInverse j hj
      (hja.contDiffAt.differentiableAt (by simp)) (hjs.contDiffAt.differentiableAt (by simp))
    refine ⟨L, hL.congr_of_eventuallyEq ?_⟩
    filter_upwards [j.open_source.mem_nhds hj] with v hv
    have hkv : e v ∈ k.source := hv.2
    have hcharts := hke (e v) hkv
    have he' : e v = (exp b v).toMul := (heq hv.1).symm
    have hchart : D.chart (b, j v) = pointInPullback A q b (e v) :=
      hcharts.2.trans (ofSection_fibre A q b (e v))
    rw [← he', ← hchart]
    have hjv : (b, j v) ∈ D.chart.source := hcharts.1
    exact congrArg Prod.snd (D.chart.left_inv hjv)

  choose L hL using verticalDerivative
  let frame := fun b ↦ (L b).symm.toLinearEquiv
  have hu : (1 : (𝟙_ (Over M.left)) ⟶ A.total) = η[A.total] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have hm : lift η[A.total] η[A.total] ≫ μ[A.total] = η[A.total] := by
    rw [← Hom.mul_def, ← hu, one_mul]
  refine ⟨frame, ⟨{
    charts := D.charts
    manifold := D.manifold
    incl_injective := ?_
    incl_over := fun _ _ ↦ rfl
    identityChart := D.chart
    zero_mem := D.zero_mem
    chart_zero := ?_
    chart_over := D.chart_over
    chart_analytic := D.chart_analytic
    chart_symm_analytic := D.chart_symm_analytic
    fibre_continuous := ?_
    vertical_normalization := fun b ↦ normalizeVertical (L b) (hL b)
    localLaw := D.binary μ[A.total]
    localLaw_analytic := D.binary_analytic μ[A.total] hm
    localLaw_eq := ?_
    powers := fun n x ↦ ofSection q x.1.1 (toSection x ≫ (𝟙 A.total) ^ n)
    powers_eq := ?_
    powers_analytic := fun n ↦ D.endomorphism_analytic ((𝟙 A.total) ^ n) }⟩⟩
  · intro b x y h
    apply Additive.toMul.injective
    apply (b1_fiber_complexPoints_group A (q b)).injective
    apply section_inj q b
    simpa only [ofSection_fibre] using h
  · intro b
    rw [D.chart_zero]
    have h := (b1_fiber_complexPoints_group A (q b)).map_one
    exact (congrArg (ofSection q b) h.symm).trans (ofSection_fibre A q b 1)
  · intro b
    let Y := (b1_complexFiber A (q b)).total
    let _ : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
    let _ : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
      (complexSelfProductIntegral_of_isIntegral Y)
    exact ((fibrePoint_continuous A q b).comp (continuous_toMul.comp
      (continuous_complexExponential Y (fibreDimension A (q b))))).comp (L b).symm.continuous
  · intro b
    filter_upwards [D.binary_eq μ[A.total] hm b] with p hp
    obtain ⟨hl, hr, hs, x, y, hx, hy, hxy⟩ := hp
    let m := b1_fiber_complexPoints_group A (q p.1)
    have hx' : m (m.symm x) = x := m.apply_symm_apply x
    have hy' : m (m.symm y) = y := m.apply_symm_apply y
    refine ⟨hl, hr, hs, Additive.ofMul (m.symm x), Additive.ofMul (m.symm y), ?_, ?_, ?_⟩
    · exact hx.trans ((congrArg (ofSection q p.1) hx'.symm).trans (ofSection_fibre A q p.1 _))
    · exact hy.trans ((congrArg (ofSection q p.1) hy'.symm).trans (ofSection_fibre A q p.1 _))
    · rw [← Hom.mul_def, ← hx', ← hy', ← map_mul] at hxy
      exact hxy.trans (ofSection_fibre A q p.1 _)
  · intro n b x
    have h : toSection (pointInPullback A q b x.toMul) = b1_fiber_complexPoints_group A (q b) x.toMul :=
      Over.OverMorphism.ext rfl
    change ofSection q b (toSection (pointInPullback A q b x.toMul) ≫ (𝟙 A.total) ^ n) = _
    rw [h, section_powers]
    exact ofSection_fibre A q b _

#print axioms normalizedLieCharts_of_sectionCharts_smooth

end HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts
