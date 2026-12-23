module

public import HodgeLean.Foundations.Library.Families.RelativeTorusKernelChartPullbackDefs
public import Mathlib.Topology.Homotopy.Contractible
import HodgeLean.Foundations.Library.Families.RelativeTorusLieAtlasProofs
import HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts
import HodgeLean.Foundations.Library.Families.RelativeTorusLocalization
import HodgeLean.Foundations.Library.Families.RelativeExponentialContinuation
import HodgeLean.Foundations.Library.Families.RelativeTorusKernelBasis
import HodgeLean.Foundations.Program.TorusAlgebraizationB56Period
import Mathlib.Topology.LocallyConstant.Basic

/-! # Proofs for charts of pulled-back exponential kernels
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Manifold Set TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj ContDiff MonoidalCategory Topology

namespace HodgeLean.Foundations.Library.Families

open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open RelativeTorusExponential (PullbackPoints fibreLattice pointInPullback)
open RelativeTorusGluedProduct (KernelChart)
open RelativeTorusKernelChartPullback (complexPointExponential complexPointKernel)
open RelativeTorusLieCharts (AnalyticLieCharts HasExponentialChart fibreExpHom)

namespace RelativeTorusGluedProduct.KernelChart

theorem comap_aux
    {B B' T T' I : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace T] [TopologicalSpace T'] [Fintype I]
    {V G : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)]
    {pr : T → B} {pr' : T' → B'} (q : C(B', B))
    {incl : ∀ b, G b ≃ₜ pr ⁻¹' {b}} (incl' : ∀ b, G (q b) ≃ₜ pr' ⁻¹' {b})
    (j : T' → B' × T) (hj : Topology.IsEmbedding j)
    (hj_incl : ∀ b x, j (incl' b x : T') = (b, (incl (q b) x : T)))
    {exp : ∀ b, V b →+ G b} {K : ∀ b, Submodule ℤ (V b)}
    {U : Opens B} (D : KernelChart («ι» := I) incl exp K U) :
    ∃ D' : KernelChart («ι» := I) incl' (fun b ↦ exp (q b)) (fun b ↦ K (q b))
      (Opens.comap q U),
      (∀ b, D'.integral b = D.integral ⟨q b, b.property⟩) ∧
      ∀ b, D'.real b = D.real ⟨q b, b.property⟩ := by
  let toOriginal : Opens.comap q U → U := fun b ↦ ⟨q b, b.property⟩
  have hToOriginal : Continuous toOriginal :=
    ((map_continuous q).comp continuous_subtype_val).subtype_mk (fun b ↦ b.property)
  refine ⟨{
    integral := fun b ↦ D.integral (toOriginal b)
    real := fun b ↦ D.real (toOriginal b)
    agree := fun b i ↦ D.agree (toOriginal b) i
    continuous_exp := ?_ }, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply hj.continuous_iff.mpr
  have hBase : Continuous (fun p : Opens.comap q U × (I → ℝ) ↦ (p.1 : B')) :=
    continuous_subtype_val.comp continuous_fst
  change Continuous (fun p : Opens.comap q U × (I → ℝ) ↦
    j (incl' p.1 (exp (q p.1) ((D.real (toOriginal p.1)).equivFun.symm p.2)) : T'))
  simp only [hj_incl]
  exact hBase.prodMk (D.continuous_exp.comp
    ((hToOriginal.comp continuous_fst).prodMk continuous_snd))

end RelativeTorusGluedProduct.KernelChart

private theorem exists_smoothExponentialMap {Y X : Over (Spec ↧ℂ)} (e d : ℕ)
    [GrpObj Y] [IsCommMonObj Y] [SmoothOfRelativeDimension e Y.hom]
    [GrpObj X] [IsCommMonObj X] [SmoothOfRelativeDimension d X.hom]
    (f : Y ⟶ X) [IsMonHom f] :
    ∃ D : (Fin e → ℂ) →L[ℝ] (Fin d → ℂ), ∀ v,
      (complexExponential X d (D v)).toMul = Point.map f (complexExponential Y e v).toMul := by
  have hf1 : Point.map f (1 : ComplexPoint Y) = 1 := MonObj.one_comp f
  let g : (Fin e → ℂ) →+ Additive (ComplexPoint X) :=
    { toFun := fun v ↦ Additive.ofMul (Point.map f (complexExponential Y e v).toMul)
      map_zero' := by
        rw [complexExponential_zero, toMul_zero, hf1]
        rfl
      map_add' := fun v w ↦ by
        have hm : complexExponential Y e (v + w) =
            complexExponential Y e v + complexExponential Y e w :=
          (complexExponentialHom Y e).map_add v w
        rw [hm, toMul_add]
        exact MonObj.mul_comp _ _ f }
  have hg : Continuous g := continuous_ofMul.comp ((Point.continuous_map f).comp
    (continuous_toMul.comp (continuous_complexExponential Y e)))
  let G (v : Fin e → ℂ) := identityChart X d (g v).toMul
  have hG : AnalyticAt ℂ G 0 := by
    let c := localChart Y e 1 1
    let c' := localChart X d 1 1
    have hc : c ∈ (localChart Y e 1).target :=
      (localChart Y e 1).map_source (mem_localChart_source Y e 1)
    have hH := analyticAt_localChart_symm_map Y X f e d 1 hc (by
      rw [(localChart Y e 1).left_inv (mem_localChart_source Y e 1)]
      exact mem_localChart_source X d _)
    rw [hf1] at hH
    have hE := spec_analyticAt_complexExponential_chart Y e
    have hE0 : identityChart Y e (complexExponential Y e 0).toMul + c = c := by
      rw [complexExponential_zero, toMul_zero, identityChart_one, zero_add]
    have hcomp := (hH.comp_of_eq (hE.add (analyticAt_const (v := c))) hE0).sub
      (analyticAt_const (v := c'))
    apply hcomp.congr
    have hmem := b56_eventually_mem_identityChart_source (d := e)
      (k := fun v ↦ (complexExponential Y e v).toMul)
      (continuous_toMul.comp (continuous_complexExponential Y e)).continuousAt
      (by rw [complexExponential_zero, toMul_zero])
    filter_upwards [hmem] with v hv
    change localChart X d 1 (Point.map f ((localChart Y e 1).symm
      (localChart Y e 1 (complexExponential Y e v).toMul - c + c))) - c' =
        localChart X d 1 (Point.map f (complexExponential Y e v).toMul) - c'
    rw [sub_add_cancel, (localChart Y e 1).left_inv hv]
  let D := (fderiv ℂ G 0).restrictScalars ℝ
  have hD : HasFDerivAt G D 0 := hG.differentiableAt.hasFDerivAt.restrictScalars ℝ
  exact ⟨D, fun v ↦ (congrArg Additive.toMul
    (b56_eq_complexExponential_of_hasFDerivAt g hg.continuousAt D hD v)).symm⟩

private theorem smoothExponentialMap_leftInverse {Y X : Over (Spec ↧ℂ)} (e d : ℕ)
    [GrpObj Y] [IsCommMonObj Y] [SmoothOfRelativeDimension e Y.hom]
    [GrpObj X] [IsCommMonObj X] [SmoothOfRelativeDimension d X.hom]
    (i : Y ≅ X) (D : (Fin e → ℂ) →L[ℝ] (Fin d → ℂ))
    (E : (Fin d → ℂ) →L[ℝ] (Fin e → ℂ))
    (hD : ∀ v, (complexExponential X d (D v)).toMul = Point.map i.hom
      (complexExponential Y e v).toMul)
    (hE : ∀ v, (complexExponential Y e (E v)).toMul = Point.map i.inv
      (complexExponential X d v).toMul) : Function.LeftInverse E D := by
  have heq (v : Fin e → ℂ) : (complexExponential Y e (E (D v))).toMul =
      (complexExponential Y e v).toMul := by
    rw [hE, hD, ← Point.map_comp_apply, i.hom_inv_id, Point.map_id]
  have hexp : HasFDerivAt (fun v ↦ identityChart Y e (complexExponential Y e v).toMul)
      (ContinuousLinearMap.id ℝ (Fin e → ℂ)) ((E.comp D) 0) := by
    rw [map_zero]
    exact hasFDerivAt_complexExponential_chart Y e
  have h := hexp.comp 0 (E.comp D).hasFDerivAt
  have h' : HasFDerivAt (fun v ↦ identityChart Y e (complexExponential Y e v).toMul)
      (E.comp D) 0 := by
    simpa only [map_zero, ContinuousLinearMap.id_comp, Function.comp_def,
      ContinuousLinearMap.comp_apply, heq] using h
  have hcomp := h'.unique (hasFDerivAt_complexExponential_chart Y e)
  exact fun v ↦ DFunLike.congr_fun hcomp v

private theorem exists_smoothExponentialEquiv {Y X : Over (Spec ↧ℂ)} (e d : ℕ)
    [GrpObj Y] [IsCommMonObj Y] [SmoothOfRelativeDimension e Y.hom]
    [GrpObj X] [IsCommMonObj X] [SmoothOfRelativeDimension d X.hom]
    (i : Y ≅ X) [IsMonHom i.hom] :
    ∃ D : (Fin e → ℂ) ≃ₗ[ℝ] (Fin d → ℂ), ∀ v,
      (complexExponential X d (D v)).toMul = Point.map i.hom (complexExponential Y e v).toMul := by
  obtain ⟨D, hD⟩ := exists_smoothExponentialMap e d i.hom
  obtain ⟨E, hE⟩ := exists_smoothExponentialMap d e i.inv
  have hl := smoothExponentialMap_leftInverse e d i D E hD hE
  have hr := smoothExponentialMap_leftInverse d e i.symm E D hE hD
  exact ⟨{ D.toLinearMap with invFun := E, left_inv := hl, right_inv := hr }, hD⟩

private theorem exists_fibreExponentialEquiv
    {M' M : Over (Spec ↧ℂ)} (A' : RelativeAbelianScheme M'.left)
    (A : RelativeAbelianScheme M.left) (b : ComplexPoint M') (z : ComplexPoint M)
    (i : (b1_complexFiber A' b).total ≅ (b1_complexFiber A z).total) (hi : IsMonHom i.hom) :
    ∃ D : (Fin (fibreDimension A' b) → ℂ) ≃ₗ[ℝ] (Fin (fibreDimension A z) → ℂ), ∀ v,
      (complexPointExponential A z (D v)).toMul =
        Point.map i.hom (complexPointExponential A' b v).toMul := by
  let Y := (b1_complexFiber A' b).total
  let X := (b1_complexFiber A z).total
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A' b.left
  letI : IsIntegral X.left := b1_baseChange_isIntegral_of_field A z.left
  letI : SmoothOfRelativeDimension (fibreDimension A' b) Y.hom := inferInstance
  letI : SmoothOfRelativeDimension (fibreDimension A z) X.hom := inferInstance
  letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
    (complexSelfProductIntegral_of_isIntegral Y)
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  letI : IsMonHom i.hom := hi
  exact exists_smoothExponentialEquiv (fibreDimension A' b) (fibreDimension A z) i

private theorem exists_continuedKernelFrame {E B T I : Type} {r : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace B] [ChartedSpace E B]
    [TopologicalSpace T] [T2Space T] [Fintype I]
    {G : B → Type} [∀ b, AddGroup (G b)]
    {exp : ∀ b, (Fin r → ℂ) →+ G b} {incl : ∀ b, G b → T} {base : T → B}
    (C : AnalyticLieCharts E (Fin r → ℂ) exp incl base) (hchart : HasExponentialChart C)
    (c : B) (β : Module.Basis I ℤ (exp c).ker.toIntSubmodule)
    (βR : Module.Basis I ℝ (Fin r → ℂ)) (hβ : ∀ i, βR i = (β i : Fin r → ℂ)) :
    ∃ (W : Set B) (_ : IsOpen W) (_ : c ∈ W)
        (βZ' : ∀ b : W, Module.Basis I ℤ (exp b.1).ker.toIntSubmodule)
        (βR' : W → Module.Basis I ℝ (Fin r → ℂ)),
      (∀ b i, βR' b i = (βZ' b i : Fin r → ℂ)) ∧
      Continuous (fun p : W × (I → ℝ) ↦ incl p.1.1 (exp p.1.1 ((βR' p.1).equivFun.symm p.2))) := by
  letI := C.charts
  obtain ⟨e, hzero, hexp, he, hlog⟩ := hchart
  have hbase (p : B × (Fin r → ℂ)) (hp : p ∈ e.source) (b : B) (x : G b)
      (hx : e p = incl b x) : p.1 = b := by
    rw [hexp p hp] at hx
    simpa only [C.incl_over] using congrArg base hx
  obtain ⟨htotal, hsections⟩ := RelativeExponentialContinuation.analytic_exp_and_kernel_sections
    exp incl C.incl_injective C.powers C.powers_eq C.powers_analytic
    e hzero hexp hbase he hlog
  let K (b : B) := (exp b).ker.toIntSubmodule
  have hclosed : IsClosed {p : B × (Fin r → ℂ) | p.2 ∈ K p.1} := by
    have hzeroMap : Continuous (fun p : B × (Fin r → ℂ) ↦ incl p.1 (exp p.1 0)) :=
      htotal.continuous.comp (continuous_fst.prodMk continuous_const)
    have h := isClosed_eq htotal.continuous hzeroMap
    convert h using 1
    ext p
    change (exp p.1 p.2 = 0) ↔ incl p.1 (exp p.1 p.2) = incl p.1 (exp p.1 0)
    rw [map_zero]
    exact (C.incl_injective p.1).eq_iff.symm
  have hisolated : ∀ᶠ p : B × (Fin r → ℂ) in 𝓝 (c, 0), p.2 ∈ K p.1 → p.2 = 0 := by
    filter_upwards [e.open_source.mem_nhds (hzero c)] with p hp hv
    have hh : e p = e (p.1, 0) := by
      change exp p.1 p.2 = 0 at hv
      rw [hexp p hp, hexp (p.1, 0) (hzero p.1), hv, map_zero]
    exact congrArg Prod.snd (e.injOn hp (hzero p.1) hh)
  have hextend (i : I) : ∃ (W : Set B) (s : B → (Fin r → ℂ)), IsOpen W ∧ c ∈ W ∧
      ContinuousOn s W ∧ s c = (β i : Fin r → ℂ) ∧ ∀ b ∈ W, s b ∈ K b := by
    obtain ⟨W, s, hW, hc, hs, hsc, hker⟩ := hsections c (β i : Fin r → ℂ) (β i).2
    exact ⟨W, s, hW, hc, hs.continuousOn, hsc, hker⟩
  obtain ⟨W, hW, hc, βZ', βR', hcont, _, hagree⟩ :=
    exists_fibrewiseKernelBasis K β βR hβ hclosed hisolated hextend
  have hcoord : Continuous (fun p : W × (I → ℝ) ↦ (βR' p.1).equivFun.symm p.2) := by
    simp only [Module.Basis.equivFun_symm_apply, hagree]
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).smul ((hcont i).comp continuous_fst)
  exact ⟨W, hW, hc, βZ', βR', hagree,
    htotal.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk hcoord)⟩

private theorem exists_affineExponentialChart
    (M : Over (Spec ↧ℂ)) (n r : ℕ) [IsAffine M.left] [SmoothOfRelativeDimension n M.hom]
    (A : RelativeAbelianScheme M.left) [SmoothOfRelativeDimension r A.total.hom]
    (σ : ComplexPoint M) :
    ∃ (U : Opens (ComplexPoint M)) (_ : σ ∈ U)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A b.1) → ℂ))
      (C : AnalyticLieCharts (Fin n → ℂ) (Fin r → ℂ) (B := U)
        (fun b ↦ (complexPointExponential (M := M) A b.1).comp (frame b).toLinearMap.toAddMonoidHom)
        (fun b x ↦ pointInPullback (M := M) A (fun t : U ↦ t.1) b x.toMul) (fun x ↦ x.1.1)),
      HasExponentialChart C := by
  letI : Smooth M.hom := SmoothOfRelativeDimension.smooth n M.hom
  letI : T2Space (ComplexPoint M) := f4_t2Space M
  letI : SecondCountableTopology (ComplexPoint M) := f4_secondCountable M
  letI : IsProper A.total.hom := A.proper
  have hid : an_IsHom (an_manifoldSpace (Fin n → ℂ) (ComplexPoint M))
      (f4_analytification M) id :=
    AnalytificationAn3.manifoldToF4_isHom M n (f4_covers M)
      (f4_t2Space M) (f4_secondCountable M) (f4_atlas_isAnalytic M (f4_covers M))
  obtain ⟨U, hU, ⟨D⟩⟩ := SmoothPullbackCharts.smoothPullback_sectionCharts
    M A.total η[A.total] id hid σ ⊤ r (Set.mem_univ σ.underlying)
    (inferInstance : SmoothOfRelativeDimension r (pullback.snd A.total.hom (⊤ : M.left.Opens).ι))
  obtain ⟨frame, ⟨C⟩⟩ := RelativeTorusLieCharts.normalizedLieCharts_of_sectionCharts_smooth
    A (fun b : U ↦ b.1) D
  exact ⟨U, hU, frame, C, RelativeTorusLieCharts.analyticLieCharts_hasExponentialChart C⟩

private noncomputable def restrictKernelEquiv
    {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {K : Submodule ℤ V} {K' : Submodule ℤ V'} (F : V ≃ₗ[ℝ] V')
    (hF : ∀ v, v ∈ K ↔ F v ∈ K') : K ≃ₗ[ℤ] K' :=
  (F.restrictScalars ℤ).ofSubmodules K K' (by
    ext w
    change (∃ v ∈ K, F v = w) ↔ w ∈ K'
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hF v).1 hv
    · intro hw
      exact ⟨F.symm w, (hF _).2 (by simpa only [LinearEquiv.apply_symm_apply] using hw),
        F.apply_symm_apply w⟩)

private theorem fibreExponential_mem_ker_iff
    {M' M : Over (Spec ↧ℂ)} (A' : RelativeAbelianScheme M'.left)
    (A : RelativeAbelianScheme M.left) (b : ComplexPoint M') (z : ComplexPoint M)
    {r : ℕ} (exp : (Fin r → ℂ) →+ Additive (ComplexPoint (b1_complexFiber A' b).total))
    (F : (Fin r → ℂ) ≃ₗ[ℝ] (Fin (fibreDimension A z) → ℂ))
    (iso : (b1_complexFiber A' b).total ≅ (b1_complexFiber A z).total)
    (hExp : ∀ v, (complexPointExponential A z (F v)).toMul = Point.map iso.hom (exp v).toMul)
    (v : Fin r → ℂ) :
    v ∈ exp.ker.toIntSubmodule ↔ F v ∈ complexPointKernel A z := by
  have hOne : Point.map iso.hom 1 = 1 := by
    simpa only [map_zero, toMul_zero] using (hExp 0).symm
  change (exp v).toMul = 1 ↔ (complexPointExponential A z (F v)).toMul = 1
  calc
    (exp v).toMul = 1 ↔ Point.map iso.hom (exp v).toMul = Point.map iso.hom 1 :=
      (Point.isoMapHomeomorph iso).injective.eq_iff.symm
    _ ↔ (complexPointExponential A z (F v)).toMul = 1 := by rw [hExp, hOne]

private theorem exists_complexPointKernelBases
    {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (z : ComplexPoint M)
    (hP : IsProjective (b1_complexFiber A z).total.hom) {I : Type}
    (idx : Fin (2 * fibreDimension A z) ≃ I) :
    ∃ (βZ : Module.Basis I ℤ (complexPointKernel A z))
      (βR : Module.Basis I ℝ (Fin (fibreDimension A z) → ℂ)),
      ∀ i, βR i = (βZ i : Fin (fibreDimension A z) → ℂ) := by
  let Y := (b1_complexFiber A z).total
  letI : IsProjective Y.hom := hP
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A z.left
  letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral Y
    (complexSelfProductIntegral_of_isIntegral Y)
  letI : DiscreteTopology (complexPointKernel A z) :=
    discrete_complexExponentialLattice Y (fibreDimension A z)
  letI : IsZLattice ℝ (complexPointKernel A z) :=
    isZLattice_complexExponentialLattice Y (fibreDimension A z)
  let β : Module.Basis I ℤ (complexPointKernel A z) := (abelianLatticeBasis Y).reindex idx
  exact ⟨β, β.ofZLatticeBasis ℝ (complexPointKernel A z), β.ofZLatticeBasis_apply ℝ _⟩

private theorem exists_kernelChart_of_continuedFrame
    {B B' T T' V' I : Type} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace T] [TopologicalSpace T'] [AddCommGroup V'] [Module ℝ V'] [Fintype I]
    {V G : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)]
    {pr : T → B} {incl : ∀ b, G b ≃ₜ pr ⁻¹' {b}}
    {exp : ∀ b, V b →+ G b} {K : ∀ b, Submodule ℤ (V b)}
    (j : B' → B) (hj : Topology.IsOpenEmbedding j) (c : B')
    (K' : B' → Submodule ℤ V') (F : ∀ b, V' ≃ₗ[ℝ] V (j b))
    (hF : ∀ b v, v ∈ K' b ↔ F b v ∈ K (j b))
    (total : B' → V' → T') (proj : T' → T) (hproj : Continuous proj)
    (hexp : ∀ b v, (incl (j b) (exp (j b) (F b v)) : T) = proj (total b v))
    (W : Set B') (hW : IsOpen W) (hc : c ∈ W)
    (γZ : ∀ b : W, Module.Basis I ℤ (K' b.1))
    (γR : W → Module.Basis I ℝ V')
    (hagree : ∀ b i, γR b i = (γZ b i : V'))
    (hcont : Continuous (fun p : W × (I → ℝ) ↦ total p.1.1 ((γR p.1).equivFun.symm p.2))) :
    ∃ U : Opens B, j c ∈ U ∧ Nonempty (KernelChart («ι» := I) incl exp K U) := by
  let jW (b : W) := j b.1
  have hjW : Topology.IsOpenEmbedding jW := hj.comp hW.isOpenEmbedding_subtypeVal
  let U : Opens B := ⟨Set.range jW, hjW.isOpen_range⟩
  let φ : W ≃ₜ U := hjW.isEmbedding.toHomeomorph
  have hφ (b : U) : j (φ.symm b).1 = b.1 := congrArg Subtype.val (φ.apply_symm_apply b)
  let IZ (b : W) := (γZ b).map (restrictKernelEquiv (F b.1) (hF b.1))
  let IR (b : W) := (γR b).map (F b.1)
  have hIR (b : W) (i : I) : IR b i = (IZ b i : V (j b.1)) := by
    simp only [IR, IZ, Module.Basis.map_apply, hagree b]
    rfl
  have transfer (b : W) (z : B) (hz : j b.1 = z) (i : I) :
      (hz ▸ IR b : Module.Basis I ℝ (V z)) i =
        ((hz ▸ IZ b : Module.Basis I ℤ (K z)) i : V z) := by
    cases hz
    exact hIR b i
  refine ⟨U, ⟨⟨c, hc⟩, rfl⟩, ⟨{
    integral := fun b ↦ hφ b ▸ IZ (φ.symm b)
    real := fun b ↦ hφ b ▸ IR (φ.symm b)
    agree := fun b i ↦ transfer (φ.symm b) b.1 (hφ b) i
    continuous_exp := ?_ }⟩⟩
  have hcoord (b : W) (s : I → ℝ) :
      (IR b).equivFun.symm s = F b.1 ((γR b).equivFun.symm s) := by
    simp only [IR, Module.Basis.equivFun_symm_apply, map_sum, map_smul, Module.Basis.map_apply]
  have hvalue (b : W) (z : B) (hz : j b.1 = z) (s : I → ℝ) :
      (incl z (exp z ((hz ▸ IR b : Module.Basis I ℝ (V z)).equivFun.symm s)) : T) =
        proj (total b.1 ((γR b).equivFun.symm s)) := by
    cases hz
    rw [hcoord]
    exact hexp b.1 _
  exact (hproj.comp (hcont.comp ((φ.symm.continuous.comp continuous_fst).prodMk
    continuous_snd))).congr (fun p ↦ (hvalue (φ.symm p.1) p.1.1 (hφ p.1) p.2).symm)

set_option maxHeartbeats 400000 in
private theorem exists_kernelChart_from_affineModel
    {M' M : Over (Spec ↧ℂ)} (A' : RelativeAbelianScheme M'.left)
    (A : RelativeAbelianScheme M.left) {n r : ℕ}
    {U : Opens (ComplexPoint M')} [ChartedSpace (Fin n → ℂ) U]
    [T2Space (PullbackPoints M' A' (fun b : U ↦ b.1))]
    (c : U) (j : U → ComplexPoint M) (hj : Topology.IsOpenEmbedding j)
    (σ₀ : ComplexPoint M) (hc : j c = σ₀)
    (hP₀ : IsProjective (b1_complexFiber A σ₀).total.hom)
    (incl : ∀ σ, Additive (ComplexPoint (b1_complexFiber A σ).total) ≃ₜ
      Point.map (relTorus_totalProj M A) ⁻¹' {σ})
    (proj : PullbackPoints M' A' (fun b : U ↦ b.1) → ComplexPoint (Over.mk (A.total.hom ≫ M.hom)))
    (hproj : Continuous proj)
    (iso : ∀ b : U, (b1_complexFiber A' b.1).total ≅ (b1_complexFiber A (j b)).total)
    (hiso : ∀ b, IsMonHom (iso b).hom)
    (hproject : ∀ b x, proj (pointInPullback A' (fun t : U ↦ t.1) b x) =
      (incl (j b) (Additive.ofMul (Point.map (iso b).hom x)) : ComplexPoint _))
    (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A' b.1) → ℂ))
    (C : AnalyticLieCharts (Fin n → ℂ) (Fin r → ℂ) (B := U)
      (fun b ↦ (complexPointExponential (M := M') A' b.1).comp (frame b).toLinearMap.toAddMonoidHom)
      (fun b x ↦ pointInPullback (M := M') A' (fun t : U ↦ t.1) b x.toMul) (fun x ↦ x.1.1))
    (hchart : HasExponentialChart C) :
    ∃ O : Opens (ComplexPoint M), σ₀ ∈ O ∧
      Nonempty (KernelChart («ι» := Fin (2 * fibreDimension A σ₀)) incl
        (complexPointExponential A) (complexPointKernel A) O) := by
  classical
  choose D hD using fun b : U ↦
    exists_fibreExponentialEquiv (M' := M') (M := M) A' A b.1 (j b) (iso b) (hiso b)
  let exp (b : U) := (complexPointExponential (M := M') A' b.1).comp
    (frame b).toLinearMap.toAddMonoidHom
  let F (b : U) := ((frame b).restrictScalars ℝ).trans (D b)
  have hExp (b : U) (v : Fin r → ℂ) :
      (complexPointExponential A (j b) (F b v)).toMul =
        Point.map (iso b).hom (exp b v).toMul := hD b (frame b v)
  have hk (b : U) (v : Fin r → ℂ) : v ∈ (exp b).ker.toIntSubmodule ↔
      F b v ∈ complexPointKernel A (j b) :=
    fibreExponential_mem_ker_iff (M' := M') (M := M) A' A b.1 (j b) (exp b) (F b) (iso b) (hExp b) v
  let L := restrictKernelEquiv (F c) (hk c)
  let idx := finCongr (congrArg (fun z ↦ 2 * fibreDimension A z) hc)
  have hPc : IsProjective (b1_complexFiber A (j c)).total.hom := hc.symm ▸ hP₀
  obtain ⟨β, βR, hβ⟩ := exists_complexPointKernelBases (M := M) A (j c) hPc idx
  let αZ := β.map L.symm
  let αR := βR.map (F c).symm
  have hα (i : Fin (2 * fibreDimension A σ₀)) : αR i = (αZ i : Fin r → ℂ) := by
    simp only [αR, αZ, Module.Basis.map_apply, hβ]
    rfl
  obtain ⟨W, hW, hcW, γZ, γR, hagree, hcont⟩ :=
    exists_continuedKernelFrame (exp := exp) C hchart c αZ αR hα
  have hexp (b : U) (v : Fin r → ℂ) :
      (incl (j b) (complexPointExponential A (j b) (F b v)) : ComplexPoint _) =
        proj (pointInPullback A' (fun t : U ↦ t.1) b (exp b v).toMul) := by
    simpa only [← hExp b v, ofMul_toMul] using (hproject b (exp b v).toMul).symm
  obtain ⟨O, hcO, hO⟩ :=
    exists_kernelChart_of_continuedFrame (incl := incl) (exp := complexPointExponential A)
      (K := complexPointKernel A) j hj c (fun b ↦ (exp b).ker.toIntSubmodule) F hk
      (fun b v ↦ pointInPullback A' (fun t : U ↦ t.1) b (exp b v).toMul)
      proj hproj hexp W hW hcW γZ γR hagree hcont
  exact ⟨O, hc ▸ hcO, hO⟩

private theorem map_fibreIncl_of_projection
    {M' M : Over (Spec ↧ℂ)} (A' : RelativeAbelianScheme M'.left)
    (A : RelativeAbelianScheme M.left) (b : ComplexPoint M') (z : ComplexPoint M)
    (iso : (b1_complexFiber A' b).total ≅ (b1_complexFiber A z).total)
    (proj : Over.mk (A'.total.hom ≫ M'.hom) ⟶ Over.mk (A.total.hom ≫ M.hom))
    (hproj : iso.hom.left ≫ pullback.fst A.total.hom z.left =
      pullback.fst A'.total.hom b.left ≫ proj.left)
    (x : ComplexPoint (b1_complexFiber A' b).total) :
    Point.map proj (relTorus_fibreIncl M' A' b x) =
      relTorus_fibreIncl M A z (Point.map iso.hom x) := by
  let p : (b1_complexFiber A' b).total.left ⟶ A'.total.left := pullback.fst A'.total.hom b.left
  let q : (b1_complexFiber A z).total.left ⟶ A.total.left := pullback.fst A.total.hom z.left
  have hpq : iso.hom.left ≫ q = p ≫ proj.left := hproj
  apply Over.OverMorphism.ext
  change (x.left ≫ p) ≫ proj.left = (x.left ≫ iso.hom.left) ≫ q
  calc
    _ = x.left ≫ (p ≫ proj.left) := Category.assoc _ _ _
    _ = x.left ≫ (iso.hom.left ≫ q) := congrArg (x.left ≫ ·) hpq.symm
    _ = _ := (Category.assoc _ _ _).symm

set_option maxHeartbeats 400000 in
private theorem exists_baseChangeProjection
    {M' M : Over (Spec ↧ℂ)} (g : M' ⟶ M) (A : RelativeAbelianScheme M.left) :
    let A' := b1_baseChange A g.left
    ∃ proj : Over.mk (A'.total.hom ≫ M'.hom) ⟶ Over.mk (A.total.hom ≫ M.hom),
      ∀ b : ComplexPoint M', let z := Point.map g b
        ∃ iso : (b1_complexFiber (S := M') A' b).total ≅ (b1_complexFiber (S := M) A z).total,
          IsMonHom iso.hom ∧ ∀ x : ComplexPoint (b1_complexFiber (S := M') A' b).total,
            Point.map proj (relTorus_fibreIncl M' A' b x) =
              relTorus_fibreIncl M A z (Point.map iso.hom x) := by
  let A' := b1_baseChange A g.left
  let proj : Over.mk (A'.total.hom ≫ M'.hom) ⟶ Over.mk (A.total.hom ≫ M.hom) :=
    Over.homMk (pullback.fst A.total.hom g.left) (by
      change pullback.fst A.total.hom g.left ≫ (A.total.hom ≫ M.hom) =
        pullback.snd A.total.hom g.left ≫ M'.hom
      rw [← Over.w g, ← Category.assoc, ← Category.assoc, pullback.condition])
  refine ⟨proj, fun b ↦ ?_⟩
  let z := Point.map g b
  obtain ⟨iso, hiso, hproj⟩ :=
    b1_baseChange_comp_iso_of_eq (S := M.left) (T := M'.left) (U := Spec ↧ℂ) A g.left b.left z.left rfl
  exact ⟨iso, hiso, map_fibreIncl_of_projection (M' := M') (M := M) A' A b z iso proj hproj⟩

#print axioms exists_fibreExponentialEquiv
#print axioms exists_continuedKernelFrame
#print axioms exists_affineExponentialChart

set_option maxHeartbeats 400000 in
theorem relTorus_exists_kernelCharts_complexPoints_aux
    (M : Over (Spec ↧ℂ)) [Smooth M.hom] (A : RelativeAbelianScheme M.left)
    (σ₀ : ComplexPoint M)
    (hP₀ : IsProjective (b1_complexFiber A σ₀).total.hom)
    (incl : ∀ σ, Additive (ComplexPoint (b1_complexFiber A σ).total) ≃ₜ
      Point.map (relTorus_totalProj M A) ⁻¹' {σ})
    (hincl : ∀ σ x, (incl σ x : ComplexPoint (Over.mk (A.total.hom ≫ M.hom))) =
      relTorus_fibreIncl M A σ x) :
    ∃ U : Opens (ComplexPoint M), σ₀ ∈ U ∧
      Nonempty (KernelChart («ι» := Fin (2 * fibreDimension A σ₀)) incl
        (complexPointExponential A) (complexPointKernel A) U) := by
  obtain ⟨W, r, hW, hr⟩ := RelativeDimensionLocus.relTorus_exists_open_relDim M A σ₀
  obtain ⟨V, n, hV, hVW, hσ₀, hn⟩ := RelativeTorusLocalization.exists_affineOpen_relDim M W σ₀ hW
  let M' := ComplexPoint.openScheme M V
  let g : M' ⟶ M := openInclusion M V
  let A' := b1_baseChange A g.left
  letI : IsAffine M'.left := hV
  letI : SmoothOfRelativeDimension n M'.hom := hn
  letI : SmoothOfRelativeDimension r A'.total.hom := hr V hVW
  let σ := ComplexPoint.asOpenPoint M V σ₀ hσ₀
  obtain ⟨U, hU, frame, C, hchart⟩ := exists_affineExponentialChart M' n r A' σ
  let j (b : U) : ComplexPoint M := Point.map g b.1
  have hj : Topology.IsOpenEmbedding j :=
    (isOpenEmbedding_map_open M V).comp U.isOpen.isOpenEmbedding_subtypeVal
  let c : U := ⟨σ, hU⟩
  have hc : j c = σ₀ := by
    apply Over.OverMorphism.ext
    exact liftToOpen_fac M V σ₀ hσ₀
  obtain ⟨proj, hbaseChange⟩ := exists_baseChangeProjection (M' := M') (M := M) g A
  choose iso hiso hproj using fun b : U ↦ hbaseChange b.1
  let project (x : PullbackPoints M' A' (fun b : U ↦ b.1)) := Point.map proj x.1.2
  have hproject : Continuous project :=
    (Point.continuous_map proj).comp (continuous_snd.comp continuous_subtype_val)
  have hmap (b : U) (x : ComplexPoint (b1_complexFiber (S := M') A' b.1).total) :
      project (pointInPullback A' (fun t : U ↦ t.1) b x) =
        (incl (j b) (Additive.ofMul (Point.map (iso b).hom x)) : ComplexPoint _) := by
    rw [hincl]
    exact hproj b x
  letI : IsProper A'.total.hom := A'.proper
  letI : Smooth M'.hom := SmoothOfRelativeDimension.smooth n M'.hom
  letI : T2Space (ComplexPoint M') := f4_t2Space M'
  let total := Over.mk (A'.total.hom ≫ M'.hom)
  letI : LocallyOfFiniteType total.hom := inferInstanceAs (LocallyOfFiniteType (A'.total.hom ≫ M'.hom))
  letI : IsSeparated total.hom := inferInstanceAs (IsSeparated (A'.total.hom ≫ M'.hom))
  letI : T2Space (ComplexPoint total) := f4_t2Space total
  exact exists_kernelChart_from_affineModel (M' := M') (M := M) A' A c j hj σ₀ hc hP₀
    incl project hproject iso hiso hmap frame C hchart

theorem relTorus_exists_continuousPullbackKernelCharts_aux
    (M : Over (Spec ↧ℂ)) [Smooth M.hom] (A : RelativeAbelianScheme M.left)
    {B : Type} [TopologicalSpace B] [ContractibleSpace B]
    (q : B → ComplexPoint M) (hq : Continuous q) (b₀ : B)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (incl : ∀ b, Additive (ComplexPoint (b1_complexFiber A (q b)).total) ≃ₜ
      (fun z : PullbackPoints M A q ↦ z.1.1) ⁻¹' {b})
    (hincl : ∀ b x, (incl b x : PullbackPoints M A q) = pointInPullback A q b x) :
    ∃ U : B → Opens B, (∀ b, b ∈ U b) ∧
      Nonempty (∀ a, KernelChart («ι» := Fin (2 * fibreDimension A (q b₀))) incl
        (fun b ↦ fibreExpHom A (q b) (hP b))
        (fun b ↦ fibreLattice A (q b) (hP b)) (U a)) := by
  classical
  let rank (b : B) := 2 * fibreDimension A (q b)
  let cq : C(B, ComplexPoint M) := ⟨q, hq⟩
  choose inc hinc using fun σ : ComplexPoint M ↦ relTorus_fibreHomeomorph M A σ
  choose W hW D using fun a : B ↦
    relTorus_exists_kernelCharts_complexPoints_aux M A (q a) (hP a) inc hinc
  let U (a : B) := Opens.comap cq (W a)
  let j (z : PullbackPoints M A q) := z.1
  have hj : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal
  have hj_incl (b : B) (x : Additive (ComplexPoint (b1_complexFiber A (q b)).total)) :
      j (incl b x : PullbackPoints M A q) = (b, (inc (q b) x : ComplexPoint _)) := by
    rw [hincl b x]
    exact Prod.ext rfl (hinc (q b) x).symm
  have pulled (a : B) : Nonempty (KernelChart («ι» := Fin (rank a)) incl
      (fun b ↦ fibreExpHom A (q b) (hP b))
      (fun b ↦ fibreLattice A (q b) (hP b)) (U a)) := by
    obtain ⟨d⟩ := D a
    obtain ⟨d', -, -⟩ := RelativeTorusGluedProduct.KernelChart.comap_aux cq incl j hj hj_incl d
    exact ⟨d'⟩
  let C (a : B) := Classical.choice (pulled a)
  have hU (a : B) : a ∈ U a := hW a
  have hRank : IsLocallyConstant rank := (IsLocallyConstant.iff_exists_open rank).2 fun a ↦
    ⟨U a, (U a).isOpen, hU a, fun b hb ↦ by
      calc
        rank b = Module.finrank ℝ (Fin (fibreDimension A (q b)) → ℂ) := by
          simp [rank, Module.finrank_pi_fintype, Nat.mul_comm]
        _ = rank a := by
          simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis ((C a).real ⟨b, hb⟩)⟩
  refine ⟨U, hU, ⟨fun a ↦ ?_⟩⟩
  let e : Fin (rank a) ≃ Fin (rank b₀) := finCongr (hRank.apply_eq_of_preconnectedSpace a b₀)
  refine {
    integral := fun b ↦ ((C a).integral b).reindex e
    real := fun b ↦ ((C a).real b).reindex e
    agree := fun b i ↦ by
      simpa only [Module.Basis.reindex_apply] using (C a).agree b (e.symm i)
    continuous_exp := ?_ }
  let reindex (p : U a × (Fin (rank b₀) → ℝ)) :
      U a × (Fin (rank a) → ℝ) := (p.1, fun i ↦ p.2 (e i))
  have hReindex : Continuous reindex :=
    continuous_fst.prodMk (continuous_pi fun i ↦ (continuous_apply (e i)).comp continuous_snd)
  refine ((C a).continuous_exp.comp hReindex).congr fun p ↦ ?_
  have hcoeff : ((C a).real p.1).equivFun.symm (fun i ↦ p.2 (e i)) =
      (((C a).real p.1).reindex e).equivFun.symm p.2 := by
    simpa only [Module.Basis.equivFun_symm_apply, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply] using
      e.sum_comp (fun i ↦ p.2 i • (C a).real p.1 (e.symm i))
  change (incl p.1 (fibreExpHom A _ _ (((C a).real p.1).equivFun.symm (fun i ↦ p.2 (e i)))) :
    PullbackPoints M A q) = _
  rw [hcoeff]

end HodgeLean.Foundations.Library.Families
