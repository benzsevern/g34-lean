module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsDefs
import HodgeLean.Foundations.Library.BundleThom.RelativeBinaryHomologyVanishingHelpers
import HodgeLean.Foundations.Library.BundleThom.RestrictedChartLowHomologyHelpers
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ActualRelativeCochain
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ContinuousLogarithmicProduct
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ContinuousLogarithmicRestriction
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawZeroCoboundaryVertices

/-! # Compatible logarithmic primitives along the zero section -/

public noncomputable section

open AlgebraicTopology AlgebraicTopology.Singular Bundle CategoryTheory Convexity Limits
open Opposite TopologicalSpace
open HodgeLean.Foundations.BundleResolution HodgeLean.Foundations.BundleThom
open HodgeLean.Foundations.LefschetzOneOne.StageTwo HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsProofs
open HodgeLean.Topology.RationalSheafComparison

namespace HodgeLean.Foundations.Library.ChernWhitney.LogarithmicZeroSectionPrimitivesProofs

private theorem rawPullback_comp {S T X : TopCat.{0}} {U : Opens S} {V : Opens T} {W : Opens X}
    (f : C(U, V)) (g : C(V, W)) :
    rawContinuousPullback S X U W (g.comp f) =
      rawContinuousPullback T X V W g ≫ rawContinuousPullback S T U V f := by
  let F := (singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)
  have h : F.map (TopCat.ofHom (g.comp f)) =
      F.map (TopCat.ofHom f) ≫ F.map (TopCat.ofHom g) :=
    F.map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  apply HomologicalComplex.Hom.ext
  funext n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  change OpenCochains ℚ X (op W) n at a
  apply LinearMap.ext
  intro v
  exact congrArg (fun k => a ((k.f n).hom v)) h

private theorem rawRelativeCoboundary (T : TopCat.{0}) {U W : Opens T} (i : U ⟶ W)
    (b : (openRawSingularCochainComplex ℚ T W).X 1)
    (hb : (openRawSingularRestriction ℚ T i).f 1 b = 0)
    (hd : (openRawSingularCochainComplex ℚ T W).d 1 2 b = 0)
    (hH : Limits.IsZero (RelativeHomology ℚ (openInclusionPair T i) 1)) :
    ∃ a : (openRawSingularCochainComplex ℚ T W).X 0,
      (openRawSingularRestriction ℚ T i).f 0 a = 0 ∧
      (openRawSingularCochainComplex ℚ T W).d 0 1 a = b := by
  let P := openInclusionPair T i
  let K := RelativeCochainComplex ℚ P
  let J := HomologicalComplex.linearDualMap (relativeChainProjection ℚ P)
  let A := openRawSingularCochainComplex ℚ T W
  let u := ((chainPairFunctor ℚ).obj P).hom
  have hb' : b.comp (u.f 1).hom = 0 := hb
  let r := relativeCochainOfAmbient ℚ P 1 b hb'
  have hr := relativeCochainOfAmbient_cocycle ℚ P 1 2 b hb' hd
  have hn := (ComplexShape.up ℕ).next_eq' (show 1 + 1 = 2 from rfl)
  let c : K.cycles 1 := K.cyclesMk r 2 hn hr
  letI : Subsingleton (RelativeCohomology ℚ P 1) :=
    (i1_relativeHomology_isZero_iff_cohomology_subsingleton P 1).mp hH
  have hc : K.homologyπ 1 c = 0 := Subsingleton.elim _ _
  let Q := ShortComplex.mk (K.toCycles 0 1) (K.homologyπ 1) (K.toCycles_comp_homologyπ 0 1)
  have hexact : Q.Exact := ShortComplex.exact_of_g_is_cokernel Q (K.homologyIsCokernel 0 1
    ((ComplexShape.up ℕ).prev_eq' (show 0 + 1 = 1 from rfl)))
  obtain ⟨v, hv⟩ := Q.moduleCat_exact_iff.mp hexact c hc
  have hv' : K.d 0 1 v = r := by
    have h := congrArg (fun x => K.iCycles 1 x) hv
    have hi : K.iCycles 1 c = r := K.i_cyclesMk r 2 hn hr
    simpa only [Q, ← ConcreteCategory.comp_apply, K.toCycles_i, hi] using h
  refine ⟨J.f 0 v, ?_, ?_⟩
  · change v.comp (u.f 0 ≫ (relativeChainProjection ℚ P).f 0).hom = 0
    have h := HomologicalComplex.congr_hom (Limits.cokernel.condition u) 0
    change u.f 0 ≫ (relativeChainProjection ℚ P).f 0 = 0 at h
    rw [h]
    ext t
    exact v.map_zero
  · change A.d 0 1 (J.f 0 v) = b
    have hcomm : A.d 0 1 (J.f 0 v) = J.f 1 (K.d 0 1 v) :=
      ConcreteCategory.congr_hom (J.comm 0 1) v
    have hproj : J.f 1 r = b := relativeCochainOfAmbient_projection ℚ P 1 b hb'
    exact hcomm.trans ((congrArg (fun t : K.X 1 => J.f 1 t) hv').trans hproj)

private def oneSimplex {T : TopCat.{0}} {W : Opens T}
    (s : C(StdSimplex ℝ (Fin 2), W)) : OpenSimplex T (op W) 1 :=
  (TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj W) (op (SimplexCategory.mk 1))).symm s

private def edgeValue {T : TopCat.{0}} {W : Opens T}
    (a : OpenCochains ℚ T (op W) 1) (s : C(StdSimplex ℝ (Fin 2), W)) : ℚ :=
  singularCochainToSimplexFunction ℚ T (op W) 1 a (oneSimplex s)

private theorem edgeValue_add {T : TopCat.{0}} {W : Opens T}
    (a b : OpenCochains ℚ T (op W) 1) (s : C(StdSimplex ℝ (Fin 2), W)) :
    edgeValue (a + b) s = edgeValue a s + edgeValue b s :=
  congrFun ((singularCochainToSimplexFunction ℚ T (op W) 1).map_add a b) (oneSimplex s)

private theorem edgeValue_sub {T : TopCat.{0}} {W : Opens T}
    (a b : OpenCochains ℚ T (op W) 1) (s : C(StdSimplex ℝ (Fin 2), W)) :
    edgeValue (a - b) s = edgeValue a s - edgeValue b s :=
  congrFun ((singularCochainToSimplexFunction ℚ T (op W) 1).map_sub a b) (oneSimplex s)

private theorem edgeValue_pullback {S T : TopCat.{0}} {U : Opens S} {W : Opens T}
    (f : C(U, W)) (a : OpenCochains ℚ T (op W) 1) (s : C(StdSimplex ℝ (Fin 2), U)) :
    edgeValue ((rawContinuousPullback S T U W f).f 1 a) s = edgeValue a (f.comp s) := by
  unfold edgeValue
  rw [rawContinuousPullback_eval]
  congr 1

private theorem edgeValue_coboundary {T : TopCat.{0}} {W : Opens T}
    (a : W → ℚ) (s : C(StdSimplex ℝ (Fin 2), W)) :
    edgeValue ((openRawSingularCochainComplex ℚ T W).d 0 1
      (singularZeroCochainOfFunction ℚ T (op W) a)) s =
      a (s (StdSimplex.single 1)) - a (s (StdSimplex.single 0)) := by
  exact (rawZeroCoboundary_vertices T W a (oneSimplex s)).trans (by
    let equiv := TopCat.toSSetObjEquiv ((Opens.toTopCat T).obj W) (op (SimplexCategory.mk 1))
    change a (equiv (equiv.symm s) (StdSimplex.single 1)) -
      a (equiv (equiv.symm s) (StdSimplex.single 0)) = _
    exact congrArg (fun f : C(StdSimplex ℝ (Fin 2), W) =>
      a (f (StdSimplex.single 1)) - a (f (StdSimplex.single 0))) (equiv.apply_symm_apply s))

private theorem edgeValue_logarithm_of_constant {T : TopCat.{0}} {W : Opens T}
    (u : C(W, {z : ℂ // z ≠ 0})) (s : C(StdSimplex ℝ (Fin 2), W))
    (z : {z : ℂ // z ≠ 0}) (hz : ∀ t, u (s t) = z) :
    edgeValue (logarithmicRawOneCochain T W u) s = 0 := by
  simp only [edgeValue, logarithmicRawOneCochain, singularCochainToSimplexFunction_ofFunction,
    oneSimplex, Equiv.apply_symm_apply, logarithmicSimplexValue]
  obtain ⟨w, hw⟩ := normalizedExpCover_isAddQuotient.surjective z
  rw [rationalLogIncrement_of_lift _ (ContinuousMap.const _ w)]
  · exact sub_self _
  · funext t
    exact hw.trans (hz _).symm

private theorem pullback_zeroCochain {S T : TopCat.{0}} {U : Opens S} {W : Opens T}
    (f : C(U, W)) (a : W → ℚ) :
    (rawContinuousPullback S T U W f).f 0 (singularZeroCochainOfFunction ℚ T (op W) a) =
      singularZeroCochainOfFunction ℚ S (op U) (a ∘ f) := by
  apply_fun singularCochainToSimplexFunction ℚ S (op U) 0
  · funext s
    rw [rawContinuousPullback_eval]
    simp only [singularZeroCochainOfFunction, LinearMap.coe_mk, AddHom.coe_mk,
      singularCochainToSimplexFunction_ofFunction]
    rfl
  · intro x y h
    simpa only [singularCochainOfSimplexFunction_toFunction] using
      congrArg (singularCochainOfSimplexFunction ℚ S (op U) 0) h

private theorem zeroCochain_injective {T : TopCat.{0}} {W : Opens T} :
    Function.Injective (singularZeroCochainOfFunction ℚ T (op W)) := by
  intro a b hab
  funext x
  have h := congrArg (fun c => singularCochainToSimplexFunction ℚ T (op W) 0 c
    (TopCat.toSSetObj₀Equiv.symm x)) hab
  simp only [singularZeroCochainOfFunction, LinearMap.coe_mk, AddHom.coe_mk,
    singularCochainToSimplexFunction_ofFunction] at h
  let e : OpenSimplex T (op W) 0 ≃ W := TopCat.toSSetObj₀Equiv
  have hx : e (e.symm x) = x := e.apply_symm_apply x
  exact (congrArg a hx).symm.trans (h.trans (congrArg b hx))

private def zeroCochainFunction {T : TopCat.{0}} {W : Opens T}
    (a : OpenCochains ℚ T (op W) 0) (x : W) : ℚ :=
  singularCochainToSimplexFunction ℚ T (op W) 0 a (TopCat.toSSetObj₀Equiv.symm x)

private theorem zeroCochainFunction_cochain {T : TopCat.{0}} {W : Opens T}
    (a : OpenCochains ℚ T (op W) 0) :
    singularZeroCochainOfFunction ℚ T (op W) (zeroCochainFunction a) = a := by
  unfold singularZeroCochainOfFunction
  change singularCochainOfSimplexFunction ℚ T (op W) 0
    (zeroCochainFunction a ∘ TopCat.toSSetObj₀Equiv) = a
  have h : zeroCochainFunction a ∘ TopCat.toSSetObj₀Equiv =
      singularCochainToSimplexFunction ℚ T (op W) 0 a := by
    funext s
    let e : OpenSimplex T (op W) 0 ≃ W := TopCat.toSSetObj₀Equiv
    exact congrArg (singularCochainToSimplexFunction ℚ T (op W) 0 a) (e.symm_apply_apply s)
  rw [h, singularCochainOfSimplexFunction_toFunction]

private theorem rawPullback_d {S T : TopCat.{0}} {U : Opens S} {W : Opens T}
    (f : C(U, W)) (n m : ℕ) (a : (openRawSingularCochainComplex ℚ T W).X n) :
    (openRawSingularCochainComplex ℚ S U).d n m ((rawContinuousPullback S T U W f).f n a) =
      (rawContinuousPullback S T U W f).f m ((openRawSingularCochainComplex ℚ T W).d n m a) :=
  ConcreteCategory.congr_hom ((rawContinuousPullback S T U W f).comm n m) a

private def rawOfAbsolute {S T : TopCat.{0}} (U : Opens S) (f : C(U, T))
    (n : ℕ) (a : (SingularCochainComplex ℚ T).X n) : OpenCochains ℚ S (op U) n :=
  a.comp ((singularChainComplexMap ℚ (TopCat.ofHom f)).f n).hom

private theorem rawOfAbsolute_pullback {S T X : TopCat.{0}} {U : Opens S} {W : Opens T}
    (f : C(U, W)) (g : C(W, X)) (n : ℕ) (a : (SingularCochainComplex ℚ X).X n) :
    (rawContinuousPullback S T U W f).f n (rawOfAbsolute W g n a) =
      rawOfAbsolute U (g.comp f) n a := by
  let F := (singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)
  have h : F.map (TopCat.ofHom f) ≫ F.map (TopCat.ofHom g) =
      F.map (TopCat.ofHom (g.comp f)) := (F.map_comp (TopCat.ofHom f) (TopCat.ofHom g)).symm
  apply LinearMap.ext
  intro v
  change Module.Dual ℚ ((SingularChainComplex ℚ X).X n) at a
  exact congrArg (fun k => a ((k.f n).hom v)) h

private theorem rawOfAbsolute_relative {P Q : TopPair.{0}} (k : P ⟶ Q) (n : ℕ)
    (a : (RelativeCochainComplex ℚ Q).X n) :
    (HomologicalComplex.linearDualMap (relativeChainProjection ℚ P)).f n
        ((relativeCochainComplexMap ℚ k).f n a) =
      (singularCochainComplexMap ℚ (TopPair.Hom.fst k)).f n
        ((HomologicalComplex.linearDualMap (relativeChainProjection ℚ Q)).f n a) := by
  apply LinearMap.ext
  intro v
  change Module.Dual ℚ (((relativeChainFunctor ℚ).obj Q).X n) at a
  exact congrArg (fun m => a ((m.f n).hom v))
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) k)

variable {B : Type} [TopologicalSpace B] {E : I1ComplexBundle B 1}

private abbrev bundlePair (E : I1ComplexBundle B 1) :=
  TopPair.ofSubset (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ

private def punctured (E : I1ComplexBundle B 1) : Opens (i1_totalSpace 1 E.fibre) :=
  ⟨(i1_zeroSupport 1 E.fibre)ᶜ, (i1_zeroSupport_isClosed 1 E.fibre).isOpen_compl⟩

private def chartOpen (D : LineBundleFrameCharts E) (i : D.Index) :
    Opens (i1_totalSpace 1 E.fibre) :=
  ⟨(D.chart i).source, (D.chart i).open_source⟩

private def chooseVector (D : LineBundleFrameCharts E) (x : B) : {v : E.fibre x // v ≠ 0} := by
  let i := (D.cover x).choose
  letI := D.linear i
  have hx : x ∈ (D.chart i).baseSet := by
    rw [D.baseSet i]
    exact (D.cover x).choose_spec
  let e := (D.chart i).continuousLinearEquivAt ℂ x hx
  refine ⟨e.symm (fun _ => 1), ?_⟩
  intro h
  have hz : (fun _ : Fin 1 => (1 : ℂ)) = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
  exact one_ne_zero (congrFun hz 0)

private def radial (D : LineBundleFrameCharts E) (x : B) :
    C(StdSimplex ℝ (Fin 2), i1_totalSpace 1 E.fibre) where
  toFun t := ⟨x, (t.weights 1 : ℂ) • (chooseVector D x).1⟩
  continuous_toFun := by
    let i := (D.cover x).choose
    letI := D.linear i
    have hx : x ∈ (D.chart i).baseSet := by
      rw [D.baseSet i]
      exact (D.cover x).choose_spec
    let e := (D.chart i).continuousLinearEquivAt ℂ x hx
    let v := (chooseVector D x).1
    have heq : (fun t : StdSimplex ℝ (Fin 2) => (t.weights 1 : ℂ) • v) =
        fun t => e.symm ((t.weights 1 : ℂ) • e v) := by
      funext t
      rw [map_smul, e.symm_apply_apply]
    apply (FiberBundle.continuous_totalSpaceMk (Fin 1 → ℂ) E.fibre x).comp
    rw [heq]
    exact e.symm.continuous.comp ((Complex.continuous_ofReal.comp
      (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2))).smul continuous_const)

private def radialIn (D : LineBundleFrameCharts E) (x : B)
    (W : Opens (i1_totalSpace 1 E.fibre)) (hW : ∀ t, radial D x t ∈ W) :
    C(StdSimplex ℝ (Fin 2), W) :=
  ⟨fun t => ⟨radial D x t, hW t⟩, (radial D x).continuous.subtype_mk _⟩

private theorem radial_mem_chart (D : LineBundleFrameCharts E) (i : D.Index) {x : B}
    (hx : x ∈ (D.chart i).baseSet) (t : StdSimplex ℝ (Fin 2)) :
    radial D x t ∈ chartOpen D i :=
  (D.chart i).mem_source.mpr hx

private theorem radial_zero (D : LineBundleFrameCharts E) (x : B) :
    radial D x (StdSimplex.single 0) = (i1_zeroSection 1 E.fibre) x := by
  change (⟨x, (((StdSimplex.single (R := ℝ) (0 : Fin 2)).weights 1 : ℝ) : ℂ) •
      (chooseVector D x).1⟩ : i1_totalSpace 1 E.fibre) = ⟨x, 0⟩
  simp [StdSimplex.weights_single, Finsupp.single_apply]

private theorem radial_one (D : LineBundleFrameCharts E) (x : B) :
    radial D x (StdSimplex.single 1) = (⟨x, (chooseVector D x).1⟩ : i1_totalSpace 1 E.fibre) := by
  change (⟨x, (((StdSimplex.single (R := ℝ) (1 : Fin 2)).weights 1 : ℝ) : ℂ) •
      (chooseVector D x).1⟩ : i1_totalSpace 1 E.fibre) = ⟨x, (chooseVector D x).1⟩
  simp [StdSimplex.weights_single, Finsupp.single_apply]

open Classical in
private def chartCorrection (D : LineBundleFrameCharts E) (i : D.Index)
    (b : OpenCochains ℚ (i1_totalSpace 1 E.fibre) (op (chartOpen D i)) 1)
    (v : chartOpen D i) : ℚ :=
  if v.1.2 = 0 then
    edgeValue b (radialIn D v.1.1 (chartOpen D i)
      (radial_mem_chart D i ((D.chart i).mem_source.mp v.2)))
  else 0

private theorem chartCorrection_normalizes (D : LineBundleFrameCharts E) (i : D.Index)
    (b : OpenCochains ℚ (i1_totalSpace 1 E.fibre) (op (chartOpen D i)) 1)
    (x : B) (hx : x ∈ (D.chart i).baseSet) :
    let W := chartOpen D i
    let A := openRawSingularCochainComplex ℚ (i1_totalSpace 1 E.fibre) W
    let s := radialIn D x W (radial_mem_chart D i hx)
    edgeValue (b + (show OpenCochains ℚ (i1_totalSpace 1 E.fibre) (op W) 1 from
      A.d 0 1 (singularZeroCochainOfFunction ℚ _ (op W) (chartCorrection D i b)))) s = 0 := by
  classical
  dsimp only
  let s := radialIn D x (chartOpen D i) (radial_mem_chart D i hx)
  have h0 : s (StdSimplex.single 0) = ⟨(i1_zeroSection 1 E.fibre) x,
      (D.chart i).mem_source.mpr hx⟩ := Subtype.ext (radial_zero D x)
  have h1 : s (StdSimplex.single 1) = ⟨⟨x, (chooseVector D x).1⟩,
      (D.chart i).mem_source.mpr hx⟩ := Subtype.ext (radial_one D x)
  let T := i1_totalSpace 1 E.fibre
  let W := chartOpen D i
  let f := chartCorrection D i b
  let db : OpenCochains ℚ T (op W) 1 :=
    (openRawSingularCochainComplex ℚ T W).d 0 1 (singularZeroCochainOfFunction ℚ T (op W) f)
  change edgeValue (b + db) s = 0
  refine (edgeValue_add b db s).trans ?_
  have hd : edgeValue db s = f (s (StdSimplex.single 1)) - f (s (StdSimplex.single 0)) :=
    edgeValue_coboundary f s
  rw [hd, h0, h1]
  change edgeValue b s + ((if (chooseVector D x).1 = 0 then _ else 0) -
    (if (0 : E.fibre x) = 0 then edgeValue b s else 0)) = 0
  rw [if_neg (chooseVector D x).2, if_pos rfl, zero_sub, add_neg_cancel]

private theorem zero_of_normalized_closed (D : LineBundleFrameCharts E)
    (W : Opens (i1_totalSpace 1 E.fibre))
    (hW : ∀ v : W, ∀ t, radial D v.1.1 t ∈ W)
    (b : (openRawSingularCochainComplex ℚ (i1_totalSpace 1 E.fibre) W).X 1)
    (hb : (openRawSingularRestriction ℚ _ (Opens.infLELeft W (punctured E))).f 1 b = 0)
    (hd : (openRawSingularCochainComplex ℚ (i1_totalSpace 1 E.fibre) W).d 1 2 b = 0)
    (hH : Limits.IsZero (RelativeHomology ℚ
      (openInclusionPair _ (Opens.infLELeft W (punctured E))) 1))
    (hn : ∀ v : W, edgeValue b (radialIn D v.1.1 W (hW v)) = 0) : b = 0 := by
  let T := i1_totalSpace 1 E.fibre
  let U := W ⊓ punctured E
  let j := Opens.infLELeft W (punctured E)
  obtain ⟨a, ha, hab⟩ := rawRelativeCoboundary T j b hb hd hH
  let f := zeroCochainFunction (T := T) (W := W) a
  have hf : singularZeroCochainOfFunction ℚ T (op W) f = a := zeroCochainFunction_cochain a
  have hp (v : W) (hv : v.1.2 ≠ 0) : f v = 0 := by
    let ι : C(U, W) := ((Opens.toTopCat T).map j).hom
    have hres : (rawContinuousPullback T T U W ι).f 0 a = 0 :=
      (ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (rawContinuousPullback_open_inclusion T j) 0) a).trans ha
    have hz : singularZeroCochainOfFunction ℚ T (op U) (f ∘ ι) =
        singularZeroCochainOfFunction ℚ T (op U) 0 :=
      (pullback_zeroCochain ι f).symm.trans
        ((congrArg (fun t : OpenCochains ℚ T (op W) 0 =>
          (rawContinuousPullback T T U W ι).f 0 t) hf).trans
            (hres.trans (map_zero (singularZeroCochainOfFunction ℚ T (op U))).symm))
    exact congrFun (zeroCochain_injective hz) (⟨v.1, v.2, hv⟩ : U)
  have hzero : f = 0 := by
    funext v
    by_cases hv : v.1.2 = 0
    · let s := radialIn D v.1.1 W (hW v)
      have h0 : s (StdSimplex.single 0) = v := Subtype.ext (by
        rw [show (s (StdSimplex.single 0)).1 = radial D v.1.1 (StdSimplex.single 0) from rfl,
          radial_zero]
        exact congrArg (fun u : E.fibre v.1.1 => (⟨v.1.1, u⟩ : T)) hv.symm)
      have h1 : (s (StdSimplex.single 1)).1.2 ≠ 0 := by
        change (radial D v.1.1 (StdSimplex.single 1)).2 ≠ 0
        rw [radial_one]
        exact (chooseVector D v.1.1).2
      have hh := hn v
      rw [← hab, ← hf, edgeValue_coboundary, h0, hp _ h1, zero_sub, neg_eq_zero] at hh
      exact hh
    · exact hp v hv
  rw [hzero, map_zero] at hf
  rw [← hab, ← hf]
  exact (ConcreteCategory.hom ((openRawSingularCochainComplex ℚ T W).d 0 1)).map_zero

private def chartUnit (D : LineBundleFrameCharts E) (i : D.Index) :
    C(↑(chartOpen D i ⊓ punctured E), {z : ℂ // z ≠ 0}) :=
  letI := D.linear i
  let S := i1_zeroSupport 1 E.fibre
  let j := (openIntersectionPairIsoSupportComplement _ S
    (i1_zeroSupport_isClosed 1 E.fibre) (chartOpen D i)).hom
  complexNormalCoordinateUnit.comp (TopPair.Hom.snd (j ≫ i1_chartNormal 1 E.fibre (D.chart i))).hom

private def subopen {T : TopCat.{0}} {U V : Opens T} (h : U ≤ V) : C(U, V) :=
  ((Opens.toTopCat T).map (homOfLE h)).hom

private def chartZeroSection (D : LineBundleFrameCharts E) (i : D.Index) :
    C(D.opens i, chartOpen D i) :=
  ⟨fun x => ⟨(i1_zeroSection 1 E.fibre) x, (D.chart i).mem_source.mpr (by
    rw [D.baseSet i]
    exact x.2)⟩, ((i1_zeroSection 1 E.fibre).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem extract_chart_primitives (D : LineBundleFrameCharts E)
    (c : (RelativeCochainComplex ℚ (bundlePair E)).cycles 2)
    (hc : HasLineLogarithmicChartLifts E c) :
    let T := i1_totalSpace 1 E.fibre
    let cc := (HomologicalComplex.linearDualMap (relativeChainProjection ℚ (bundlePair E))).f 2
      ((RelativeCochainComplex ℚ (bundlePair E)).iCycles 2 c)
    ∃ b : ∀ i, (openRawSingularCochainComplex ℚ T (chartOpen D i)).X 1,
      (∀ i, (openRawSingularRestriction ℚ T (Opens.infLELeft (chartOpen D i) (punctured E))).f 1
          (b i) = logarithmicRawOneCochain T (chartOpen D i ⊓ punctured E) (chartUnit D i)) ∧
      (∀ i, (openRawSingularCochainComplex ℚ T (chartOpen D i)).d 1 2 (b i) =
          rawOfAbsolute (chartOpen D i) ⟨Subtype.val, continuous_subtype_val⟩ 2 cc) ∧
      (∀ i x (hx : x ∈ (D.chart i).baseSet),
        edgeValue (b i) (radialIn D x (chartOpen D i) (radial_mem_chart D i hx)) = 0) := by
  let T := i1_totalSpace 1 E.fibre
  have h i := hc (D.chart i) (D.linear i)
  choose a ha using h
  let W := chartOpen D
  let A i := openRawSingularCochainComplex ℚ T (W i)
  let a' (i : D.Index) : (A i).X 1 := a i
  let v (i : D.Index) : (A i).X 0 :=
    singularZeroCochainOfFunction ℚ T (op (W i)) (chartCorrection D i (a' i))
  let b' (i : D.Index) : (A i).X 1 := a' i + (A i).d 0 1 (v i)
  refine ⟨b', ?_, ?_, ?_⟩
  · intro i
    let U := W i ⊓ punctured E
    let j := Opens.infLELeft (W i) (punctured E)
    let ρ := openRawSingularRestriction ℚ T j
    have hv : ρ.f 0 (v i) = 0 := by
      let ι : C(U, W i) := ((Opens.toTopCat T).map j).hom
      have hfun : chartCorrection D i (a' i) ∘ ι = 0 := by
        funext x
        exact if_neg x.2.2
      have hr := ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (rawContinuousPullback_open_inclusion T j) 0) (v i)
      have he := pullback_zeroCochain ι (chartCorrection D i (a' i))
      have hz := congrArg (singularZeroCochainOfFunction ℚ T (op U)) hfun
      exact hr.symm.trans (he.trans
        (hz.trans (map_zero (singularZeroCochainOfFunction ℚ T (op U)))))
    change ρ.f 1 (a' i + (A i).d 0 1 (v i)) = _
    have hrd : ρ.f 1 ((A i).d 0 1 (v i)) =
        (openRawSingularCochainComplex ℚ T U).d 0 1 (ρ.f 0 (v i)) :=
      (ConcreteCategory.congr_hom (ρ.comm 0 1) (v i)).symm
    rw [hv, map_zero] at hrd
    rw [map_add, hrd, add_zero]
    exact (ha i).1
  · intro i
    let S := i1_zeroSupport 1 E.fibre
    let k := (openIntersectionPairIsoSupportComplement T S (i1_zeroSupport_isClosed 1 E.fibre)
      (W i)).hom ≫ i1_chartInclusion 1 E.fibre (D.chart i)
    change (A i).d 1 2 (a' i + (A i).d 0 1 (v i)) = _
    have hdd : (A i).d 1 2 ((A i).d 0 1 (v i)) = 0 :=
      ConcreteCategory.congr_hom ((A i).d_comp_d 0 1 2) (v i)
    rw [map_add, hdd, add_zero]
    exact (ha i).2.trans (rawOfAbsolute_relative k 2 _)
  · intro i x hx
    exact chartCorrection_normalizes D i (a i) x hx

private def overlapProjection (D : LineBundleFrameCharts E) (i k : D.Index) :
    C(↑(chartOpen D i ⊓ chartOpen D k), ↑(D.opens i ⊓ D.opens k)) := by
  let T := i1_totalSpace 1 E.fibre
  let W := chartOpen D i ⊓ chartOpen D k
  let V := D.opens i ⊓ D.opens k
  let p : C(T, B) := ⟨TotalSpace.proj, FiberBundle.continuous_proj (Fin 1 → ℂ) E.fibre⟩
  have hp (v : W) : p v.1 ∈ V := by
    change v.1.proj ∈ D.opens i ⊓ D.opens k
    constructor
    · rw [← D.baseSet i]
      exact (D.chart i).mem_source.mp v.2.1
    · rw [← D.baseSet k]
      exact (D.chart k).mem_source.mp v.2.2
  exact ⟨fun v : W => ⟨p v.1, hp v⟩, (p.continuous.comp continuous_subtype_val).subtype_mk hp⟩

private theorem overlapUnit (D : LineBundleFrameCharts E) (i k : D.Index) :
    let V := chartOpen D i ⊓ chartOpen D k
    let U := V ⊓ punctured E
    let fi := subopen (show U ≤ chartOpen D i ⊓ punctured E from inf_le_inf inf_le_left le_rfl)
    let fk := subopen (show U ≤ chartOpen D k ⊓ punctured E from inf_le_inf inf_le_right le_rfl)
    let p := (overlapProjection D i k).comp (subopen (show U ≤ V from inf_le_left))
    (chartUnit D k).comp fk =
      continuousPuncturedProduct ((D.transition i k).comp p) ((chartUnit D i).comp fi) := by
  apply ContinuousMap.ext
  intro v
  apply Subtype.ext
  change ((D.chart k) v.1).2 0 =
    (D.transition i k (overlapProjection D i k ⟨v.1, v.2.1⟩)).1 * ((D.chart i) v.1).2 0
  have h := (D.chart i).coordChange_apply_snd (D.chart k)
    ((D.chart i).mem_source.mp v.2.1.1)
  have ht := D.coordChange i k (overlapProjection D i k ⟨v.1, v.2.1⟩) ((D.chart i) v.1).2
  exact congrFun (h.symm.trans ht) 0

private theorem overlapHomologyZero (D : LineBundleFrameCharts E) (i k : D.Index) :
    let T := i1_totalSpace 1 E.fibre
    let W := chartOpen D i ⊓ chartOpen D k
    Limits.IsZero (RelativeHomology ℚ (openInclusionPair T
      (Opens.infLELeft W (punctured E))) 1) := by
  letI := D.linear i
  let T := i1_totalSpace 1 E.fibre
  let W := chartOpen D i ⊓ chartOpen D k
  let S := i1_zeroSupport 1 E.fibre
  let j := openIntersectionPairIsoSupportComplement T S (i1_zeroSupport_isClosed 1 E.fibre) W
  let e := (relativeChainFunctor ℚ).mapIso j
  let eh := HomologicalComplex.homologyMapIso e 1
  exact Limits.IsZero.of_iso
    (i1_chartIntersectionRelativeHomologyOne_isZero 1 E.fibre (D.chart i) (by decide) (D.chart k))
    eh

private theorem raw_overlap (D : LineBundleFrameCharts E) (i k : D.Index)
    (b : ∀ j, (openRawSingularCochainComplex ℚ (i1_totalSpace 1 E.fibre) (chartOpen D j)).X 1)
    (hb : ∀ j, (openRawSingularRestriction ℚ _ (Opens.infLELeft (chartOpen D j) (punctured E))).f 1
        (b j) = logarithmicRawOneCochain _ _ (chartUnit D j))
    (cc : (SingularCochainComplex ℚ (i1_totalSpace 1 E.fibre)).X 2)
    (hd : ∀ j, (openRawSingularCochainComplex ℚ _ (chartOpen D j)).d 1 2 (b j) =
      rawOfAbsolute (chartOpen D j) ⟨Subtype.val, continuous_subtype_val⟩ 2 cc)
    (hn : ∀ j x (hx : x ∈ (D.chart j).baseSet),
      edgeValue (b j) (radialIn D x (chartOpen D j) (radial_mem_chart D j hx)) = 0) :
    let T := i1_totalSpace 1 E.fibre
    let V := chartOpen D i ⊓ chartOpen D k
    (rawContinuousPullback T T V (chartOpen D k) (subopen inf_le_right)).f 1 (b k) -
      (rawContinuousPullback T T V (chartOpen D i) (subopen inf_le_left)).f 1 (b i) =
        logarithmicRawOneCochain T V ((D.transition i k).comp (overlapProjection D i k)) := by
  let T := i1_totalSpace 1 E.fibre
  let V := chartOpen D i ⊓ chartOpen D k
  let U := V ⊓ punctured E
  let A := openRawSingularCochainComplex ℚ T V
  let ui := subopen (show V ≤ chartOpen D i from inf_le_left)
  let uk := subopen (show V ≤ chartOpen D k from inf_le_right)
  let p := overlapProjection D i k
  let bi := (rawContinuousPullback T T V (chartOpen D i) ui).f 1 (b i)
  let bk := (rawContinuousPullback T T V (chartOpen D k) uk).f 1 (b k)
  let l : A.X 1 := logarithmicRawOneCochain T V ((D.transition i k).comp p)
  suffices h : bk - bi - l = 0 from sub_eq_zero.mp h
  have hr (j : D.Index) (h : V ≤ chartOpen D j) :
      (openRawSingularRestriction ℚ T (Opens.infLELeft V (punctured E))).f 1
        ((rawContinuousPullback T T V (chartOpen D j) (subopen h)).f 1 (b j)) =
          logarithmicRawOneCochain T U
            ((chartUnit D j).comp (subopen (inf_le_inf h le_rfl))) := by
    let W := chartOpen D j
    let W' := W ⊓ punctured E
    let f : C(U, V) := subopen inf_le_left
    let g : C(V, W) := subopen h
    let f' : C(U, W') := subopen (inf_le_inf h le_rfl)
    let g' : C(W', W) := subopen inf_le_left
    let C W₀ := openRawSingularCochainComplex ℚ T W₀
    have hh : g.comp f = g'.comp f' := rfl
    have hleft := congrArg (fun m : C W ⟶ C U => m.f 1 (b j)) (rawPullback_comp f g)
    have hright := congrArg (fun m : C W ⟶ C U => m.f 1 (b j)) (rawPullback_comp f' g')
    have hcomp := congrArg (fun q : C(U, W) => (rawContinuousPullback T T U W q).f 1 (b j)) hh
    have hlog : (rawContinuousPullback T T W' W g').f 1 (b j) =
        logarithmicRawOneCochain T W' (chartUnit D j) :=
      (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        (rawContinuousPullback_open_inclusion T (Opens.infLELeft W (punctured E))) 1) (b j)).trans (hb j)
    have hf := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (rawContinuousPullback_open_inclusion T (Opens.infLELeft V (punctured E))) 1)
      ((rawContinuousPullback T T V W g).f 1 (b j))
    exact hf.symm.trans (hleft.symm.trans (hcomp.trans (hright.trans
      ((congrArg ((rawContinuousPullback T T U W' f').f 1) hlog).trans
        (logarithmicRawOneCochain_pullback T T U W' f' (chartUnit D j))))))
  have hp (v : V) (t : StdSimplex ℝ (Fin 2)) : radial D v.1.1 t ∈ V :=
    ⟨radial_mem_chart D i ((D.chart i).mem_source.mp v.2.1) t,
      radial_mem_chart D k ((D.chart k).mem_source.mp v.2.2) t⟩
  apply zero_of_normalized_closed D V hp
  · let f : C(U, V) := subopen inf_le_left
    let u := (D.transition i k).comp p
    have hlog : (openRawSingularRestriction ℚ T (Opens.infLELeft V (punctured E))).f 1 l =
        logarithmicRawOneCochain T U (u.comp f) :=
      (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        (rawContinuousPullback_open_inclusion T (Opens.infLELeft V (punctured E))) 1) l).symm.trans
        (logarithmicRawOneCochain_pullback T T U V f u)
    rw [map_sub, map_sub, hr k inf_le_right, hr i inf_le_left, hlog]
    rw [overlapUnit D i k, logarithmicRawOneCochain_continuous_product]
    let x := logarithmicRawOneCochain T U (u.comp f)
    let y := logarithmicRawOneCochain T U ((chartUnit D i).comp
      (subopen (show U ≤ chartOpen D i ⊓ punctured E from inf_le_inf inf_le_left le_rfl)))
    change x + y - y - x = 0
    exact (congrArg (fun r : OpenCochains ℚ T (op U) 1 => r - x)
      (add_sub_cancel_right x y)).trans (sub_self x)
  · change A.d 1 2 (bk - bi - l) = 0
    have hlog : A.d 1 2 l = 0 :=
      logarithmicRawOneCochain_coboundary T V ((D.transition i k).comp p)
    rw [map_sub, map_sub, hlog]
    unfold bi bk
    rw [rawPullback_d, rawPullback_d, hd k, hd i, rawOfAbsolute_pullback, rawOfAbsolute_pullback]
    have hi : (⟨Subtype.val, continuous_subtype_val⟩ : C(chartOpen D i, T)).comp ui =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(chartOpen D k, T)).comp uk := rfl
    rw [hi]
    let x := rawOfAbsolute V ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(chartOpen D k, T)).comp uk) 2 cc
    change x - x - 0 = 0
    exact (congrArg (fun r : OpenCochains ℚ T (op V) 2 => r - 0) (sub_self x)).trans (sub_zero 0)
  · exact overlapHomologyZero D i k
  · intro v
    let s := radialIn D v.1.1 V (hp v)
    have hbi : edgeValue bi s = 0 :=
      (edgeValue_pullback ui (b i) s).trans (hn i v.1.1 ((D.chart i).mem_source.mp v.2.1))
    have hbk : edgeValue bk s = 0 :=
      (edgeValue_pullback uk (b k) s).trans (hn k v.1.1 ((D.chart k).mem_source.mp v.2.2))
    have hl : edgeValue l s = 0 :=
      edgeValue_logarithm_of_constant _ _ (D.transition i k (p v)) fun _ => rfl
    let α : OpenCochains ℚ T (op V) 1 := bk
    let β : OpenCochains ℚ T (op V) 1 := bi
    let γ : OpenCochains ℚ T (op V) 1 := l
    change edgeValue (α - β - γ) s = 0
    refine (edgeValue_sub (α - β) γ s).trans ?_
    refine (congrArg (fun x : ℚ => x - edgeValue γ s) (edgeValue_sub α β s)).trans ?_
    change edgeValue bk s - edgeValue bi s - edgeValue l s = 0
    rw [hbi, hbk, hl, sub_self, sub_zero]

private theorem rawPullback_neg_differential {S T X : TopCat.{0}} {U : Opens S} {W : Opens T}
    (f : C(U, W)) (g : C(W, X)) (b : (openRawSingularCochainComplex ℚ T W).X 1)
    (c : (SingularCochainComplex ℚ X).X 2)
    (hb : (openRawSingularCochainComplex ℚ T W).d 1 2 b = rawOfAbsolute W g 2 c) :
    (openRawSingularCochainComplex ℚ S U).d 1 2 ((rawContinuousPullback S T U W f).f 1 (-b)) =
      -rawOfAbsolute U (g.comp f) 2 c := by
  let A := openRawSingularCochainComplex ℚ T W
  let R := rawContinuousPullback S T U W f
  have hneg : A.d 1 2 (-b) = -rawOfAbsolute W g 2 c :=
    ((ConcreteCategory.hom (A.d 1 2)).map_neg b).trans
      (congrArg (fun x : A.X 2 => -x) hb)
  have hraw := rawOfAbsolute_pullback f g 2 c
  exact (rawPullback_d f 1 2 (-b)).trans
    ((congrArg (fun x : A.X 2 => R.f 2 x) hneg).trans
      (((ConcreteCategory.hom (R.f 2)).map_neg _).trans
        (congrArg (fun x : OpenCochains ℚ S (op U) 2 => -x) hraw)))

private def sheafifyCochain {T : TopCat.{0}} {U : Opens T} {n : ℕ}
    (a : OpenCochains ℚ T (op U) n) : (singularCochainSheaf ℚ T n).obj.obj (op U) :=
  (openRawToSingularCochainSheafComplex ℚ T U).f n a

private theorem sheafifyCochain_restrict {T : TopCat.{0}} {U V : Opens T} {n : ℕ}
    (i : U ⟶ V) (a : OpenCochains ℚ T (op V) n) :
    (singularCochainSheaf ℚ T n).obj.map i.op (sheafifyCochain a) =
      sheafifyCochain ((openRawSingularRestriction ℚ T i).f n a) := by
  exact (ConcreteCategory.congr_hom
    ((toSheafify (Opens.grothendieckTopology T) (singularCochainPresheaf ℚ T n)).naturality i.op)
    a).symm

private theorem generator_eval {T : TopCat.{0}} (U : Opens T)
    (F : TopCat.Sheaf AddCommGrpCat T) (s : F.obj.obj (op ⊤)) :
    (((integerHomIso T).inv.app F) s).hom.app (op U)
      ((toSheafify (Opens.grothendieckTopology T)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (op U) ⟨1⟩) =
      F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  let I := (integerHomIso T).app F
  let g := I.inv s
  let J := Opens.grothendieckTopology T
  let η := toSheafify J ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))
  let u : U ⟶ ⊤ := homOfLE le_top
  let z : ULift ℤ := ⟨1⟩
  have h : g.hom.app (op ⊤) (η.app (op ⊤) z) = s := by
    have hI : I.hom g = s := ConcreteCategory.congr_hom I.inv_hom_id s
    change ((constantSheafAdj J AddCommGrpCat isTerminalTop).homEquiv _ F g) z = s at hI
    let adj := constantSheafAdj J AddCommGrpCat isTerminalTop
    have hu := ConcreteCategory.congr_hom (adj.homEquiv_unit (AddCommGrpCat.of (ULift ℤ)) F g) z
    exact hu.symm.trans hI
  have hn := ConcreteCategory.congr_hom (g.hom.naturality u.op) (η.app (op ⊤) z)
  have hz := ConcreteCategory.congr_hom (η.naturality u.op) z
  change g.hom.app (op U) (η.app (op U) z) = F.obj.map u.op s
  exact (congrArg (g.hom.app (op U)) hz).trans (hn.trans (congrArg (F.obj.map u.op) h))

private theorem sheafifyGlobal_restrict {T : TopCat.{0}} (U : Opens T) (n : ℕ)
    (a : (SingularCochainComplex ℚ T).X n) :
    (singularCochainSheaf ℚ T n).obj.map (homOfLE (le_top : U ≤ ⊤)).op
      ((singularGlobalComparison T).f n a) =
        sheafifyCochain (rawOfAbsolute U ⟨Subtype.val, continuous_subtype_val⟩ n a) := by
  rw [singularGlobalComparison_apply]
  change (singularCochainSheaf ℚ T n).obj.map (homOfLE (le_top : U ≤ ⊤)).op
    (sheafifyCochain (rawOfAbsolute ⊤ ⟨Subtype.val, continuous_subtype_val⟩ n a)) = _
  rw [sheafifyCochain_restrict]
  let ι : C(U, (⊤ : Opens T)) := subopen le_top
  let g : C((⊤ : Opens T), T) := ⟨Subtype.val, continuous_subtype_val⟩
  let b := rawOfAbsolute ⊤ g n a
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (rawContinuousPullback_open_inclusion T (homOfLE (le_top : U ≤ ⊤))) n) b
  exact congrArg (fun c : OpenCochains ℚ T (op U) n => sheafifyCochain c)
    (h.symm.trans (rawOfAbsolute_pullback ι g n a))

private theorem rawOfAbsolute_singularPullback {S X : TopCat.{0}} (V : Opens S)
    (z : C(S, X)) (n : ℕ) (c : (SingularCochainComplex ℚ X).X n) :
    rawOfAbsolute V ⟨Subtype.val, continuous_subtype_val⟩ n
        ((singularCochainComplexMap ℚ (TopCat.ofHom z)).f n c) =
      rawOfAbsolute V (z.comp ⟨Subtype.val, continuous_subtype_val⟩) n c := by
  let F := (singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)
  let v : C(V, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have h := F.map_comp (TopCat.ofHom v) (TopCat.ofHom z)
  apply LinearMap.ext
  intro x
  change Module.Dual ℚ ((SingularChainComplex ℚ X).X n) at c
  exact congrArg (fun k => c ((k.f n).hom x)) h.symm

private theorem restrict_negative_pullback {S X : TopCat.{0}} {V U : Opens S} {W Z : Opens X}
    (hv : V ≤ U) (hw : W ≤ Z) (f : C(U, Z)) (z : C(V, W))
    (h : f.comp (subopen (T := S) hv) = (subopen (T := X) hw).comp z)
    (b : (openRawSingularCochainComplex ℚ X Z).X 1) :
    (openRawSingularRestriction ℚ S (homOfLE hv)).f 1
        ((rawContinuousPullback S X U Z f).f 1 (-b)) =
      -((rawContinuousPullback S X V W z).f 1
        ((rawContinuousPullback X X W Z (subopen (T := X) hw)).f 1 b)) := by
  let i : C(V, U) := subopen (T := S) hv
  let j : C(W, Z) := subopen (T := X) hw
  let M := openRawSingularCochainComplex ℚ X Z
  let N := openRawSingularCochainComplex ℚ S V
  let a := (rawContinuousPullback S X U Z f).f 1 (-b)
  let R := rawContinuousPullback S X V W z
  let J := rawContinuousPullback X X W Z j
  have hi := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (rawContinuousPullback_open_inclusion S (homOfLE hv)) 1) a
  have hl := congrArg (fun m : M ⟶ N => m.f 1 (-b)) (rawPullback_comp i f)
  have hr := congrArg (fun m : M ⟶ N => m.f 1 (-b)) (rawPullback_comp z j)
  have he := congrArg (fun q : C(V, Z) => (rawContinuousPullback S X V Z q).f 1 (-b)) h
  have hneg := (ConcreteCategory.hom (J.f 1)).map_neg b
  exact hi.symm.trans (hl.symm.trans (he.trans (hr.trans
    ((congrArg (R.f 1) hneg).trans ((ConcreteCategory.hom (R.f 1)).map_neg _)))))

private theorem sheafify_zeroSection_differential {S X : TopCat.{0}} (V : Opens S) (W : Opens X)
    (z : C(S, X)) (f : C(V, W)) (hf : ∀ v : V, (f v : X) = z v.1)
    (b : (openRawSingularCochainComplex ℚ X W).X 1) (c : (SingularCochainComplex ℚ X).X 2)
    (hb : (openRawSingularCochainComplex ℚ X W).d 1 2 b =
      rawOfAbsolute W (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)) 2 c) :
    ((singularCochainSheafComplex ℚ S).d 1 2).hom.app (op V)
        (sheafifyCochain ((rawContinuousPullback S X V W f).f 1 (-b))) =
      -(((integerHomIso S).inv.app (singularCochainSheaf ℚ S 2))
        ((singularGlobalComparison S).f 2 ((singularCochainComplexMap ℚ (TopCat.ofHom z)).f 2 c))).hom.app (op V)
        ((toSheafify (Opens.grothendieckTopology S)
          ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (op V) ⟨1⟩) := by
  let u := openRawToSingularCochainSheafComplex ℚ S V
  let a := (rawContinuousPullback S X V W f).f 1 (-b)
  let g : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let v : C(V, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hh : g.comp f = z.comp v := ContinuousMap.ext hf
  have hdiff := rawPullback_neg_differential (S := S) (T := X) (X := X) f g b c hb
  let F := singularCochainSheaf ℚ S 2
  let c' := (singularCochainComplexMap ℚ (TopCat.ofHom z)).f 2 c
  let s := (singularGlobalComparison S).f 2 c'
  let t := rawOfAbsolute (S := S) (T := X) V (z.comp v) 2 c
  have hdc := hdiff.trans (congrArg (fun q : C(V, X) => -rawOfAbsolute V q 2 c) hh)
  have he := (generator_eval V F s).trans ((sheafifyGlobal_restrict V 2 c').trans
    (congrArg (fun q : OpenCochains ℚ S (op V) 2 => sheafifyCochain q)
      (rawOfAbsolute_singularPullback V z 2 c)))
  have hcomm := ConcreteCategory.congr_hom (u.comm 1 2) a
  have hneg := (ConcreteCategory.hom (u.f 2)).map_neg t
  exact hcomm.trans ((congrArg (u.f 2) hdc).trans
    (hneg.trans (congrArg (fun q : F.obj.obj (op V) => -q) he.symm)))

set_option maxHeartbeats 400000 in
/-- Simultaneously normalize the chart primitives on fibrewise radial edges and
restrict their negatives to the zero section.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3
and Theorem 11.30 (checked against source in the B1.2 specification). -/
theorem exists_compatible_logarithmic_zeroSection_primitives
    {B : Type} [TopologicalSpace B] [T2Space B]
    (hpara : ∀ U : Opens B, ParacompactSpace U)
    (hB : ∀ (x : B) (U : Opens B), x ∈ U →
      ∃ V : Opens B, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (E : I1ComplexBundle B 1) (D : LineBundleFrameCharts E)
    (c : (RelativeCochainComplex ℚ (TopPair.ofSubset
      (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ)).cycles 2)
    (hc : HasLineLogarithmicChartLifts E c) :
    let T := TopCat.of B
    let S := singularCochainSheafComplex ℚ T
    ∃ b : ∀ i, (S.X 1).obj.obj (Opposite.op (D.opens i)),
      (∀ i, (S.d 1 2).hom.app (Opposite.op (D.opens i)) (b i) =
        (-lineLogarithmicZeroSectionCocycle E c).hom.app (Opposite.op (D.opens i))
          ((toSheafify (Opens.grothendieckTopology T)
            ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app
              (Opposite.op (D.opens i)) ⟨1⟩)) ∧
      (∀ i k, (S.X 1).obj.map (homOfLE (inf_le_left : D.opens i ⊓ D.opens k ≤ D.opens i)).op (b i) -
          (S.X 1).obj.map (homOfLE (inf_le_right : D.opens i ⊓ D.opens k ≤ D.opens k)).op (b k) =
        (openRawToSingularCochainSheafComplex ℚ T (D.opens i ⊓ D.opens k)).f 1
          (logarithmicRawOneCochain T (D.opens i ⊓ D.opens k) (D.transition i k))) := by
  let T := TopCat.of B
  let X := i1_totalSpace 1 E.fibre
  let P := bundlePair E
  let cc : (SingularCochainComplex ℚ X).X 2 :=
    (HomologicalComplex.linearDualMap (relativeChainProjection ℚ P)).f 2
    ((RelativeCochainComplex ℚ P).iCycles 2 c)
  obtain ⟨b, hb, hd, hn⟩ := extract_chart_primitives D c hc
  let φ i := rawContinuousPullback T X (D.opens i) (chartOpen D i) (chartZeroSection D i)
  let a i := (φ i).f 1 (-b i)
  refine ⟨fun i => sheafifyCochain (a i), ?_, ?_⟩
  · intro i
    exact sheafify_zeroSection_differential (S := T) (X := X) (D.opens i) (chartOpen D i)
      (i1_zeroSection 1 E.fibre) (chartZeroSection D i) (fun _ => rfl) (b i) cc (hd i)
  · intro i k
    let V : Opens T := D.opens i ⊓ D.opens k
    let W : Opens X := chartOpen D i ⊓ chartOpen D k
    let hi : V ≤ D.opens i := inf_le_left
    let hk : V ≤ D.opens k := inf_le_right
    let wi : W ≤ chartOpen D i := inf_le_left
    let wk : W ≤ chartOpen D k := inf_le_right
    let li : C(V, D.opens i) := subopen (T := T) hi
    let lk : C(V, D.opens k) := subopen (T := T) hk
    let z₀ : C(V, X) := ⟨fun x => (i1_zeroSection 1 E.fibre) x,
      (i1_zeroSection 1 E.fibre).continuous.comp continuous_subtype_val⟩
    have hz (x : V) : z₀ x ∈ W :=
      ⟨(chartZeroSection D i (li x)).2, (chartZeroSection D k (lk x)).2⟩
    let z : C(V, W) := ⟨fun x => ⟨z₀ x, hz x⟩, z₀.continuous.subtype_mk hz⟩
    let R := rawContinuousPullback T X V W z
    have hres (j : D.Index) (hv : V ≤ D.opens j) (hw : W ≤ chartOpen D j) :
        (openRawSingularRestriction ℚ T (homOfLE hv)).f 1 (a j) =
          -(R.f 1 ((rawContinuousPullback X X W (chartOpen D j) (subopen (T := X) hw)).f 1 (b j))) :=
      restrict_negative_pullback (S := T) (X := X) hv hw (chartZeroSection D j) z
        (ContinuousMap.ext fun _ => Subtype.ext rfl) (b j)
    let u := (openRawToSingularCochainSheafComplex ℚ T V).f 1
    have hrestrict (j : D.Index) (hv : V ≤ D.opens j) (hw : W ≤ chartOpen D j) :=
      (sheafifyCochain_restrict (T := T) (n := 1) (homOfLE hv) (a j)).trans
        (congrArg u (hres j hv hw))
    refine (congrArg₂ (fun p q : (singularCochainSheaf ℚ T 1).obj.obj (op V) => p - q)
      (hrestrict i hi wi) (hrestrict k hk wk)).trans ?_
    let bi := (rawContinuousPullback X X W (chartOpen D i) (subopen (T := X) wi)).f 1 (b i)
    let bk := (rawContinuousPullback X X W (chartOpen D k) (subopen (T := X) wk)).f 1 (b k)
    let g := (D.transition i k).comp (overlapProjection D i k)
    have hg : g.comp z = D.transition i k := ContinuousMap.ext fun _ => rfl
    have hh : bk - bi = logarithmicRawOneCochain X W g := raw_overlap D i k b hb cc hd hn
    have hraw : -(R.f 1 bi) - -(R.f 1 bk) = logarithmicRawOneCochain T V (D.transition i k) :=
      (neg_sub_neg _ _).trans (((ConcreteCategory.hom (R.f 1)).map_sub bk bi).symm.trans
        ((congrArg (R.f 1) hh).trans ((logarithmicRawOneCochain_pullback T X V W z g).trans
          (congrArg (logarithmicRawOneCochain T V) hg))))
    exact ((ConcreteCategory.hom u).map_sub _ _).symm.trans (congrArg u hraw)

#print axioms exists_compatible_logarithmic_zeroSection_primitives

end HodgeLean.Foundations.Library.ChernWhitney.LogarithmicZeroSectionPrimitivesProofs
