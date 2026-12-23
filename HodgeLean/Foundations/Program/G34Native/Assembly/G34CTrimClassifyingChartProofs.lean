module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimClassifyingChartDefs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.HolomorphicInverse
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceBase
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme

/-! # Bodies for C1.3 C3b: affine coordinates from the C-trim charts

On a chart, the ordinary classifying point is the image of the complex point of `Spec B` at the
evaluation. That point is continuous in the period, and regular functions on `Spec B` evaluate
there as quotients of evaluations on principal opens, so they are holomorphic. The charts glue on
the period opens. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34CTrimClassifyingChartProofs

open G34PaperHmwc G34PaperModuliA2W G34PaperModuli

local notation "Model" => (Fin (4 ^ 2) → ℂ)

/-- The complex point of `Spec R` at a family of evaluations is continuous when every evaluation
is continuous.
Source: `ComplexPoint.continuous_affineSpecEquiv_symm` (HodgeConjecture at 2ead713). -/
theorem continuous_affineSpecEquiv_symm_comp {Z : Type} [TopologicalSpace Z] {R : Type}
    [CommRing R] [Algebra ℂ R] (q : Z → R →ₐ[ℂ] ℂ) (hq : ∀ r, Continuous fun z ↦ q z r) :
    Continuous fun z ↦ (ComplexPoint.affineSpecEquiv R).symm (q z) :=
  (ComplexPoint.continuous_affineSpecEquiv_symm R).comp (continuous_induced_rng.2 (continuous_pi hq))

/-- Regular functions on an open of `Spec R` evaluate holomorphically at the complex points of a
family of evaluations that are holomorphic: near each point the function is `a / f ^ k` on a
principal open, so its evaluation is `q a / (q f) ^ k` with `q f ≠ 0`. Source: Grauert–Remmert,
*Coherent Analytic Sheaves* (1984), §1.1.5 (quotients of holomorphic functions), citation not
checked against the text; `ComplexPoint.exists_evaluate_affine_basicOpen_eq_div`. -/
theorem isHolFun_evaluate_affineSpecEquiv_symm {Z : Type} [TopologicalSpace Z]
    (S : an_ReducedSpace Z) {V : Set Z} (hV : IsOpen V) {R : Type} [CommRing R] [Algebra ℂ R]
    (q : V → R →ₐ[ℂ] ℂ) (hq : ∀ r, S.IsHolFun fun z ↦ q z r)
    (W : (coefficientSpec R).left.Opens) (t : Γ((coefficientSpec R).left, W))
    (hW : ∀ z, (ComplexPoint.affineSpecEquiv R).symm (q z) ∈ Point.overOpen W) :
    S.IsHolFun fun z ↦ Point.evaluate W t ((ComplexPoint.affineSpecEquiv R).symm (q z)) := by
  apply SingularCycles.holFun_of_local S
  intro x
  have : IsAffine (coefficientSpec R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  obtain ⟨f, hfW, hxf⟩ := (isAffineOpen_top (coefficientSpec R).left).exists_basicOpen_le
    (V := W) ⟨((ComplexPoint.affineSpecEquiv R).symm (q x)).underlying, hW x⟩ trivial
  obtain ⟨k, a, hka⟩ := ComplexPoint.exists_evaluate_affine_basicOpen_eq_div (X := coefficientSpec R) f
    ((coefficientSpec R).left.presheaf.map (homOfLE hfW).op t)
  let f' := (Scheme.ΓSpecIso (CommRingCat.of R)).hom f
  let a' := (Scheme.ΓSpecIso (CommRingCat.of R)).hom a
  have hmem : ∀ φ : R →ₐ[ℂ] ℂ, (ComplexPoint.affineSpecEquiv R).symm φ ∈
      Point.overOpen ((coefficientSpec R).left.basicOpen f) ↔ φ f' ≠ 0 := by
    intro φ
    have h := Point.mem_overOpen_basicOpen_iff_isUnit_evaluate (X := coefficientSpec R) f
      ((ComplexPoint.affineSpecEquiv R).symm φ) trivial
    rw [ComplexPoint.evaluate_affineSpecEquiv_symm_top, isUnit_iff_ne_zero] at h
    exact h
  let O : Set Z := Subtype.val '' {z : V | q z f' ≠ 0}
  have hO : IsOpen O := hV.isOpenMap_subtype_val _
    (isOpen_ne_fun (anb_isHolFun_continuous S.atlas (hq f')) continuous_const)
  have hOV : O ⊆ V := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  refine ⟨O, hOV, hO, ⟨x, (hmem _).1 hxf, rfl⟩, ?_⟩
  let qO : O → R →ₐ[ℂ] ℂ := fun y ↦ q ⟨y, hOV y.2⟩
  have hqO : ∀ r, S.IsHolFun fun y ↦ qO y r := fun r ↦ anb_isHolFun_restrict S.atlas hOV (hq r)
  have hne : ∀ y : O, qO y f' ≠ 0 := by
    rintro ⟨_, ⟨z, hz, rfl⟩⟩
    exact hz
  have hp : ∀ (i : Fin 2) (v : Fin 2 → ℂ), AnalyticAt ℂ (fun v : Fin 2 → ℂ ↦ v i) v := fun i v ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt v
  have key := SingularCycles.holFun_analytic_comp S (fun y : O ↦ fun j : Fin 2 ↦ qO y (![a', f'] j))
    (fun j ↦ hqO _) (fun v : Fin 2 → ℂ ↦ v 0 / v 1 ^ k)
    (fun y ↦ (hp 0 _).fun_div ((hp 1 _).fun_pow k) (pow_ne_zero k (hne y)))
  have hfun : (fun y : O ↦ Point.evaluate W t ((ComplexPoint.affineSpecEquiv R).symm (qO y))) =
      fun y : O ↦ (fun v : Fin 2 → ℂ ↦ v 0 / v 1 ^ k) (fun j : Fin 2 ↦ qO y (![a', f'] j)) := by
    funext y
    have hy := (hmem (qO y)).2 (hne y)
    refine ((Point.evaluate_res (X := coefficientSpec R) hfW t _ hy).trans (hka _ hy)).trans ?_
    rw [ComplexPoint.evaluate_affineSpecEquiv_symm_top, ComplexPoint.evaluate_affineSpecEquiv_symm_top]
    rfl
  change S.IsHolFun (fun y : O ↦ Point.evaluate W t ((ComplexPoint.affineSpecEquiv R).symm (qO y)))
  rw [hfun]
  exact key

/-- The ordinary classifying point of the marked fibre at `m` in the chosen presentation.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150), checked against
source. -/
def ordinaryPoint {n : ℕ} (D : MarkedFibres n) (hn : 3 ≤ n) (m : wtr_Domain 4) :
    ComplexPoint (Over.mk (g34ChosenOrdinaryModel n hn).πM) :=
  Over.homMk ((g34ChosenOrdinaryModel n hn).pt ℂ (𝟙 _) (objPair D.obj D.thetaType D.w m).1).1
    ((g34ChosenOrdinaryModel n hn).pt ℂ (𝟙 _) (objPair D.obj D.thetaType D.w m).1).2

/-- The classifying map `Spec B → M` of the family of a chart in the chosen presentation.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150), checked against
source. -/
def chartModelMap {n : ℕ} {D : MarkedFibres n} {b : wtr_Domain 4} (C : CTrimClassifyingChart D b) :
    coefficientSpec C.B ⟶ Over.mk (g34ChosenOrdinaryModel n C.hn).πM :=
  Over.homMk ((g34ChosenOrdinaryModel n C.hn).pt C.B (coefficientSpec C.B).hom C.u).1
    ((g34ChosenOrdinaryModel n C.hn).pt C.B (coefficientSpec C.B).hom C.u).2

/-- On a chart, the ordinary classifying point is the image of the complex point of `Spec B` at the
evaluation (the `ordinary` field).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6 (thm:transfer, TeX line 371), checked against
source. -/
theorem ordinaryPoint_eq_map {n : ℕ} {D : MarkedFibres n} {b : wtr_Domain 4}
    (C : CTrimClassifyingChart D b) (w : wtr_Domain 4) (hw : w ∈ C.U) :
    ordinaryPoint D C.hn w =
      Point.map (chartModelMap C) ((ComplexPoint.affineSpecEquiv C.B).symm (C.q ⟨w, hw⟩)) :=
  Over.OverMorphism.ext (C.ordinary ⟨w, hw⟩)

/-- The ordinary classifying point is continuous on the open of a chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6 (TeX line 369), checked against source. -/
theorem continuousOn_ordinaryPoint {n : ℕ} {D : MarkedFibres n} {b : wtr_Domain 4}
    (C : CTrimClassifyingChart D b) : ContinuousOn (ordinaryPoint D C.hn) C.U := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h : (fun w : (C.U : Set (wtr_Domain 4)) ↦ ordinaryPoint D C.hn w) =
      fun w ↦ Point.map (chartModelMap C) ((ComplexPoint.affineSpecEquiv C.B).symm (C.q w)) :=
    funext fun w ↦ ordinaryPoint_eq_map C w.1 w.2
  change Continuous (fun w : (C.U : Set (wtr_Domain 4)) ↦ ordinaryPoint D C.hn w)
  rw [h]
  exact (Point.continuous_map _).comp (continuous_affineSpecEquiv_symm_comp _ fun r ↦
    anb_isHolFun_continuous (an_manifoldSpace Model (wtr_Domain 4)).atlas (C.holomorphic r))

/-- Body of C3b. -/
theorem g34ClassifyingAffineCoordinates_of_cTrimCharts_aux {n : ℕ} (D : MarkedFibres n)
    (hn : 3 ≤ n) (hchart : ∀ b : wtr_Domain 4, Nonempty (CTrimClassifyingChart D b)) :
    g34ClassifyingAffineCoordinates_target n hn := by
  let Mo := g34ChosenOrdinaryModel n hn
  have : LocallyOfFinitePresentation Mo.πM := Mo.finitePresentation
  let C : ∀ b, CTrimClassifyingChart D b := fun b ↦ (hchart b).some
  have hc : Continuous (ordinaryPoint D hn) := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    exact (continuousOn_ordinaryPoint (C x)).continuousAt ((C x).U.isOpen.mem_nhds (C x).mem)
  refine ⟨Mo.M, Mo.πM, Mo.pt, (inferInstance : LocallyOfFiniteType Mo.πM), Mo.quasiCompact,
    Mo.separated, g34ChosenOrdinaryModel_isFineModuli n hn, ordinaryPoint D hn, hc, ?_,
    fun m ↦ ⟨(objPair D.obj D.thetaType D.w m).1, rfl, ⟨D.objIso m⟩⟩⟩
  intro V _ a
  apply SingularCycles.holFun_of_local
  intro x
  let Cx := C x.1
  let O : Set (wtr_Domain 4) := (Cx.U : Set (wtr_Domain 4)) ∩ ordinaryPoint D hn ⁻¹' Point.overOpen V
  have hO : IsOpen O := Cx.U.isOpen.inter ((Point.isOpen_overOpen V).preimage hc)
  have hOU : O ⊆ Cx.U := fun y hy ↦ hy.1
  refine ⟨O, fun y hy ↦ hy.2, hO, ⟨Cx.mem, x.2⟩, ?_⟩
  have hW : ∀ y : O, (ComplexPoint.affineSpecEquiv Cx.B).symm (Cx.q ⟨y.1, y.2.1⟩) ∈
      Point.overOpen ((chartModelMap Cx).left ⁻¹ᵁ V) := by
    intro y
    have h := y.2.2
    rw [Set.mem_preimage, ordinaryPoint_eq_map Cx y.1 y.2.1, Point.mem_overOpen_map_iff] at h
    exact h
  have key := isHolFun_evaluate_affineSpecEquiv_symm (an_manifoldSpace Model (wtr_Domain 4)) hO
    (fun y : O ↦ Cx.q ⟨y.1, y.2.1⟩)
    (fun r ↦ anb_isHolFun_restrict (an_manifoldSpace Model (wtr_Domain 4)).atlas hOU
      (Cx.holomorphic r))
    _ ((chartModelMap Cx).left.app V a) hW
  have hfun : (fun y : O ↦ Point.evaluate ((chartModelMap Cx).left ⁻¹ᵁ V)
      ((chartModelMap Cx).left.app V a) ((ComplexPoint.affineSpecEquiv Cx.B).symm (Cx.q ⟨y.1, y.2.1⟩))) =
      fun y : O ↦ Point.evaluate V a (ordinaryPoint D hn y.1) := by
    funext y
    rw [ordinaryPoint_eq_map Cx y.1 y.2.1, Point.evaluate_map]
  rw [hfun] at key
  exact key

#print axioms continuous_affineSpecEquiv_symm_comp
#print axioms isHolFun_evaluate_affineSpecEquiv_symm
#print axioms ordinaryPoint_eq_map
#print axioms continuousOn_ordinaryPoint
#print axioms g34ClassifyingAffineCoordinates_of_cTrimCharts_aux

end HodgeLean.Foundations.Program.G34Native.G34CTrimClassifyingChartProofs
