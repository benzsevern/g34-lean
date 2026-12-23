module

public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian8CurvatureDefs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Analysis.Analytic.Polynomial
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian7Proofs
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.AppellHumbert
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace HodgeLean.Adapters

/-- Differentiating a local left inverse makes the chart differential injective.
Source: the chain rule and the closed-immersion local section-lifting theorem. -/
theorem bh8_injective_fderiv_closedImmersion
    (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
    [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
    [IsClosedImmersion i.left] (z : ComplexPoint Y) :
    Function.Injective (fderiv ℂ (inclusionInComplexCharts X Y i m d z)
      (localChart Y m z z)) := by
  obtain ⟨P, hP⟩ := exists_leftInverse_fderiv_inclusionInComplexCharts X Y i m d z
  intro v w hvw
  have hv := congrArg (fun T : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) ↦ T v) hP
  have hw := congrArg (fun T : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) ↦ T w) hP
  exact hv.symm.trans ((congrArg P hvw).trans hw)

/-- A normalized homogeneous lift with injective differential is immersive modulo its radial line.
Source: Griffiths--Harris, Chapter 0, standard affine coordinates on projective space. -/
theorem bh8_radial_immersion_of_normalized
    {n N : ℕ} {s : (Fin n → ℂ) → (Fin (N + 1) → ℂ)} {z : Fin n → ℂ}
    (hs : DifferentiableAt ℂ s z) (k : Fin (N + 1))
    (hk : ∀ᶠ w in 𝓝 z, s w k = 1)
    (hi : Function.Injective (fderiv ℂ s z))
    (v : Fin n → ℂ) (c : ℂ) (h : fderiv ℂ s z v = c • s z) : v = 0 := by
  have hd : fderiv ℂ (fun w ↦ s w k) z = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hk, fderiv_const_apply]
  have hdv : (fderiv ℂ s z v) k = 0 := by
    have he := congrArg (fun T : (Fin n → ℂ) →L[ℂ] ℂ ↦ T v) hd
    rw [fderiv_apply hs] at he
    exact he
  have hc : c = 0 := by
    have he := congrFun h k
    simpa only [hdv, Pi.smul_apply, smul_eq_mul, hk.self_of_nhds, mul_one] using he.symm
  apply hi
  simpa only [hc, zero_smul, map_zero] using h

/-- Two analytic nonvanishing lifts that are locally proportional differ by an analytic unit.
Source: Griffiths--Harris, Chapter 0, transition functions in homogeneous coordinates. -/
theorem bh8_analytic_unit_of_proportional
    {n N : ℕ} {s t : (Fin n → ℂ) → (Fin (N + 1) → ℂ)} {z : Fin n → ℂ}
    (hs : AnalyticAt ℂ s z) (ht : AnalyticAt ℂ t z)
    (hs0 : s z ≠ 0) (ht0 : t z ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, ∃ c : ℂ, t w = c • s w) :
    ∃ u : (Fin n → ℂ) → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, t w = u w • s w := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s z k ≠ 0 := by
    by_contra hn
    apply hs0
    ext k
    exact not_not.mp (fun hk ↦ hn ⟨k, hk⟩)
  have hsk : AnalyticAt ℂ (fun w ↦ s w k) z :=
    analyticAt_pi_iff.mp hs k
  have htk : AnalyticAt ℂ (fun w ↦ t w k) z :=
    analyticAt_pi_iff.mp ht k
  have he : ∀ᶠ w in 𝓝 z, t w = (t w k / s w k) • s w := by
    filter_upwards [h, hsk.continuousAt.eventually_ne hk] with w hw hkw
    obtain ⟨c, hc⟩ := hw
    rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hkw]
  refine ⟨fun w ↦ t w k / s w k, htk.div hsk hk, ?_, he⟩
  intro hu
  change t z k / s z k = 0 at hu
  apply ht0
  exact he.self_of_nhds.trans (by rw [hu, zero_smul])

open scoped Manifold in
/-- The uniformization is analytic in the smooth coordinate chart centered at its value.
Source: Birkenhake--Lange, section 1.1; `spec_contMDiff_complexExponential`. -/
theorem bh8_analyticAt_abelianExp_chart (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (z : Fin (dim X.left) → ℂ) :
    AnalyticAt ℂ (fun w ↦ localChart X (dim X.left) (abelianExp X z) (abelianExp X w)) z := by
  let : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  have h := (spec_contMDiff_complexExponential X (dim X.left) z)
  rw [contMDiffAt_iff] at h
  have hc := h.2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
    Set.range_id, id_eq] at hc
  exact (contDiffWithinAt_univ.mp hc).analyticAt

/-- Regular functions on an algebraic open pull back to analytic functions on the universal cover.
Source: regular-function evaluation in smooth coordinates and Birkenhake--Lange, section 1.1. -/
theorem bh8_analyticAt_evaluate_abelianExp
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (V : X.left.Opens) (s : Γ(X.left, V))
    (z : Fin (dim X.left) → ℂ) (hz : abelianExp X z ∈ Point.overOpen V) :
    AnalyticAt ℂ (fun w ↦ Point.evaluate V s (abelianExp X w)) z := by
  let e := localChart X (dim X.left) (abelianExp X z)
  have hzE : abelianExp X z ∈ e.source := mem_localChart_source X _ _
  have ha := analyticAt_localChart_symm_evaluate X (dim X.left) (abelianExp X z)
    (e.map_source hzE) V s (by rw [e.left_inv hzE]; exact hz)
  have hc := ha.comp (f := fun w ↦ e (abelianExp X w))
    (bh8_analyticAt_abelianExp_chart X z)
  apply hc.congr
  have he : ∀ᶠ w in 𝓝 z, abelianExp X w ∈ e.source :=
    (continuous_abelianExp X).continuousAt (e.open_source.mem_nhds hzE)
  filter_upwards [he] with w hw
  exact congrArg (Point.evaluate V s) (e.left_inv hw)

/-- Global regular functions on affine space are analytic in the usual vector coordinates.
Source: polynomial evaluation and the affine-space global-sections isomorphism. -/
theorem bh8_analyticAt_affine_evaluate_top {n : ℕ}
    (s : Γ(complexAffineSpace (Fin n), ⊤)) (z : Fin n → ℂ) :
    AnalyticAt ℂ (fun v ↦ Point.evaluate ⊤ s ((affineSpaceEquiv (Fin n)).symm v)) z := by
  simpa only [evaluate_affineSpaceEquiv_symm_top, ContinuousLinearMap.id_apply] using
    AnalyticOnNhd.eval_continuousLinearMap
      (ContinuousLinearMap.id ℂ (Fin n → ℂ)) (affineGlobalPolynomial s) z (mem_univ z)

/-- Local regular functions on affine space are analytic wherever they are defined.
Source: localization on principal affine opens expresses regular functions as polynomial ratios. -/
theorem bh8_analyticAt_affine_evaluate {n : ℕ}
    (V : (complexAffineSpace (Fin n)).Opens) (s : Γ(complexAffineSpace (Fin n), V))
    (z : Fin n → ℂ) (hz : (affineSpaceEquiv (Fin n)).symm z ∈ Point.overOpen V) :
    AnalyticAt ℂ (fun v ↦ Point.evaluate V s ((affineSpaceEquiv (Fin n)).symm v)) z := by
  let Y := complexAffineSpace (Fin n)
  let e := (affineSpaceEquiv (Fin n)).symm
  obtain ⟨f, hfV, hzf⟩ := (isAffineOpen_top Y).exists_basicOpen_le
    ⟨(e z).underlying, hz⟩ trivial
  let t := Y.presheaf.map (homOfLE hfV).op s
  obtain ⟨k, a, ha⟩ := Point.exists_evaluate_basicOpen_eq_div
    (X := Over.mk (Y ↘ Spec ↧ℂ)) (isAffineOpen_top Y) f t
  have hf0 : Point.evaluate ⊤ f (e z) ≠ 0 :=
    (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
      (X := Over.mk (Y ↘ Spec ↧ℂ)) (U := ⊤) f (e z) trivial).mp hzf
  have hrat := (bh8_analyticAt_affine_evaluate_top a z).div
    ((bh8_analyticAt_affine_evaluate_top f z).pow k) (pow_ne_zero k hf0)
  apply hrat.congr
  have hn : ∀ᶠ v in 𝓝 z, e v ∈ Point.overOpen (Y.basicOpen f) :=
    (isOpen_affineSpaceEquiv_symm_preimage_overOpen_basicOpen f).mem_nhds hzf
  filter_upwards [hn] with v hv
  exact ((Point.evaluate_res hfV s (e v) hv).trans (ha (e v) hv)).symm

attribute [local instance] MvPolynomial.gradedAlgebra in
open ComplexProjectiveSpace in
/-- Equal scheme-theoretic projective points have proportional homogeneous coordinates.
Source: equality of coordinate ratios on a common standard projective chart. -/
theorem bh8_projective_coordinates_proportional {N : ℕ}
    (v w : CoordinateSpace N) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : vectorToComplexPoint v hv = vectorToComplexPoint w hw) :
    ∃ c : ℂ, w = c • v := by
  let i := coordinateIndex v hv
  have hvi : v i ≠ 0 := coordinateIndex_ne_zero v hv
  have hp : chartIntegralProj v hv = chartIntegralProj w hw := by
    have he := congrArg (fun z ↦ z.left ≫ Limits.pullback.snd
      (Limits.terminal.from (Spec ↧ℂ))
      (Limits.terminal.from (Proj (UniversalGrading N)))) h
    change vectorToProjectiveSpace v hv ≫ _ = vectorToProjectiveSpace w hw ≫ _ at he
    simpa only [vectorToProjectiveSpace_toProj] using he
  have hwi : w i ≠ 0 := by
    intro hwi
    have he := congrArg (fun f : Spec ↧ℂ ⟶ Proj (UniversalGrading N) ↦
      f ⁻¹ᵁ Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i)) hp
    rw [chartIntegralProj_preimage_basicOpen v hv _ zero_lt_one
        (MvPolynomial.isHomogeneous_X _ _),
      chartIntegralProj_preimage_basicOpen w hw _ zero_lt_one
        (MvPolynomial.isHomogeneous_X _ _)] at he
    simp only [coordinateEvaluationHom_X, ite_eq_right hvi, ite_eq_left hwi] at he
    have hf := congrArg (fun U : (Spec ↧ℂ).Opens ↦ IsLocalRing.closedPoint ℂ ∈ U) he
    exact (Eq.mp hf trivial)
  rw [chartIntegralProj_eq_chartIntegralProjAt v hv i hvi,
    chartIntegralProj_eq_chartIntegralProjAt w hw i hwi] at hp
  unfold chartIntegralProjAt at hp
  let : IsOpenImmersion (Proj.awayι (UniversalGrading N) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one) :=
    Proj.instIsOpenImmersionAwayι _ _ _ _
  have he := Spec.map_injective ((cancel_mono
    (Proj.awayι (UniversalGrading N) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one)).mp hp)
  refine ⟨w i / v i, ?_⟩
  ext j
  have hj := congrArg (fun f ↦ f.hom (chartCoordinate i j)) he
  change awayCoordinateEvaluation v i hvi (chartCoordinate i j) =
    awayCoordinateEvaluation w i hwi (chartCoordinate i j) at hj
  unfold chartCoordinate at hj
  rw [awayCoordinateEvaluation_mk (hr := MvPolynomial.isHomogeneous_X (ULift ℤ) j),
    awayCoordinateEvaluation_mk (hr := MvPolynomial.isHomogeneous_X (ULift ℤ) j)] at hj
  simp only [coordinateEvaluationHom_X, pow_one] at hj
  change w j = (w i / v i) * v j
  field_simp at hj ⊢
  linear_combination -hj

open ComplexProjectiveSpace in
/-- Analytic representatives of the same projective scheme point differ by an analytic unit.
Source: homogeneous coordinate ratios on standard projective charts. -/
theorem bh8_projective_lift_transition
    {n N : ℕ} {s t : (Fin n → ℂ) → CoordinateSpace N} {z : Fin n → ℂ}
    (hs : AnalyticAt ℂ s z) (ht : AnalyticAt ℂ t z)
    (hs0 : s z ≠ 0) (ht0 : t z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, ∃ (hsw : s w ≠ 0) (htw : t w ≠ 0),
      vectorToComplexPoint (s w) hsw = vectorToComplexPoint (t w) htw) :
    ∃ u : (Fin n → ℂ) → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, t w = u w • s w := by
  apply bh8_analytic_unit_of_proportional hs ht hs0 ht0
  filter_upwards [he] with w hw
  obtain ⟨hsw, htw, hw⟩ := hw
  exact bh8_projective_coordinates_proportional (s w) (t w) hsw htw hw

/-- A zero-dimensional vector space has a constant nonzero homogeneous lift.
Source: the unique map to projective zero-space. -/
theorem bh8_projectiveAtlas_of_zero_dimension
    (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ)) (hn : n = 0) :
    Nonempty (bh8_ProjectiveAtlas n Λ) := by
  subst n
  refine ⟨{ N := 0
            U := fun _ ↦ univ
            s := fun _ _ _ ↦ 1
            open_U := fun _ ↦ isOpen_univ
            anchor := fun _ ↦ mem_univ _
            analytic := fun _ _ _ ↦ analyticAt_const
            nonzero := ?_
            immersion := ?_
            transition := ?_ }⟩
  · intro p z hz he
    exact one_ne_zero (congrFun he 0)
  · intro p z hz v c he
    exact Subsingleton.elim v 0
  · intro l p q z hz hzl
    refine ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, ?_⟩
    filter_upwards with w
    exact (one_smul ℂ (fun _ : Fin 1 ↦ (1 : ℂ))).symm

open scoped Manifold in
/-- The uniformization has injective differential in the smooth chart centered at its value.
Source: Birkenhake--Lange, section 1.1; `spec_isInvertible_mfderiv_complexExponential`. -/
theorem bh8_injective_fderiv_abelianExp_chart (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (z : Fin (dim X.left) → ℂ) :
    Function.Injective (fderiv ℂ
      (fun w ↦ localChart X (dim X.left) (abelianExp X z) (abelianExp X w)) z) := by
  let : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  have hi := spec_isInvertible_mfderiv_complexExponential X (dim X.left) z
  have hd := spec_mdifferentiable_complexExponential X (dim X.left) z
  rw [hd.mfderiv_abuse] at hi
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
    Set.range_id, id_eq, fderivWithin_univ] at hi
  obtain ⟨e, he⟩ := hi
  change e.toContinuousLinearMap = fderiv ℂ
    (fun w ↦ localChart X (dim X.left) (abelianExp X z) (abelianExp X w)) z at he
  rw [← he]
  exact e.injective

attribute [local instance] MvPolynomial.gradedAlgebra in
open ComplexProjectiveSpace in
/-- Pulling back the standard projective coordinate ratios gives analytic normalized vectors.
Source: Griffiths--Harris, Chapter 0, standard affine charts of projective space. -/
theorem bh8_analytic_normalized_projective_coordinates
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] {N : ℕ}
    (q : X.left ⟶ Proj (UniversalGrading N)) (i : Fin (N + 1))
    (z : Fin (dim X.left) → ℂ)
    (hz : abelianExp X z ∈ Point.overOpen
      (q ⁻¹ᵁ Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i))) :
    let U := Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i)
    let s := fun w j ↦ Point.evaluate (q ⁻¹ᵁ U)
      (q.app U ((Proj.awayToSection (UniversalGrading N) (MvPolynomial.X i))
        (chartCoordinate i j))) (abelianExp X w)
    AnalyticAt ℂ s z ∧ s z i = 1 ∧ s z ≠ 0 := by
  dsimp only
  refine ⟨AnalyticAt.pi (fun j ↦ bh8_analyticAt_evaluate_abelianExp X _ _ z hz), ?_⟩
  have hi : Point.evaluate (q ⁻¹ᵁ Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i))
      (q.app _ ((Proj.awayToSection (UniversalGrading N) (MvPolynomial.X i))
        (chartCoordinate i i))) (abelianExp X z) = 1 := by
    rw [chartCoordinate_self, map_one, map_one]
    rw [Point.evaluate, dite_eq_left (show (abelianExp X z).underlying ∈
      q ⁻¹ᵁ Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i) from hz), map_one, map_one]
  exact ⟨hi, fun h ↦ one_ne_zero (hi.symm.trans (congrFun h i))⟩

open ComplexProjectiveSpace in
/-- Local lifts of a periodic projective map have analytic unit transitions under periods.
Source: Griffiths--Harris, Chapter 0, changes of homogeneous coordinates. -/
theorem bh8_periodic_projective_lift_transition
    {n N : ℕ} (Λ : Submodule ℤ (Fin n → ℂ))
    (f : (Fin n → ℂ) → ComplexPoint
      (Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) (Spec ↧ℂ))))
    (hf : ∀ (l : Λ) w, f (w + l) = f w)
    {U V : Set (Fin n → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (s t : (Fin n → ℂ) → CoordinateSpace N)
    (hs : AnalyticOnNhd ℂ s U) (ht : AnalyticOnNhd ℂ t V)
    (hs0 : ∀ w ∈ U, s w ≠ 0) (ht0 : ∀ w ∈ V, t w ≠ 0)
    (hsf : ∀ w (hw : w ∈ U), vectorToComplexPoint (s w) (hs0 w hw) = f w)
    (htf : ∀ w (hw : w ∈ V), vectorToComplexPoint (t w) (ht0 w hw) = f w)
    (l : Λ) (z : Fin n → ℂ) (hz : z ∈ U) (hzl : z + l ∈ V) :
    ∃ u : (Fin n → ℂ) → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, t (w + l) = u w • s w := by
  apply bh8_projective_lift_transition (hs z hz)
    ((ht (z + l) hzl).comp (f := fun w ↦ w + (l : Fin n → ℂ))
      (analyticAt_id.add analyticAt_const))
    (hs0 z hz) (ht0 (z + l) hzl)
  have hn : ∀ᶠ w in 𝓝 z, w + (l : Fin n → ℂ) ∈ V :=
    (continuous_id.add continuous_const).continuousAt (hV.mem_nhds hzl)
  filter_upwards [hU.mem_nhds hz, hn] with w hw hwl
  exact ⟨hs0 w hw, ht0 (w + l) hwl, (hsf w hw).trans
    ((hf l w).symm.trans (htf (w + l) hwl).symm)⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
open ComplexProjectiveSpace in
/-- Evaluation of the standard chart ring reconstructs the original projective point.
Source: the affine chart isomorphism for Proj and the local-ring description of scheme points. -/
theorem bh8_projective_chart_evaluation_recovers_point {N : ℕ}
    (q : Spec ↧ℂ ⟶ Proj (UniversalGrading N)) (i : Fin (N + 1))
    (hq : q (IsLocalRing.closedPoint ℂ) ∈
      Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i)) :
    Spec.map (Proj.awayToSection (UniversalGrading N) (MvPolynomial.X i) ≫
      (Proj (UniversalGrading N)).presheaf.germ _ _ hq ≫
      Scheme.stalkClosedPointTo q) ≫
      Proj.awayι (UniversalGrading N) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X _ _) zero_lt_one = q := by
  let U := Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i)
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    ← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ U _ hq]
  change Spec.map (Scheme.stalkClosedPointTo q) ≫
    U.fromSpecStalkOfMem _ hq ≫
    (Proj.basicOpenIsoSpec (UniversalGrading N) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one).hom ≫ _ = q
  simp only [Proj.awayι, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk q

attribute [local instance] MvPolynomial.gradedAlgebra in
open ComplexProjectiveSpace in
/-- The pulled-back regular coordinate ratios represent the original projective point.
Source: standard projective charts and functoriality of evaluation of regular functions. -/
theorem bh8_pullback_projective_coordinates_represent
    (X : Over (Spec ↧ℂ)) {N : ℕ}
    (q : X.left ⟶ Proj (UniversalGrading N)) (i : Fin (N + 1))
    (z : ComplexPoint X)
    (hz : z ∈ Point.overOpen
      (q ⁻¹ᵁ Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i))) :
    let U := Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i)
    let v := fun j ↦ Point.evaluate (q ⁻¹ᵁ U)
      (q.app U ((Proj.awayToSection (UniversalGrading N) (MvPolynomial.X i))
        (chartCoordinate i j))) z
    ∃ hv : v ≠ 0, chartIntegralProj v hv = z.left ≫ q := by
  let U := Proj.basicOpen (UniversalGrading N) (MvPolynomial.X i)
  let φ := Proj.awayToSection (UniversalGrading N) (MvPolynomial.X i) ≫
    (Proj (UniversalGrading N)).presheaf.germ U _ hz ≫
    Scheme.stalkClosedPointTo (z.left ≫ q)
  have he (j : Fin (N + 1)) :
      Point.evaluate (q ⁻¹ᵁ U)
        (q.app U ((Proj.awayToSection (UniversalGrading N) (MvPolynomial.X i))
          (chartCoordinate i j))) z = vectorOfAwayRingHom i φ.hom j := by
    rw [Point.evaluate, dite_eq_left (show z.underlying ∈ q ⁻¹ᵁ U from hz)]
    change _ = φ.hom (chartCoordinate i j)
    dsimp only [φ, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [Scheme.stalkClosedPointTo_comp]
    exact congrArg (fun r ↦ z.stalkHom r)
      (q.germ_stalkMap_apply U z.underlying hz
        ((Proj.awayToSection (UniversalGrading N) (MvPolynomial.X i))
          (chartCoordinate i j))).symm
  dsimp only
  rw [funext he]
  refine ⟨vectorOfAwayRingHom_ne_zero i φ.hom, ?_⟩
  rw [chartIntegralProj_eq_chartIntegralProjAt _ _ i
    ((vectorOfAwayRingHom_self i φ.hom).trans_ne one_ne_zero)]
  unfold chartIntegralProjAt
  rw [awayCoordinateEvaluation_vectorOfAwayRingHom]
  exact bh8_projective_chart_evaluation_recovers_point (z.left ≫ q) i hz

open ComplexProjectiveSpace in
/-- Normalized homogeneous vectors are unchanged by the standard affine chart parametrization.
Source: the coordinate-ratio formula for the standard projective chart. -/
theorem bh8_chartAffine_normalized {N : ℕ} (i : Fin (N + 1))
    (v : CoordinateSpace N) (hi : v i = 1) (hv : v ≠ 0) :
    chartAffineComplexPointMap i ((affineSpaceEquiv (Fin (N + 1))).symm v) =
      vectorToComplexPoint v hv := by
  simpa only [vectorChartToAffinePoint, Function.comp_apply, vectorChartRatios,
    hi, inv_one, one_smul] using
    chartVectorToComplexPoint_eq i ⟨v, hi.trans_ne one_ne_zero⟩

open ComplexProjectiveSpace in
/-- Regular functions pulled back through a standard projective chart are analytic.
Source: analyticity of regular functions on affine complex space. -/
theorem bh8_analyticAt_evaluate_projective_chart {N : ℕ} (i : Fin (N + 1))
    (V : (ProjectiveSpace (Fin (N + 1)) (Spec ↧ℂ)).Opens)
    (r : Γ(ProjectiveSpace (Fin (N + 1)) (Spec ↧ℂ), V))
    (v : CoordinateSpace N)
    (hv : chartAffineComplexPointMap i ((affineSpaceEquiv (Fin (N + 1))).symm v)
      ∈ Point.overOpen V) :
    AnalyticAt ℂ (fun w ↦ Point.evaluate V r
      (chartAffineComplexPointMap i ((affineSpaceEquiv (Fin (N + 1))).symm w))) v := by
  let a : Over.mk (complexAffineSpace (Fin (N + 1)) ↘ Spec ↧ℂ) ⟶
      Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) (Spec ↧ℂ)) :=
    Over.homMk (chartAffineToProjectiveSpace i) (chartAffineToProjectiveSpace_over i)
  change AnalyticAt ℂ (fun w ↦ Point.evaluate V r
    (Point.map a ((affineSpaceEquiv (Fin (N + 1))).symm w))) v
  simp_rw [Point.evaluate_map]
  exact bh8_analyticAt_affine_evaluate (a.left ⁻¹ᵁ V) (a.left.app V r) v hv

open ComplexProjectiveSpace in
/-- A local lift of a projective closed immersion of the abelian cover has injective differential.
Source: lifting regular coordinates through a closed immersion and the analytic chain rule. -/
theorem bh8_injective_fderiv_projective_lift
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (P : ProjectiveSpace.Presentation X.hom)
    (i : Fin (P.ambientDimension + 1))
    (s : (Fin (dim X.left) → ℂ) → CoordinateSpace P.ambientDimension)
    (z : Fin (dim X.left) → ℂ) (hs : AnalyticAt ℂ s z)
    (he : ∀ᶠ w in 𝓝 z,
      chartAffineComplexPointMap i
          ((affineSpaceEquiv (Fin (P.ambientDimension + 1))).symm (s w)) =
        Point.map P.overImmersion (abelianExp X w)) :
    Function.Injective (fderiv ℂ s z) := by
  let D := localEtaleCoordinates X (dim X.left) (abelianExp X z)
  have hzD : (abelianExp X z).underlying ∈ D.ambientCoordinateOpen := by
    simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen, Scheme.Opens.ι_image_top,
      Point.overOpen, Set.mem_ofPred_eq] using
      mem_localEtaleCoordinates X (dim X.left) (abelianExp X z)
  let : IsClosedImmersion P.immersion := P.isClosedImmersion
  obtain ⟨V, _, hVD, hzV, r, hr⟩ := P.immersion.exists_affine_local_section_lifts
    D.ambientCoordinateOpen D.ambientCoordinateSection (abelianExp X z).underlying hzD
  let e := localChart X (dim X.left) (abelianExp X z)
  let L : CoordinateSpace P.ambientDimension → (Fin (dim X.left) → ℂ) :=
    fun v j ↦ Point.evaluate V (r j) (chartAffineComplexPointMap i
      ((affineSpaceEquiv (Fin (P.ambientDimension + 1))).symm v))
  have hL : AnalyticAt ℂ L (s z) := by
    apply AnalyticAt.pi
    intro j
    apply bh8_analyticAt_evaluate_projective_chart i V (r j) (s z)
    rw [he.self_of_nhds]
    exact hzV
  have hchart : ∀ᶠ w in 𝓝 z, abelianExp X w ∈ e.source :=
    (continuous_abelianExp X).continuousAt
      (e.open_source.mem_nhds (mem_localChart_source X _ _))
  have hV : ∀ᶠ w in 𝓝 z,
      Point.map P.overImmersion (abelianExp X w) ∈ Point.overOpen V :=
    ((Point.continuous_map P.overImmersion).comp (continuous_abelianExp X)).continuousAt
      ((Point.isOpen_overOpen (X := Over.mk (ProjectiveSpace.toBase
        (Fin (P.ambientDimension + 1)) (Spec ↧ℂ))) V).mem_nhds hzV)
  have hcomp : (L ∘ s) =ᶠ[𝓝 z] (fun w ↦ e (abelianExp X w)) := by
    filter_upwards [he, hchart, hV] with w hw hc hv
    funext j
    change Point.evaluate V (r j) (chartAffineComplexPointMap i
      ((affineSpaceEquiv (Fin (P.ambientDimension + 1))).symm (s w))) =
        e (abelianExp X w) j
    rw [hw, Point.evaluate_map]
    change Point.evaluate (P.immersion ⁻¹ᵁ V) (P.immersion.app V (r j))
      (abelianExp X w) = e (abelianExp X w) j
    rw [hr]
    rw [← Point.evaluate_res hVD (D.ambientCoordinateSection j) (abelianExp X w) hv]
    exact (localChart_apply_component_eq_evaluate X (dim X.left)
      (abelianExp X z) (abelianExp X w) hc j).symm
  have hd : (fderiv ℂ L (s z)).comp (fderiv ℂ s z) =
      fderiv ℂ (fun w ↦ e (abelianExp X w)) z := by
    rw [← fderiv_comp z hL.differentiableAt hs.differentiableAt]
    exact hcomp.fderiv_eq
  intro v w hvw
  apply bh8_injective_fderiv_abelianExp_chart X z
  change fderiv ℂ (fun w ↦ e (abelianExp X w)) z v =
    fderiv ℂ (fun w ↦ e (abelianExp X w)) z w
  rw [← hd]
  exact congrArg (fderiv ℂ L (s z)) hvw

attribute [local instance] MvPolynomial.gradedAlgebra in
open ComplexProjectiveSpace in
/-- Each point of the abelian cover has a normalized analytic lift of the projective presentation.
Source: the standard projective chart cover and regular coordinate ratios. -/
theorem bh8_exists_normalized_projective_lift
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (P : ProjectiveSpace.Presentation X.hom)
    (p : Fin (dim X.left) → ℂ) :
    ∃ (i : Fin (P.ambientDimension + 1))
      (U : Set (Fin (dim X.left) → ℂ))
      (s : (Fin (dim X.left) → ℂ) → CoordinateSpace P.ambientDimension),
      IsOpen U ∧ p ∈ U ∧ AnalyticOnNhd ℂ s U ∧
      (∀ z ∈ U, s z i = 1) ∧
      (∀ z ∈ U, ∃ hv : s z ≠ 0,
        vectorToComplexPoint (s z) hv = Point.map P.overImmersion (abelianExp X z)) := by
  let q := P.immersion ≫ Limits.pullback.snd
    (Limits.terminal.from (Spec ↧ℂ))
    (Limits.terminal.from (Proj (UniversalGrading P.ambientDimension)))
  obtain ⟨i, hi⟩ : ∃ i : Fin (P.ambientDimension + 1),
      q (abelianExp X p).underlying ∈
        Proj.basicOpen (UniversalGrading P.ambientDimension) (MvPolynomial.X i) := by
    have h : q (abelianExp X p).underlying ∈
        (⊤ : (Proj (UniversalGrading P.ambientDimension)).Opens) := trivial
    rw [← iSup_coordinateBasicOpen_eq_top P.ambientDimension, Opens.mem_iSup] at h
    exact h
  let V := Proj.basicOpen (UniversalGrading P.ambientDimension) (MvPolynomial.X i)
  let U := abelianExp X ⁻¹' Point.overOpen (q ⁻¹ᵁ V)
  let s := fun w j ↦ Point.evaluate (q ⁻¹ᵁ V)
    (q.app V ((Proj.awayToSection (UniversalGrading P.ambientDimension) (MvPolynomial.X i))
      (chartCoordinate i j))) (abelianExp X w)
  have hs (z) (hz : z ∈ U) : AnalyticAt ℂ s z ∧ s z i = 1 ∧ s z ≠ 0 :=
    bh8_analytic_normalized_projective_coordinates X q i z hz
  refine ⟨i, U, s, (Point.isOpen_overOpen _).preimage (continuous_abelianExp X),
    hi, fun z hz ↦ (hs z hz).1, fun z hz ↦ (hs z hz).2.1, ?_⟩
  intro z hz
  obtain ⟨hv, he⟩ := bh8_pullback_projective_coordinates_represent X q i (abelianExp X z) hz
  refine ⟨hv, ?_⟩
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · exact (vectorToProjectiveSpace_toBase (s z) hv).trans
      (Over.w (Point.map P.overImmersion (abelianExp X z))).symm
  · exact (vectorToProjectiveSpace_toProj (s z) hv).trans he

/-- Local homogeneous lifts of a projective embedding give a periodic projective immersion
of the abelian universal cover.
Source: Griffiths--Harris, Chapter 0, projective embeddings and analytic coordinates;
Birkenhake--Lange, second edition, section 4.3. -/
theorem bh8_projective_atlas_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : Nonempty (bh8_ProjectiveAtlas (dim X.left) (abelianPeriodLattice X)) := by
  classical
  let P : ProjectiveSpace.Presentation X.hom :=
    Classical.choice (IsProjective.nonempty_presentation (f := X.hom))
  choose i U s hopen hanchor hanalytic hnormalized hrep using
    bh8_exists_normalized_projective_lift X P
  have hn (p z) (hz : z ∈ U p) : s p z ≠ 0 := (hrep p z hz).choose
  have he (p z) (hz : z ∈ U p) :
      ComplexProjectiveSpace.vectorToComplexPoint (s p z) (hn p z hz) =
        Point.map P.overImmersion (abelianExp X z) := (hrep p z hz).choose_spec
  refine ⟨{ N := P.ambientDimension
            U := U
            s := s
            open_U := hopen
            anchor := hanchor
            analytic := hanalytic
            nonzero := hn
            immersion := ?_
            transition := ?_ }⟩
  · intro p z hz v c hv
    apply bh8_radial_immersion_of_normalized (hanalytic p z hz).differentiableAt (i p)
      (Filter.Eventually.mono ((hopen p).mem_nhds hz) (fun w hw ↦ hnormalized p w hw))
      (bh8_injective_fderiv_projective_lift X P (i p) (s p) z (hanalytic p z hz) ?_) v c hv
    filter_upwards [(hopen p).mem_nhds hz] with w hw
    exact (bh8_chartAffine_normalized (i p) (s p w) (hnormalized p w hw)
      (hn p w hw)).trans (he p w hw)
  · intro l p q z hz hzl
    exact bh8_periodic_projective_lift_transition (abelianPeriodLattice X)
      (fun w ↦ Point.map P.overImmersion (abelianExp X w))
      (fun l w ↦ congrArg (Point.map P.overImmersion) (abelianExp_add_lattice X w l))
      (hopen p) (hopen q) (s p) (s q) (hanalytic p) (hanalytic q)
      (hn p) (hn q) (he p) (he q) l z hz hzl

private theorem bh8_sum_normSq_pos {m : ℕ} (s : Fin m → ℂ) (hs : s ≠ 0) :
    0 < ∑ j, Complex.normSq (s j) := by
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
    by_contra h
    apply hs
    ext j
    exact not_ne_iff.mp (not_exists.mp h j)
  exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (s i))
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

private theorem bh8_potential_smooth (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p z : Fin n → ℂ) (hz : z ∈ A.U p) :
    ContDiffAt ℝ ∞ (bh8_potential n Λ A p) z := by
  have hs : ContDiffAt ℝ ∞ (A.s p) z :=
    ((A.analytic p z hz).contDiffAt).restrict_scalars ℝ
  unfold bh8_potential
  refine ContDiffAt.log (f := fun w ↦ ∑ j, Complex.normSq (A.s p w j)) ?_
    (ne_of_gt (bh8_sum_normSq_pos _ (A.nonzero p z hz)))
  apply ContDiffAt.sum
  intro j _
  have hj : ContDiffAt ℝ ∞ (fun w ↦ A.s p w j) z :=
    (contDiffAt_pi.mp hs) j
  change ContDiffAt ℝ ∞ (fun w ↦ (A.s p w j).re * (A.s p w j).re +
    (A.s p w j).im * (A.s p w j).im) z
  exact ((Complex.reCLM.contDiff.contDiffAt.comp z hj).mul
    (Complex.reCLM.contDiff.contDiffAt.comp z hj)).add
    ((Complex.imCLM.contDiff.contDiffAt.comp z hj).mul (Complex.imCLM.contDiff.contDiffAt.comp z hj))

private theorem bh8_curvature_alternating (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p v : Fin n → ℂ) :
    bh8_curvature n Λ A p v v = 0 := by
  simp only [bh8_curvature, smul_apply,
    sub_apply, ContinuousLinearMap.flip_apply, sub_self, smul_zero]

private theorem bh8_curvature_type (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p : Fin n → ℂ) :
    IsTypeOneOne (fun v w ↦ bh8_curvature n Λ A p v w) := by
  have hs := (bh8_potential_smooth n Λ A p p (A.anchor p)).isSymmSndFDerivAt
    (by simp)
  intro v w
  let H := fderiv ℝ (fderiv ℝ (bh8_potential n Λ A p)) p
  change (1 / (4 * Real.pi)) *
    (H (Complex.I • w) (Complex.I • (Complex.I • v)) -
      H (Complex.I • v) (Complex.I • (Complex.I • w))) =
    (1 / (4 * Real.pi)) * (H w (Complex.I • v) - H v (Complex.I • w))
  simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg]
  rw [show H (Complex.I • w) v = H v (Complex.I • w) from hs _ _,
    show H (Complex.I • v) w = H w (Complex.I • v) from hs _ _]
  ring


private def bh8_curvatureOperator (n : ℕ) :
    ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) →L[ℝ]
      ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) :=
  let F := (ContinuousLinearMap.flipₗᵢ ℝ (Fin n → ℂ) (Fin n → ℂ) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let C := (ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin n → ℂ)
    ((Fin n → ℂ) →L[ℝ] ℝ)).flip (bh8_complexStructure n)
  (1 / (4 * Real.pi)) • (C.comp F - F.comp (C.comp F))

private theorem bh8_curvatureOperator_apply (n : ℕ)
    (H : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) (v w : Fin n → ℂ) :
    bh8_curvatureOperator n H v w =
      (1 / (4 * Real.pi)) * (H w (Complex.I • v) - H v (Complex.I • w)) := rfl

private theorem bh8_local_curvature_smooth (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p z : Fin n → ℂ) (hz : z ∈ A.U p) :
    ContDiffAt ℝ ∞ (fun w ↦ bh8_curvatureOperator n
      (fderiv ℝ (fderiv ℝ (bh8_potential n Λ A p)) w)) z := by
  exact (bh8_curvatureOperator n).contDiff.contDiffAt.comp z
    (((bh8_potential_smooth n Λ A p z hz).fderiv_right (m := ∞) (by simp)).fderiv_right
      (by simp))

private theorem bh8_local_curvature_closed (n : ℕ) (φ : (Fin n → ℂ) → ℝ)
    (z : Fin n → ℂ) (hφ : ContDiffAt ℝ ∞ φ z) (u v w : Fin n → ℂ) :
    fderiv ℝ (fun x ↦ bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ φ) x)) z u v w +
    fderiv ℝ (fun x ↦ bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ φ) x)) z v w u +
    fderiv ℝ (fun x ↦ bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ φ) x)) z w u v = 0 := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ φ) z := hφ.fderiv_right (by simp)
  have hDD : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) z := hD.fderiv_right (by simp)
  have hs := hD.isSymmSndFDerivAt (by simp)
  rw [show (fun x ↦ bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ φ) x)) =
    (bh8_curvatureOperator n) ∘ (fderiv ℝ (fderiv ℝ φ)) from rfl]
  rw [fderiv_comp z (bh8_curvatureOperator n).differentiableAt
    (hDD.differentiableAt (by simp)), ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, bh8_curvatureOperator_apply]
  rw [show fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z u w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z w u from hs u w,
    show fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z v u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z u v from hs v u,
    show fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z w v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z v w from hs w v]
  ring

private theorem bh8_hessian_re (n : ℕ) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (hf : AnalyticAt ℂ f z) (v w : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ (fun x ↦ (f x).re)) z v w =
      (fderiv ℂ (fderiv ℂ f) z v w).re := by
  have hr : ContDiffAt ℝ 2 f z := hf.contDiffAt.restrict_scalars ℝ
  have hc : ContDiffAt ℂ 2 f z := hf.contDiffAt
  have he := congrArg (fun T ↦ T ![v, w])
    (Complex.reCLM.iteratedFDeriv_comp_left hr (i := 2) le_rfl)
  have he' := congrArg (fun T ↦ T ![v, w])
    (hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ))
  simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at he'
  change iteratedFDeriv ℝ 2 (fun x ↦ (f x).re) z ![v, w] =
    (iteratedFDeriv ℝ 2 f z ![v, w]).re at he
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← he'] using he

private theorem bh8_curvature_re_zero (n : ℕ) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (hf : AnalyticAt ℂ f z) :
    bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ (fun x ↦ (f x).re)) z) = 0 := by
  ext v w
  rw [bh8_curvatureOperator_apply, bh8_hessian_re n f z hf,
    bh8_hessian_re n f z hf]
  have hs := hf.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)
  rw [map_smul, map_smul, hs w v, sub_self, mul_zero]
  rfl

private theorem bh8_log_normSq_pluriharmonic (n : ℕ) (u : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (hu : AnalyticAt ℂ u z) (hu0 : u z ≠ 0) :
    bh8_curvatureOperator n
      (fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (Complex.normSq (u x)))) z) = 0 := by
  let f := fun x ↦ (2 : ℂ) * Complex.log (u x / u z) +
    (Real.log (Complex.normSq (u z)) : ℂ)
  have hf : AnalyticAt ℂ f z := by
    apply AnalyticAt.add _ analyticAt_const
    apply AnalyticAt.mul analyticAt_const
    exact (hu.div_const (c := u z)).clog (by simpa only [div_self hu0] using Complex.one_mem_slitPlane)
  have he : (fun x ↦ Real.log (Complex.normSq (u x))) =ᶠ[𝓝 z]
      (fun x ↦ (f x).re) := by
    filter_upwards [hu.continuousAt.eventually_ne hu0] with x hx
    dsimp [f]
    simp only [Complex.mul_re]
    rw [Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hu0),
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Real.log_pow, Real.log_pow]
    norm_num
    ring
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact bh8_curvature_re_zero n f z hf

private theorem bh8_hessian_add (n : ℕ) (f g : (Fin n → ℂ) → ℝ)
    (z : Fin n → ℂ) (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (fderiv ℝ (fun x ↦ f x + g x)) z =
      fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z := by
  ext v w
  have he := congrArg (fun T ↦ T ![v, w]) (iteratedFDeriv_add_apply hf hg)
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_apply, Pi.add_def]
    using he

private theorem bh8_hessian_translate (n : ℕ) (f : (Fin n → ℂ) → ℝ)
    (z a : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ (fun x ↦ f (x + a))) z =
      fderiv ℝ (fderiv ℝ f) (z + a) := by
  ext v w
  have he := congrArg (fun T ↦ T ![v, w])
    (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) 2 a z)
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using he

private theorem bh8_log_normSq_smooth (n : ℕ) (u : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (hu : AnalyticAt ℂ u z) (hu0 : u z ≠ 0) :
    ContDiffAt ℝ ∞ (fun x ↦ Real.log (Complex.normSq (u x))) z := by
  have hs : ContDiffAt ℝ ∞ u z := hu.contDiffAt.restrict_scalars ℝ
  refine ContDiffAt.log (f := fun x ↦ Complex.normSq (u x)) ?_
    (ne_of_gt (Complex.normSq_pos.mpr hu0))
  change ContDiffAt ℝ ∞ (fun x ↦ (u x).re * (u x).re + (u x).im * (u x).im) z
  exact ((Complex.reCLM.contDiff.contDiffAt.comp z hs).mul
    (Complex.reCLM.contDiff.contDiffAt.comp z hs)).add
    ((Complex.imCLM.contDiff.contDiffAt.comp z hs).mul
      (Complex.imCLM.contDiff.contDiffAt.comp z hs))

private theorem bh8_chart_curvature_transition (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (l : Λ) (p q z : Fin n → ℂ)
    (hp : z ∈ A.U p) (hq : z + l ∈ A.U q) :
    bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ (bh8_potential n Λ A q)) (z + l)) =
      bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ (bh8_potential n Λ A p)) z) := by
  obtain ⟨u, hu, hu0, he⟩ := A.transition l p q z hp hq
  have hpot : (fun w ↦ bh8_potential n Λ A q (w + l)) =ᶠ[𝓝 z]
      (fun w ↦ Real.log (Complex.normSq (u w)) + bh8_potential n Λ A p w) := by
    filter_upwards [he, hu.continuousAt.eventually_ne hu0, (A.open_U p).mem_nhds hp]
      with w hw hw0 hwp
    unfold bh8_potential
    rw [hw]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
    exact Real.log_mul (ne_of_gt (Complex.normSq_pos.mpr hw0))
      (ne_of_gt (bh8_sum_normSq_pos _ (A.nonzero p w hwp)))
  rw [← bh8_hessian_translate n (bh8_potential n Λ A q) z l,
    (hpot.fderiv (𝕜 := ℝ)).fderiv_eq,
    bh8_hessian_add n _ _ z
      ((bh8_log_normSq_smooth n u z hu hu0).of_le (by simp))
      ((bh8_potential_smooth n Λ A p z hp).of_le (by simp)),
    map_add, bh8_log_normSq_pluriharmonic n u z hu hu0, zero_add]

private theorem bh8_curvature_eq_chart (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p z : Fin n → ℂ) (hz : z ∈ A.U p) :
    bh8_curvature n Λ A z =
      bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ (bh8_potential n Λ A p)) z) := by
  have he := bh8_chart_curvature_transition n Λ A 0 p z z hz
    (by simpa only [ZeroMemClass.coe_zero, add_zero] using A.anchor z)
  change bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ (bh8_potential n Λ A z)) z) = _
  simpa only [ZeroMemClass.coe_zero, add_zero] using he

private theorem bh8_curvature_smooth (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) : ContDiff ℝ ∞ (bh8_curvature n Λ A) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  apply (bh8_local_curvature_smooth n Λ A z z (A.anchor z)).congr_of_eventuallyEq
  filter_upwards [(A.open_U z).mem_nhds (A.anchor z)] with w hw
  exact bh8_curvature_eq_chart n Λ A z w hw

private theorem bh8_curvature_periodic (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (l : Λ) (p : Fin n → ℂ) :
    bh8_curvature n Λ A (p + l) = bh8_curvature n Λ A p := by
  exact bh8_chart_curvature_transition n Λ A l p (p + l) p (A.anchor p) (A.anchor _)

private theorem bh8_curvature_closed (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p u v w : Fin n → ℂ) :
    fderiv ℝ (bh8_curvature n Λ A) p u v w +
    fderiv ℝ (bh8_curvature n Λ A) p v w u +
    fderiv ℝ (bh8_curvature n Λ A) p w u v = 0 := by
  have he : bh8_curvature n Λ A =ᶠ[𝓝 p]
      (fun z ↦ bh8_curvatureOperator n (fderiv ℝ (fderiv ℝ (bh8_potential n Λ A p)) z)) := by
    filter_upwards [(A.open_U p).mem_nhds (A.anchor p)] with z hz
    exact bh8_curvature_eq_chart n Λ A p z hz
  rw [he.fderiv_eq]
  exact bh8_local_curvature_closed n _ p (bh8_potential_smooth n Λ A p p (A.anchor p)) u v w

private theorem bh8_derivative_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : (Fin n → ℂ) → F) (z v w : Fin n → ℂ)
    (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]

private theorem bh8_hessian_log (n : ℕ) (f : (Fin n → ℂ) → ℝ)
    (z v w : Fin n → ℂ) (hf : ContDiffAt ℝ 2 f z) (hf0 : f z ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (f x))) z w v =
      (f z)⁻¹ * fderiv ℝ (fderiv ℝ f) z w v -
        (f z ^ 2)⁻¹ * (fderiv ℝ f z w) * (fderiv ℝ f z v) := by
  have he : (fun x ↦ fderiv ℝ (fun y ↦ Real.log (f y)) x v) =ᶠ[𝓝 z]
      (fun x ↦ (f x)⁻¹ * fderiv ℝ f x v) := by
    filter_upwards [hf.eventually (by norm_num), hf.continuousAt.eventually_ne hf0] with x hx hx0
    rw [fderiv.log (hx.differentiableAt (by norm_num)) hx0]
    rfl
  rw [← bh8_derivative_eval n _ z v w (hf.log hf0), he.fderiv_eq]
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hi := (hasDerivAt_inv hf0).comp_hasFDerivAt z (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hm := (hi.mul (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z))).fderiv
  simp only [Pi.mul_def, Function.comp_def] at hm
  rw [hm]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  ring

private theorem bh8_hessian_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (f : (Fin n → ℂ) → F) (z v w : Fin n → ℂ)
    (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fderiv ℝ (fun x ↦ ‖f x‖ ^ 2)) z w v =
      2 * (inner ℝ (f z) (fderiv ℝ (fderiv ℝ f) z w v) +
        inner ℝ (fderiv ℝ f z w) (fderiv ℝ f z v)) := by
  have he : (fun x ↦ fderiv ℝ (fun y ↦ ‖f y‖ ^ 2) x v) =ᶠ[𝓝 z]
      (fun x ↦ 2 * inner ℝ (f x) (fderiv ℝ f x v)) := by
    filter_upwards [hf.eventually (by norm_num)] with x hx
    rw [(hx.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    change (2 : ℕ) • inner ℝ (f x) (fderiv ℝ f x v) = _
    simp only [two_smul, two_mul]
  have hq : ContDiffAt ℝ 2 (fun x ↦ ‖f x‖ ^ 2) z :=
    (contDiff_norm_sq (𝕜 := ℝ)).contDiffAt.comp z hf
  rw [← bh8_derivative_eval n _ z v w hq, he.fderiv_eq]
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv := hd.clm_apply (differentiableAt_const v)
  rw [fderiv_const_mul ((hf.differentiableAt (by norm_num)).inner ℝ hv) 2]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_inner_apply ℝ (hf.differentiableAt (by norm_num)) hv,
    bh8_derivative_eval n f z v w hf]

private theorem bh8_hessian_complex (n m : ℕ)
    (f : (Fin n → ℂ) → EuclideanSpace ℂ (Fin m)) (z v w : Fin n → ℂ)
    (hf : AnalyticAt ℂ f z) :
    fderiv ℝ (fderiv ℝ f) z v w = fderiv ℂ (fderiv ℂ f) z v w := by
  have hc : ContDiffAt ℂ 2 f z := hf.contDiffAt
  have he := congrArg (fun T ↦ T ![v, w])
    (hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ))
  simpa only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using he.symm

private theorem bh8_norm_sq_derivative (n m : ℕ)
    (f : (Fin n → ℂ) → EuclideanSpace ℂ (Fin m)) (z v : Fin n → ℂ)
    (hf : AnalyticAt ℂ f z) :
    fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) z v =
      2 * (inner ℂ (f z) (fderiv ℂ f z v)).re := by
  let := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (Fin m))
  rw [(hf.differentiableAt.restrictScalars ℝ).hasFDerivAt.norm_sq.fderiv,
    hf.differentiableAt.fderiv_restrictScalars ℝ]
  simp only [two_smul, two_mul]
  rfl

private theorem bh8_norm_sq_hessian_trace (n m : ℕ)
    (f : (Fin n → ℂ) → EuclideanSpace ℂ (Fin m)) (z v : Fin n → ℂ)
    (hf : AnalyticAt ℂ f z) :
    fderiv ℝ (fderiv ℝ (fun x ↦ ‖f x‖ ^ 2)) z v v +
    fderiv ℝ (fderiv ℝ (fun x ↦ ‖f x‖ ^ 2)) z (Complex.I • v) (Complex.I • v) =
      4 * ‖fderiv ℂ f z v‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (Fin m))
  have hr : ContDiffAt ℝ 2 f z := hf.contDiffAt.restrict_scalars ℝ
  rw [bh8_hessian_norm_sq n f z v v hr,
    bh8_hessian_norm_sq n f z (Complex.I • v) (Complex.I • v) hr,
    bh8_hessian_complex n m f z v v hf,
    bh8_hessian_complex n m f z (Complex.I • v) (Complex.I • v) hf,
    hf.differentiableAt.fderiv_restrictScalars ℝ]
  change 2 * (inner ℝ (f z) (fderiv ℂ (fderiv ℂ f) z v v) +
      inner ℝ (fderiv ℂ f z v) (fderiv ℂ f z v)) +
    2 * (inner ℝ (f z) (fderiv ℂ (fderiv ℂ f) z (Complex.I • v) (Complex.I • v)) +
      inner ℝ (fderiv ℂ f z (Complex.I • v)) (fderiv ℂ f z (Complex.I • v))) = _
  simp only [map_smul, smul_apply, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    inner_neg_right, real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul]
  ring

private theorem bh8_strict_cauchy (m : ℕ) (x y : EuclideanSpace ℂ (Fin m))
    (hx : x ≠ 0) (hxy : ∀ c : ℂ, y ≠ c • x) :
    0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖inner ℂ x y‖ ^ 2 := by
  have hy : y ≠ 0 := by simpa only [zero_smul] using hxy 0
  have hlt : ‖inner ℂ x y‖ < ‖x‖ * ‖y‖ := by
    refine lt_of_le_of_ne (norm_inner_le_norm x y) ?_
    intro he
    obtain ⟨c, _, hc⟩ := (norm_inner_eq_norm_iff hx hy).mp he
    exact hxy c hc
  have hs := (sq_lt_sq₀ (norm_nonneg (inner ℂ x y))
    (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr hlt
  nlinarith

private theorem bh8_log_norm_curvature_positive (n m : ℕ)
    (f : (Fin n → ℂ) → EuclideanSpace ℂ (Fin m)) (z v : Fin n → ℂ)
    (hf : AnalyticAt ℂ f z) (hf0 : f z ≠ 0)
    (hv : ∀ c : ℂ, fderiv ℂ f z v ≠ c • f z) :
    0 < bh8_curvatureOperator n
      (fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (‖f x‖ ^ 2))) z) v (Complex.I • v) := by
  have hr : ContDiffAt ℝ 2 f z := hf.contDiffAt.restrict_scalars ℝ
  have hq : ContDiffAt ℝ 2 (fun x ↦ ‖f x‖ ^ 2) z :=
    (contDiff_norm_sq (𝕜 := ℂ)).contDiffAt.comp z hr
  have hq0 : ‖f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0)
  have ht := bh8_norm_sq_hessian_trace n m f z v hf
  have hc := bh8_strict_cauchy m (f z) (fderiv ℂ f z v) hf0 hv
  have hn : ‖inner ℂ (f z) (fderiv ℂ f z v)‖ ^ 2 =
      (inner ℂ (f z) (fderiv ℂ f z v)).re ^ 2 +
        (inner ℂ (f z) (fderiv ℂ f z v)).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have he : bh8_curvatureOperator n
      (fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (‖f x‖ ^ 2))) z) v (Complex.I • v) =
      (‖f z‖ ^ 2 * ‖fderiv ℂ f z v‖ ^ 2 -
        ‖inner ℂ (f z) (fderiv ℂ f z v)‖ ^ 2) / (Real.pi * (‖f z‖ ^ 2) ^ 2) := by
    rw [bh8_curvatureOperator_apply]
    simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg, sub_neg_eq_add]
    rw [bh8_hessian_log n _ z (Complex.I • v) (Complex.I • v) hq hq0,
      bh8_hessian_log n _ z v v hq hq0,
      bh8_norm_sq_derivative n m f z (Complex.I • v) hf,
      bh8_norm_sq_derivative n m f z v hf]
    simp only [map_smul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    rw [hn]
    field_simp
    nlinarith [ht]
  rw [he]
  exact div_pos hc (mul_pos Real.pi_pos (sq_pos_of_ne_zero hq0))

private theorem bh8_curvature_positive (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p v : Fin n → ℂ) (hv : v ≠ 0) :
    0 < bh8_curvature n Λ A p v (Complex.I • v) := by
  let e := (EuclideanSpace.equiv (Fin (A.N + 1)) ℂ).symm
  let f := fun z ↦ e (A.s p z)
  have hf : AnalyticAt ℂ f p := (e.toContinuousLinearMap.analyticAt (A.s p p)).comp (A.analytic p p (A.anchor p))
  have hf0 : f p ≠ 0 := by
    intro he
    exact A.nonzero p p (A.anchor p) (e.injective (he.trans (map_zero e).symm))
  have hd : fderiv ℂ f p = e.toContinuousLinearMap.comp (fderiv ℂ (A.s p) p) :=
    (e.toContinuousLinearMap.hasFDerivAt.comp p
      (A.analytic p p (A.anchor p)).differentiableAt.hasFDerivAt).fderiv
  have hrad (c : ℂ) : fderiv ℂ f p v ≠ c • f p := by
    intro hc
    apply hv
    apply A.immersion p p (A.anchor p) v c
    apply e.injective
    simpa only [hd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_smul, f] using hc
  have hpot : bh8_potential n Λ A p = (fun x ↦ Real.log (‖f x‖ ^ 2)) := by
    funext x
    unfold bh8_potential
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    exact Complex.normSq_eq_norm_sq (A.s p x j)
  change 0 < bh8_curvatureOperator n
    (fderiv ℝ (fderiv ℝ (bh8_potential n Λ A p)) p) v (Complex.I • v)
  rw [hpot]
  exact bh8_log_norm_curvature_positive n (A.N + 1) f p v hf hf0 hrad

/-- Normalized Fubini--Study curvature glues smoothly, is closed and periodic, and is positive
of type (1,1) on a projective immersion.
Source: Griffiths--Harris, Chapter 0, Hermitian differential geometry and the Fubini--Study metric. -/
theorem bh8_curvature_geometry_aux (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) :
    ContDiff ℝ ∞ (bh8_curvature n Λ A) ∧
    (∀ (l : Λ) p, bh8_curvature n Λ A (p + l) = bh8_curvature n Λ A p) ∧
    (∀ p v, bh8_curvature n Λ A p v v = 0) ∧
    (∀ p, IsTypeOneOne (fun v w ↦ bh8_curvature n Λ A p v w)) ∧
    (∀ p v, v ≠ 0 → 0 < bh8_curvature n Λ A p v (Complex.I • v)) ∧
    (∀ p u v w,
      fderiv ℝ (bh8_curvature n Λ A) p u v w +
      fderiv ℝ (bh8_curvature n Λ A) p v w u +
      fderiv ℝ (bh8_curvature n Λ A) p w u v = 0) := by
  exact ⟨bh8_curvature_smooth n Λ A, bh8_curvature_periodic n Λ A,
    bh8_curvature_alternating n Λ A, bh8_curvature_type n Λ A,
    bh8_curvature_positive n Λ A, bh8_curvature_closed n Λ A⟩

/-- A nonzero homogeneous representative has strictly positive squared norm. -/
theorem bh8_chern_normSq_pos {N : ℕ} (s : Fin (N + 1) → ℂ) (hs : s ≠ 0) :
    0 < ∑ j, Complex.normSq (s j) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
    by_contra h
    apply hs
    ext j
    exact not_ne_iff.mp (not_exists.mp h j)
  exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (s j))
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

/-- Multiplication of a homogeneous representative adds the logarithmic unit norm
 to its potential. -/
theorem bh8_chern_log_normSq_smul {N : ℕ} (s : Fin (N + 1) → ℂ)
    (hs : s ≠ 0) (u : ℂ) (hu : u ≠ 0) :
    Real.log (∑ j, Complex.normSq ((u • s) j)) =
      Real.log (Complex.normSq u) + Real.log (∑ j, Complex.normSq (s j)) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
  exact Real.log_mul (Complex.normSq_pos.mpr hu).ne'
    (bh8_chern_normSq_pos s hs).ne'

/-- The atlas transition supplies the local change of logarithmic potentials. -/
theorem bh8_chern_potential_transition (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (l : Λ) (p q z : Fin n → ℂ)
    (hp : z ∈ A.U p) (hq : z + l ∈ A.U q) :
    ∃ u : (Fin n → ℂ) → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, bh8_potential n Λ A q (w + l) =
        Real.log (Complex.normSq (u w)) + bh8_potential n Λ A p w := by
  obtain ⟨u, hu, hu0, he⟩ := A.transition l p q z hp hq
  refine ⟨u, hu, hu0, ?_⟩
  have hn : ∀ᶠ w in 𝓝 z, u w ≠ 0 := hu.continuousAt.eventually_ne hu0
  filter_upwards [he, hn, (A.open_U p).mem_nhds hp] with w hw hwu hwp
  unfold bh8_potential
  rw [hw]
  exact bh8_chern_log_normSq_smul (A.s p w) (A.nonzero p w hwp) (u w) hwu

/-- Scalars relating a nonzero homogeneous representative are unique. -/
theorem bh8_chern_transition_unique {N : ℕ} (s : Fin (N + 1) → ℂ)
    (hs : s ≠ 0) {u v : ℂ} (h : u • s = v • s) : u = v := by
  exact (smul_left_injective ℂ hs) h

/-- The three transition values at a common point satisfy the cocycle equation. -/
theorem bh8_chern_transition_cocycle {N : ℕ}
    (s t r : Fin (N + 1) → ℂ) (hs : s ≠ 0) (u v w : ℂ)
    (hst : t = u • s) (htr : r = v • t) (hsr : r = w • s) : w = v * u := by
  apply bh8_chern_transition_unique s hs
  rw [← hsr, htr, hst, mul_smul]

/-- A nonvanishing analytic unit has an analytic logarithm near the chosen point. -/
theorem bh8_chern_local_log {n : ℕ} (u : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (hu : AnalyticAt ℂ u z) (hu0 : u z ≠ 0) :
    ∃ g : (Fin n → ℂ) → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, Complex.exp (g w) = u w := by
  let g := fun w ↦ Complex.log (u w / u z) + Complex.log (u z)
  have hdiv : AnalyticAt ℂ (fun w ↦ u w / u z) z := hu.div_const
  have hg : AnalyticAt ℂ g z :=
    (hdiv.clog (by simp only [div_self hu0]; exact Complex.one_mem_slitPlane)).add
      analyticAt_const
  refine ⟨g, hg, ?_⟩
  filter_upwards [hu.continuousAt.eventually_ne hu0] with w hw
  dsimp [g]
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hw hu0), Complex.exp_log hu0,
    div_mul_cancel₀ _ hu0]

/-- A logarithm expresses the logarithmic squared norm as twice its real part. -/
theorem bh8_chern_log_normSq_exp (g : ℂ) :
    Real.log (Complex.normSq (Complex.exp g)) = 2 * g.re := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, Real.log_pow, Real.log_exp]
  norm_num

/-- Local potential differences are real parts of holomorphic logarithms. -/
theorem bh8_chern_potential_transition_log (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (l : Λ) (p q z : Fin n → ℂ)
    (hp : z ∈ A.U p) (hq : z + l ∈ A.U q) :
    ∃ g : (Fin n → ℂ) → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, bh8_potential n Λ A q (w + l) =
        2 * (g w).re + bh8_potential n Λ A p w := by
  obtain ⟨u, hu, hu0, he⟩ := bh8_chern_potential_transition n Λ A l p q z hp hq
  obtain ⟨g, hg, hexp⟩ := bh8_chern_local_log u z hu hu0
  refine ⟨g, hg, ?_⟩
  filter_upwards [he, hexp] with w hw hwexp
  rw [hw, ← hwexp, bh8_chern_log_normSq_exp]

/-- The real differential of a holomorphic real part on a complex-rotated vector. -/
theorem bh8_chern_fderiv_re_I {n : ℕ} (g : (Fin n → ℂ) → ℂ)
    (z v : Fin n → ℂ) (hg : DifferentiableAt ℂ g z) :
    fderiv ℝ (fun w ↦ (g w).re) z (Complex.I • v) =
      -(fderiv ℂ g z v).im := by
  have hd := Complex.reCLM.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  simp only [Function.comp_def, Complex.reCLM_apply] at hd
  rw [hd.fderiv]
  change (fderiv ℂ g z (Complex.I • v)).re = -(fderiv ℂ g z v).im
  simp only [map_smul, smul_eq_mul,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]

/-- The normalized connection change of a logarithmic unit is its phase differential. -/
theorem bh8_chern_unit_connection {n : ℕ} (u : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (hu : AnalyticAt ℂ u z) (hu0 : u z ≠ 0) :
    ∃ g : (Fin n → ℂ) → ℂ, AnalyticAt ℂ g z ∧
      (∀ᶠ w in 𝓝 z, Complex.exp (g w) = u w) ∧
      ∀ v, -(fderiv ℝ (fun w ↦ Real.log (Complex.normSq (u w))) z
        (Complex.I • v)) / (4 * Real.pi) =
          (fderiv ℂ g z v).im / (2 * Real.pi) := by
  obtain ⟨g, hg, he⟩ := bh8_chern_local_log u z hu hu0
  refine ⟨g, hg, he, fun v ↦ ?_⟩
  have hpot : (fun w ↦ Real.log (Complex.normSq (u w))) =ᶠ[𝓝 z]
      (fun w ↦ 2 * (g w).re) := by
    filter_upwards [he] with w hw
    rw [← hw, bh8_chern_log_normSq_exp]
  have hgre : DifferentiableAt ℝ (fun w ↦ (g w).re) z :=
    (Complex.reCLM.hasFDerivAt.comp z
      (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)).differentiableAt
  rw [hpot.fderiv_eq, fderiv_const_mul hgre]
  simp only [smul_apply, smul_eq_mul,
    bh8_chern_fderiv_re_I g z v hg.differentiableAt]
  ring

/-- Every fixed atlas potential is smooth on its chart. -/
theorem bh8_chern_potential_contDiffAt (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ))
    (A : bh8_ProjectiveAtlas n Λ) (p z : Fin n → ℂ) (hz : z ∈ A.U p) :
    ContDiffAt ℝ ∞ (bh8_potential n Λ A p) z := by
  have hs : ContDiffAt ℝ ∞ (A.s p) z :=
    ((A.analytic p z hz).contDiffAt).restrict_scalars ℝ
  have hc (j : Fin (A.N + 1)) : ContDiffAt ℝ ∞ (fun w ↦ A.s p w j) z :=
    contDiffAt_pi.mp hs j
  have hn : ContDiffAt ℝ ∞ (fun w ↦ ∑ j, Complex.normSq (A.s p w j)) z := by
    apply ContDiffAt.sum
    intro j _
    change ContDiffAt ℝ ∞
      (fun w ↦ (A.s p w j).re * (A.s p w j).re +
        (A.s p w j).im * (A.s p w j).im) z
    have hr : ContDiffAt ℝ ∞ (fun w ↦ (A.s p w j).re) z :=
      Complex.reCLM.contDiff.contDiffAt.comp z (hc j)
    have hi : ContDiffAt ℝ ∞ (fun w ↦ (A.s p w j).im) z :=
      Complex.imCLM.contDiff.contDiffAt.comp z (hc j)
    exact (hr.mul hr).add (hi.mul hi)
  exact hn.log (bh8_chern_normSq_pos (A.s p z) (A.nonzero p z hz)).ne'

/-- Differentiating a fixed directional derivative evaluates the real Hessian. -/
theorem bh8_chern_fderiv_direction {n : ℕ} (P : (Fin n → ℂ) → ℝ)
    (z v w : Fin n → ℂ) (hP : DifferentiableAt ℝ (fderiv ℝ P) z) :
    fderiv ℝ (fun p ↦ fderiv ℝ P p w) z v = fderiv ℝ (fderiv ℝ P) z v w := by
  rw [fderiv_clm_apply hP (differentiableAt_const w)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]

end HodgeLean.Adapters
