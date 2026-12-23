module

public import HodgeLean.Foundations.Library.Curves.CubicGroupDefs
public import HodgeLean.Foundations.Library.Curves.CubicAddPoints
public import HodgeLean.Foundations.Library.Curves.CubicReduced
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic


set_option maxHeartbeats 400000

/-! # Proofs for the cubic group law

The proofs of the `_aux` theorems that `CubicGroup.lean` restates. Addition is glued
from two homogeneous (2,2) addition laws over sixteen pieces (`CubicAddLaws.lean`,
`CubicAddPoints.lean`, `CubicReduced.lean`). -/

namespace HodgeLean.Foundations.Curves

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry.ComplexPoint
open scoped TensorProduct

/-! The point comparison first uses the affine nonsingularity criterion. -/
public theorem CubicGroupProofsPart1.W_equation_iff_nonsingular {x y : ℂ} :
    W.toAffine.Equation x y ↔ W.toAffine.Nonsingular x y :=
  WeierstrassCurve.Affine.equation_iff_nonsingular

/-- A complex point in the Weierstrass affine chart is evaluation at its two
coordinates. -/
public theorem CubicGroupProofsPart1.zChart_factorization (P : ComplexPoint E)
    (hP : P ∈ AlgebraicGeometry.Point.overOpen zChart) :
    ∃ (x y : ℂ) (h : W.toAffine.Equation x y),
      P.left = Spec.map (CommRingCat.ofHom (affineEval x y h)) ≫ zChartMap := by
  let q := ComplexPoint.liftToOpen E zChart P hP
  let p := q ≫ zChartIso.hom
  let φ : W.toAffine.CoordinateRing →+* ℂ := (Spec.homEquiv p).hom
  have hp : p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ W.toAffine.CoordinateRing)) =
      𝟙 (Spec ↧ℂ) := by
    dsimp [p, q]
    rw [← zChartMap_over, ← Category.assoc, zChartMap]
    simp [ComplexPoint.liftToOpen_fac]
  have hφ : φ.comp (algebraMap ℂ W.toAffine.CoordinateRing) = RingHom.id ℂ := by
    apply DFunLike.ext
    intro c
    have h := congrArg Spec.preimage hp
    simpa [φ, Spec.preimage_comp] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) c
  let φα : W.toAffine.CoordinateRing →ₐ[ℂ] ℂ :=
    { toRingHom := φ, commutes' := fun c => DFunLike.congr_fun hφ c }
  let x := φα (AdjoinRoot.of W.toAffine.polynomial Polynomial.X)
  let y := φα (AdjoinRoot.root W.toAffine.polynomial)
  have hcoeff : φ.comp (AdjoinRoot.of W.toAffine.polynomial) = Polynomial.evalRingHom x := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.evalRingHom]
      change φ (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C c)) =
        Polynomial.eval₂ (RingHom.id ℂ) x (Polynomial.C c)
      rw [Polynomial.eval₂_C]
      change φ ((AdjoinRoot.mk W.toAffine.polynomial) (Polynomial.C (Polynomial.C c))) = c
      rw [AdjoinRoot.mk_C]
      exact DFunLike.congr_fun hφ c
    · simp [x, φα]
  have hxy : W.toAffine.Equation x y := by
    have hroot := congrArg φ (AdjoinRoot.eval₂_root W.toAffine.polynomial)
    rw [Polynomial.hom_eval₂] at hroot
    rw [hcoeff] at hroot
    rw [map_zero] at hroot
    rw [Polynomial.eval₂_evalRingHom] at hroot
    exact hroot
  refine ⟨x, y, hxy, ?_⟩
  have hφeval : φ = affineEval x y hxy := by
    apply DFunLike.ext
    intro a
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← AdjoinRoot.aeval_eq]
    change φ (Polynomial.eval₂ (AdjoinRoot.of W.toAffine.polynomial)
      (AdjoinRoot.root W.toAffine.polynomial) g) = _
    rw [Polynomial.hom_eval₂, hcoeff]
    change Polynomial.eval₂ (Polynomial.evalRingHom x) y g = _
    rw [AdjoinRoot.aeval_eq, affineEval, AdjoinRoot.lift_mk]
  have hp_eq : p = Spec.map (CommRingCat.ofHom (affineEval x y hxy)) := by
    apply (Spec.homEquiv).injective
    apply CommRingCat.hom_ext
    change φ = (Spec.homEquiv (Spec.map (CommRingCat.ofHom (affineEval x y hxy)))).hom
    simpa using hφeval
  rw [← hp_eq]
  dsimp [p, q]
  simp [zChartMap, Category.assoc, ComplexPoint.liftToOpen_fac]

/-- A complex point in the infinity chart is evaluation at coordinates satisfying
the chart equation. -/
private theorem yChart_factorization (P : ComplexPoint E)
    (hP : P ∈ AlgebraicGeometry.Point.overOpen yChart) :
    ∃ (u v : ℂ) (h : v = u ^ 3 + u * v ^ 2),
      P.left = Spec.map (CommRingCat.ofHom (AdjoinRoot.lift (Polynomial.evalRingHom u) v (by
        rw [Polynomial.eval₂_evalRingHom]
        rw [yAffinePolynomial]
        rw [Polynomial.evalEval_sub, Polynomial.evalEval_sub,
          Polynomial.evalEval_X, Polynomial.evalEval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.evalEval_mul, Polynomial.evalEval_C,
          Polynomial.eval_X, Polynomial.evalEval_pow, Polynomial.evalEval_X]
        linear_combination h))) ≫ yChartMap := by
  let q := ComplexPoint.liftToOpen E yChart P hP
  let p := q ≫ yChartIso.hom
  let ψ : YCoordinateRing →+* ℂ := (Spec.homEquiv p).hom
  have hp : p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ YCoordinateRing)) = 𝟙 (Spec ↧ℂ) := by
    dsimp [p, q]
    rw [← yChartMap_over, ← Category.assoc, yChartMap]
    simp [ComplexPoint.liftToOpen_fac]
  have hψ : ψ.comp (algebraMap ℂ YCoordinateRing) = RingHom.id ℂ := by
    apply DFunLike.ext
    intro c
    have h := congrArg Spec.preimage hp
    simpa [ψ, Spec.preimage_comp] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) c
  let ψα : YCoordinateRing →ₐ[ℂ] ℂ :=
    { toRingHom := ψ, commutes' := fun c => DFunLike.congr_fun hψ c }
  let u := ψα (AdjoinRoot.of yAffinePolynomial Polynomial.X)
  let v := ψα (AdjoinRoot.root yAffinePolynomial)
  have huv : v = u ^ 3 + u * v ^ 2 := by
    have h := congrArg ψ yChart_equation
    simpa [u, v, ψα] using h
  refine ⟨u, v, huv, ?_⟩
  let ev : YCoordinateRing →+* ℂ := AdjoinRoot.lift (Polynomial.evalRingHom u) v (by
    rw [Polynomial.eval₂_evalRingHom]
    rw [yAffinePolynomial]
    rw [Polynomial.evalEval_sub, Polynomial.evalEval_sub,
      Polynomial.evalEval_X, Polynomial.evalEval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.evalEval_mul, Polynomial.evalEval_C,
      Polynomial.eval_X, Polynomial.evalEval_pow, Polynomial.evalEval_X]
    linear_combination huv)
  have hcoeff : ψ.comp (AdjoinRoot.of yAffinePolynomial) = Polynomial.evalRingHom u := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.evalRingHom]
      change ψ (AdjoinRoot.of yAffinePolynomial (Polynomial.C c)) =
        Polynomial.eval₂ (RingHom.id ℂ) u (Polynomial.C c)
      rw [Polynomial.eval₂_C]
      change ψ ((AdjoinRoot.mk yAffinePolynomial) (Polynomial.C (Polynomial.C c))) = c
      rw [AdjoinRoot.mk_C]
      exact DFunLike.congr_fun hψ c
    · simp [u, ψα]
  have hψev : ψ = ev := by
    apply DFunLike.ext
    intro a
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← AdjoinRoot.aeval_eq]
    change ψ (Polynomial.eval₂ (AdjoinRoot.of yAffinePolynomial)
      (AdjoinRoot.root yAffinePolynomial) g) = _
    rw [Polynomial.hom_eval₂, hcoeff]
    change Polynomial.eval₂ (Polynomial.evalRingHom u) v g = _
    rw [AdjoinRoot.aeval_eq]
    simp [ev]
  have hp_eq : p = Spec.map (CommRingCat.ofHom ev) := by
    apply (Spec.homEquiv).injective
    apply CommRingCat.hom_ext
    change ψ = (Spec.homEquiv (Spec.map (CommRingCat.ofHom ev))).hom
    simpa using hψev
  rw [← hp_eq]
  dsimp [p, q]
  simp [yChartMap, Category.assoc, ComplexPoint.liftToOpen_fac]

/-- The only infinity-chart point with vanishing second coordinate is its origin. -/
public theorem CubicGroupProofsPart1.yChart_zero_second_coordinate {u v : ℂ}
    (h : v = u ^ 3 + u * v ^ 2) (hv : v = 0) : u = 0 := by
  rw [hv] at h
  have hu : u ^ 3 = 0 := by simpa using h.symm
  by_contra hne
  exact (pow_ne_zero 3 hne) hu

private theorem yChart_point_eq_infinity_of_second_zero (P : ComplexPoint E)
    (hP : P ∈ AlgebraicGeometry.Point.overOpen yChart)
    (u v : ℂ) (h : v = u ^ 3 + u * v ^ 2)
    (hfac : P.left = Spec.map (CommRingCat.ofHom (AdjoinRoot.lift
      (Polynomial.evalRingHom u) v (by
        rw [Polynomial.eval₂_evalRingHom]
        rw [yAffinePolynomial]
        rw [Polynomial.evalEval_sub, Polynomial.evalEval_sub,
          Polynomial.evalEval_X, Polynomial.evalEval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.evalEval_mul, Polynomial.evalEval_C,
          Polynomial.eval_X, Polynomial.evalEval_pow, Polynomial.evalEval_X]
        linear_combination h))) ≫ yChartMap)
    (hv : v = 0) : P = Over.homMk infinity infinity_over := by
  have hu : u = 0 := CubicGroupProofsPart1.yChart_zero_second_coordinate h hv
  have hscalar : infinityCoordinates.comp (algebraMap ℂ YCoordinateRing) = RingHom.id ℂ := by
    have hp : Spec.map (CommRingCat.ofHom infinityCoordinates) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ YCoordinateRing)) = 𝟙 (Spec ↧ℂ) := by
      rw [← yChartMap_over, ← Category.assoc, infinity_chart, infinity_over]
    apply DFunLike.ext
    intro c
    have h' := congrArg Spec.preimage hp
    simpa [Spec.preimage_comp] using
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') c
  have hcoeff : infinityCoordinates.comp (AdjoinRoot.of yAffinePolynomial) =
      Polynomial.evalRingHom (0 : ℂ) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.evalRingHom]
      change infinityCoordinates (AdjoinRoot.of yAffinePolynomial (Polynomial.C c)) =
        Polynomial.eval₂ (RingHom.id ℂ) 0 (Polynomial.C c)
      rw [Polynomial.eval₂_C]
      change infinityCoordinates ((AdjoinRoot.mk yAffinePolynomial)
        (Polynomial.C (Polynomial.C c))) = c
      rw [AdjoinRoot.mk_C]
      exact DFunLike.congr_fun hscalar c
    · simp only [RingHom.comp_apply, Polynomial.evalRingHom]
      change infinityCoordinates (AdjoinRoot.of yAffinePolynomial Polynomial.X) = _
      simpa using infinityCoordinates_values.1
  have heval : AdjoinRoot.lift (Polynomial.evalRingHom u) v (by
        rw [Polynomial.eval₂_evalRingHom]
        rw [yAffinePolynomial]
        rw [Polynomial.evalEval_sub, Polynomial.evalEval_sub,
          Polynomial.evalEval_X, Polynomial.evalEval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.evalEval_mul, Polynomial.evalEval_C,
          Polynomial.eval_X, Polynomial.evalEval_pow, Polynomial.evalEval_X]
        linear_combination h) = infinityCoordinates := by
    apply DFunLike.ext
    intro a
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← AdjoinRoot.aeval_eq]
    change (AdjoinRoot.lift (Polynomial.evalRingHom u) v _)
        (Polynomial.eval₂ (AdjoinRoot.of yAffinePolynomial)
          (AdjoinRoot.root yAffinePolynomial) g) =
      infinityCoordinates (Polynomial.eval₂ (AdjoinRoot.of yAffinePolynomial)
        (AdjoinRoot.root yAffinePolynomial) g)
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, hcoeff]
    rw [infinityCoordinates_values.2]
    simp [hu, hv]
  apply Over.OverMorphism.ext
  change P.left = infinity
  rw [hfac, ← infinity_chart]
  rw [heval]

/-- The complex point of `E` represented by an affine Weierstrass point.
This packages the coordinate evaluation map as a point over `Spec ℂ`. -/
@[expose] public noncomputable def CubicGroupProofsPart1.affineComplexPoint (x y : ℂ) (h : W.toAffine.Equation x y) :
    ComplexPoint E :=
  Over.homMk (Spec.map (CommRingCat.ofHom (affineEval x y h)) ≫ zChartMap) (by
    rw [Category.assoc, zChartMap_over, ← Spec.map_comp]
    have hbase : (affineEval x y h).comp (algebraMap ℂ W.toAffine.CoordinateRing) =
        RingHom.id ℂ := by
      ext c
      change (affineEval x y h)
        ((AdjoinRoot.mk W.toAffine.polynomial) (Polynomial.C (Polynomial.C c))) = c
      simp [affineEval]
    change Spec.map (CommRingCat.ofHom
      ((affineEval x y h).comp (algebraMap ℂ W.toAffine.CoordinateRing))) = _
    rw [hbase]
    exact Spec.map_id _)

public theorem CubicGroupProofsPart1.affineComplexPoint_left (x y : ℂ) (h : W.toAffine.Equation x y) :
    (CubicGroupProofsPart1.affineComplexPoint x y h).left =
      Spec.map (CommRingCat.ofHom (affineEval x y h)) ≫ zChartMap :=
  rfl

@[expose] public noncomputable def CubicGroupProofsPart1.zChartOver :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ W.toAffine.CoordinateRing))) ⟶ E :=
  Over.homMk zChartMap zChartMap_over

private noncomputable def yChartOver :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ YCoordinateRing))) ⟶ E :=
  Over.homMk yChartMap yChartMap_over

private theorem affineComplexPoint_mem_zChart (x y : ℂ) (h : W.toAffine.Equation x y) :
    CubicGroupProofsPart1.affineComplexPoint x y h ∈ AlgebraicGeometry.Point.overOpen zChart := by
  let p : ComplexPoint (Over.mk
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ W.toAffine.CoordinateRing)))) :=
    (ComplexPoint.affineSpecEquiv W.toAffine.CoordinateRing).symm
      { toRingHom := affineEval x y h
        commutes' := by
          intro c
          change (affineEval x y h)
            ((AdjoinRoot.mk W.toAffine.polynomial) (Polynomial.C (Polynomial.C c))) = c
          simp [affineEval] }
  have hp : CubicGroupProofsPart1.affineComplexPoint x y h = Point.map CubicGroupProofsPart1.zChartOver p := by
    apply Over.OverMorphism.ext
    rfl
  rw [hp, Point.mem_overOpen_map_iff]
  have hpre : CubicGroupProofsPart1.zChartOver.left ⁻¹ᵁ zChart = ⊤ := by
    change zChartMap ⁻¹ᵁ zChart = ⊤
    rw [zChartMap, Scheme.Hom.comp_preimage, zChart.ι_preimage_self]
    simp
  rw [hpre]
  trivial

public theorem CubicGroupProofsPart1.zChart_point_eq_affineComplexPoint (P : ComplexPoint E)
    (hP : P ∈ AlgebraicGeometry.Point.overOpen zChart) :
    ∃ (x y : ℂ) (h : W.toAffine.Equation x y), P = CubicGroupProofsPart1.affineComplexPoint x y h := by
  obtain ⟨x, y, h, hPxy⟩ := CubicGroupProofsPart1.zChart_factorization P hP
  refine ⟨x, y, h, ?_⟩
  apply Over.OverMorphism.ext
  rw [CubicGroupProofsPart1.affineComplexPoint_left]
  exact hPxy

/-- Every complex point other than infinity belongs to the affine chart. -/
public theorem CubicGroupProofsPart1.mem_zChart_of_ne_infinity (P : ComplexPoint E)
    (hP : P ≠ Over.homMk infinity infinity_over) :
    P ∈ AlgebraicGeometry.Point.overOpen zChart := by
  have hc : P ∈ AlgebraicGeometry.Point.overOpen zChart ∨
      P ∈ AlgebraicGeometry.Point.overOpen yChart := by
    have h : P ∈ AlgebraicGeometry.Point.overOpen (zChart ⊔ yChart) := by
      rw [charts_cover]
      trivial
    exact h
  rcases hc with hz | hy
  · exact hz
  · obtain ⟨u, v, huv, hfac⟩ := yChart_factorization P hy
    by_contra hnz
    have hv : v = 0 := by
      rw [← not_ne_iff]
      intro hv
      apply hnz
      change P.left.base (IsLocalRing.closedPoint ℂ) ∈ zChart
      rw [hfac]
      change (Spec.map (CommRingCat.ofHom (AdjoinRoot.lift
        (Polynomial.evalRingHom u) v _))).base (IsLocalRing.closedPoint ℂ) ∈
          yChartMap ⁻¹ᵁ zChart
      rw [yChartMap_preimage_z]
      have hev : Polynomial.eval₂ (Polynomial.evalRingHom u) v yAffinePolynomial = 0 := by
        rw [Polynomial.eval₂_evalRingHom]
        rw [yAffinePolynomial]
        rw [Polynomial.evalEval_sub, Polynomial.evalEval_sub,
          Polynomial.evalEval_X, Polynomial.evalEval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.evalEval_mul, Polynomial.evalEval_C,
          Polynomial.eval_X, Polynomial.evalEval_pow, Polynomial.evalEval_X]
        linear_combination huv
      change PrimeSpectrum.comap (AdjoinRoot.lift (Polynomial.evalRingHom u) v hev)
        (IsLocalRing.closedPoint ℂ) ∈
          PrimeSpectrum.basicOpen (AdjoinRoot.root yAffinePolynomial)
      rw [PrimeSpectrum.mem_basicOpen]
      simpa [IsLocalRing.closedPoint, Ideal.mem_comap] using hv
    exact hP (yChart_point_eq_infinity_of_second_zero P hy u v huv hfac hv)

private theorem infinityPoint_not_mem_zChart :
    Over.homMk infinity infinity_over ∉ AlgebraicGeometry.Point.overOpen zChart := by
  intro h
  change infinity.base (IsLocalRing.closedPoint ℂ) ∈ zChart at h
  have h' : IsLocalRing.closedPoint ℂ ∈ infinity ⁻¹ᵁ zChart := h
  rw [infinity_zChart] at h'
  exact h'

private theorem affineComplexPoint_ne_infinity (x y : ℂ) (h : W.toAffine.Equation x y) :
    CubicGroupProofsPart1.affineComplexPoint x y h ≠ Over.homMk infinity infinity_over := by
  intro heq
  apply infinityPoint_not_mem_zChart
  rw [← heq]
  exact affineComplexPoint_mem_zChart x y h

private theorem affineComplexPoint_coordinates {x y x' y' : ℂ}
    {h : W.toAffine.Equation x y} {h' : W.toAffine.Equation x' y'}
    (heq : CubicGroupProofsPart1.affineComplexPoint x y h = CubicGroupProofsPart1.affineComplexPoint x' y' h') :
    x = x' ∧ y = y' := by
  have hleft := congrArg Over.Hom.left heq
  rw [CubicGroupProofsPart1.affineComplexPoint_left, CubicGroupProofsPart1.affineComplexPoint_left] at hleft
  have hspec : Spec.map (CommRingCat.ofHom (affineEval x y h)) =
      Spec.map (CommRingCat.ofHom (affineEval x' y' h')) := by
    rw [zChartMap] at hleft
    have hchart : Spec.map (CommRingCat.ofHom (affineEval x y h)) ≫ zChartIso.inv =
        Spec.map (CommRingCat.ofHom (affineEval x' y' h')) ≫ zChartIso.inv := by
      rw [← cancel_mono zChart.ι]
      simpa [Category.assoc] using hleft
    rw [← cancel_mono zChartIso.inv]
    exact hchart
  have hring : affineEval x y h = affineEval x' y' h' := by
    have hp := congrArg (fun f ↦ (Spec.homEquiv f).hom) hspec
    simpa [Spec.homEquiv_apply] using hp
  constructor
  · have hx := DFunLike.congr_fun hring
        (AdjoinRoot.of W.toAffine.polynomial Polynomial.X)
    simpa [affineEval] using hx
  · have hy := DFunLike.congr_fun hring (AdjoinRoot.root W.toAffine.polynomial)
    simpa [affineEval] using hy

/-- The point of the cubic represented by a Mathlib affine Weierstrass point. -/
@[expose] public noncomputable def CubicGroupProofsPart1.complexPointOfAffine : W.toAffine.Point → ComplexPoint E
  | .zero => Over.homMk infinity infinity_over
  | .some x y h => CubicGroupProofsPart1.affineComplexPoint x y h.1

public theorem CubicGroupProofsPart1.complexPointOfAffine_injective : Function.Injective CubicGroupProofsPart1.complexPointOfAffine := by
  intro A B hAB
  cases A with
  | zero =>
      cases B with
      | zero => rfl
      | some x y h => exact (affineComplexPoint_ne_infinity x y h.1 hAB.symm).elim
  | some x y h =>
      cases B with
      | zero => exact (affineComplexPoint_ne_infinity x y h.1 hAB).elim
      | some x' y' h' =>
          obtain ⟨rfl, rfl⟩ := affineComplexPoint_coordinates hAB
          rfl

public theorem CubicGroupProofsPart1.complexPointOfAffine_surjective : Function.Surjective CubicGroupProofsPart1.complexPointOfAffine := by
  intro P
  by_cases hP : P = Over.homMk infinity infinity_over
  · exact ⟨.zero, hP.symm⟩
  · obtain ⟨x, y, hxy, rfl⟩ :=
      CubicGroupProofsPart1.zChart_point_eq_affineComplexPoint P (CubicGroupProofsPart1.mem_zChart_of_ne_infinity P hP)
    exact ⟨.some x y (CubicGroupProofsPart1.W_equation_iff_nonsingular.mp hxy), rfl⟩

/-! Coordinate involutions used to construct the global negation morphism. -/

private noncomputable def zNegCoordinates :
    W.toAffine.CoordinateRing →+* W.toAffine.CoordinateRing :=
  AdjoinRoot.lift (AdjoinRoot.of W.toAffine.polynomial)
    (- AdjoinRoot.root W.toAffine.polynomial) (by
      let x := AdjoinRoot.of W.toAffine.polynomial Polynomial.X
      let y := AdjoinRoot.root W.toAffine.polynomial
      let f : ℂ →+* W.toAffine.CoordinateRing := algebraMap ℂ W.toAffine.CoordinateRing
      have hcoeff : AdjoinRoot.of W.toAffine.polynomial = Polynomial.eval₂RingHom f x := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [x, f, AdjoinRoot.algebraMap_eq']
        · simp [x]
      have hr := AdjoinRoot.eval₂_root W.toAffine.polynomial
      rw [hcoeff, Polynomial.eval₂_eval₂RingHom_apply] at hr ⊢
      have hxy : (W.map f).toAffine.Equation x y := by
        rw [WeierstrassCurve.Affine.Equation,
          WeierstrassCurve.Affine.map_polynomial]
        exact hr
      have ha1 : (W.map f).toAffine.a₁ = 0 := by
        change f W.a₁ = 0
        rw [show W.a₁ = 0 by simp [W, WeierstrassCurve.ofJ1728], map_zero]
      have ha2 : (W.map f).toAffine.a₂ = 0 := by
        change f W.a₂ = 0
        rw [show W.a₂ = 0 by simp [W, WeierstrassCurve.ofJ1728], map_zero]
      have ha3 : (W.map f).toAffine.a₃ = 0 := by
        change f W.a₃ = 0
        rw [show W.a₃ = 0 by simp [W, WeierstrassCurve.ofJ1728], map_zero]
      have ha4 : (W.map f).toAffine.a₄ = 1 := by
        change f W.a₄ = 1
        rw [show W.a₄ = 1 by simp [W, WeierstrassCurve.ofJ1728], map_one]
      have ha6 : (W.map f).toAffine.a₆ = 0 := by
        change f W.a₆ = 0
        rw [show W.a₆ = 0 by simp [W, WeierstrassCurve.ofJ1728], map_zero]
      have hn : (W.map f).toAffine.Equation x (-y) := by
        rw [WeierstrassCurve.Affine.equation_iff] at hxy ⊢
        rw [ha1, ha2, ha3, ha4, ha6] at hxy ⊢
        simpa using hxy
      rw [← WeierstrassCurve.Affine.map_polynomial]
      exact hn)

private noncomputable def yNegCoordinates : YCoordinateRing →+* YCoordinateRing :=
  let u := AdjoinRoot.of yAffinePolynomial Polynomial.X
  let v := AdjoinRoot.root yAffinePolynomial
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap ℂ YCoordinateRing) (-u)) (-v) (by
    have heval (a b : YCoordinateRing) :
        Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℂ YCoordinateRing) a)
      b yAffinePolynomial = b - a ^ 3 - a * b ^ 2 := by
      simp [yAffinePolynomial, Polynomial.eval₂_eval₂RingHom_apply,
        Polynomial.evalEval_C]
    rw [heval]
    have h := yChart_equation
    dsimp [u, v]
    linear_combination -h)

private theorem zNegCoordinates_X :
    zNegCoordinates (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) =
      AdjoinRoot.of W.toAffine.polynomial Polynomial.X := by
  simp [zNegCoordinates]

private theorem zNegCoordinates_Y :
    zNegCoordinates (AdjoinRoot.root W.toAffine.polynomial) =
      -AdjoinRoot.root W.toAffine.polynomial := by
  simp [zNegCoordinates]

private theorem yNegCoordinates_U :
    yNegCoordinates (AdjoinRoot.of yAffinePolynomial Polynomial.X) =
      -AdjoinRoot.of yAffinePolynomial Polynomial.X := by
  simp [yNegCoordinates]

private theorem yNegCoordinates_V :
    yNegCoordinates (AdjoinRoot.root yAffinePolynomial) =
      -AdjoinRoot.root yAffinePolynomial := by
  simp [yNegCoordinates]

private theorem zNegCoordinates_over :
    zNegCoordinates.comp (algebraMap ℂ W.toAffine.CoordinateRing) =
      algebraMap ℂ W.toAffine.CoordinateRing := by
  ext c
  change zNegCoordinates ((AdjoinRoot.mk W.toAffine.polynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [zNegCoordinates, AdjoinRoot.algebraMap_eq']

private theorem yNegCoordinates_over :
    yNegCoordinates.comp (algebraMap ℂ YCoordinateRing) =
      algebraMap ℂ YCoordinateRing := by
  ext c
  change yNegCoordinates ((AdjoinRoot.mk yAffinePolynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [yNegCoordinates, AdjoinRoot.algebraMap_eq']

private noncomputable def zChartNeg : zChart.toScheme ⟶ E.left :=
  zChartIso.hom ≫ Spec.map (CommRingCat.ofHom zNegCoordinates) ≫ zChartMap

private noncomputable def yChartNeg : yChart.toScheme ⟶ E.left :=
  yChartIso.hom ≫ Spec.map (CommRingCat.ofHom yNegCoordinates) ≫ yChartMap

private theorem zChartNeg_over : zChartNeg ≫ E.hom = zChart.ι ≫ E.hom := by
  rw [zChartNeg, Category.assoc, Category.assoc, zChartMap_over, ← Spec.map_comp]
  rw [show CommRingCat.ofHom (algebraMap ℂ W.toAffine.CoordinateRing) ≫
      CommRingCat.ofHom zNegCoordinates =
        CommRingCat.ofHom (algebraMap ℂ W.toAffine.CoordinateRing) by
    apply CommRingCat.hom_ext
    exact zNegCoordinates_over]
  rw [← zChartMap_over]
  simp [zChartMap, Category.assoc]

private theorem yChartNeg_over : yChartNeg ≫ E.hom = yChart.ι ≫ E.hom := by
  rw [yChartNeg, Category.assoc, Category.assoc, yChartMap_over, ← Spec.map_comp]
  rw [show CommRingCat.ofHom (algebraMap ℂ YCoordinateRing) ≫
      CommRingCat.ofHom yNegCoordinates =
        CommRingCat.ofHom (algebraMap ℂ YCoordinateRing) by
    apply CommRingCat.hom_ext
    exact yNegCoordinates_over]
  rw [← yChartMap_over]
  simp [yChartMap, Category.assoc]

private noncomputable def yOverlapNeg :
    Localization.Away (AdjoinRoot.root yAffinePolynomial) →+*
      Localization.Away (AdjoinRoot.root yAffinePolynomial) :=
  IsLocalization.Away.lift
    (S := Localization.Away (AdjoinRoot.root yAffinePolynomial))
    (P := Localization.Away (AdjoinRoot.root yAffinePolynomial))
    (AdjoinRoot.root yAffinePolynomial)
    (g := (algebraMap YCoordinateRing
      (Localization.Away (AdjoinRoot.root yAffinePolynomial))).comp yNegCoordinates) (by
      rw [RingHom.comp_apply, yNegCoordinates_V]
      simpa only [map_neg] using (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (AdjoinRoot.root yAffinePolynomial))
        (AdjoinRoot.root yAffinePolynomial)).neg)

private theorem yOverlapNeg_algebraMap (a : YCoordinateRing) :
    yOverlapNeg (algebraMap YCoordinateRing
      (Localization.Away (AdjoinRoot.root yAffinePolynomial)) a) =
      algebraMap YCoordinateRing
        (Localization.Away (AdjoinRoot.root yAffinePolynomial)) (yNegCoordinates a) := by
  simp [yOverlapNeg, IsLocalization.Away.lift_eq]

private theorem yOverlapNeg_invSelf :
    yOverlapNeg (IsLocalization.Away.invSelf (AdjoinRoot.root yAffinePolynomial)) =
      -IsLocalization.Away.invSelf (AdjoinRoot.root yAffinePolynomial) := by
  let a : Localization.Away (AdjoinRoot.root yAffinePolynomial) :=
    algebraMap YCoordinateRing _ (AdjoinRoot.root yAffinePolynomial)
  have ha : IsUnit a := IsLocalization.Away.algebraMap_isUnit _
  apply ha.mul_left_cancel
  have hm : (-a) * yOverlapNeg
      (IsLocalization.Away.invSelf (AdjoinRoot.root yAffinePolynomial)) = 1 := by
    calc
      (-a) * yOverlapNeg (IsLocalization.Away.invSelf
          (AdjoinRoot.root yAffinePolynomial)) =
          yOverlapNeg a * yOverlapNeg (IsLocalization.Away.invSelf
            (AdjoinRoot.root yAffinePolynomial)) := by
            rw [yOverlapNeg_algebraMap, yNegCoordinates_V, map_neg]
      _ = yOverlapNeg (a * IsLocalization.Away.invSelf
          (AdjoinRoot.root yAffinePolynomial)) := (map_mul _ _ _).symm
      _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
  calc
    a * yOverlapNeg (IsLocalization.Away.invSelf
        (AdjoinRoot.root yAffinePolynomial)) = -1 := by linear_combination -hm
    _ = a * (-IsLocalization.Away.invSelf
        (AdjoinRoot.root yAffinePolynomial)) := by
      rw [mul_neg, IsLocalization.Away.mul_invSelf]

public theorem CubicGroupProofsPart1.yToZCoordinates_over :
    yToZCoordinates.comp (algebraMap ℂ W.toAffine.CoordinateRing) =
      algebraMap ℂ (Localization.Away (AdjoinRoot.root yAffinePolynomial)) := by
  have h := congrArg (fun f : Spec ↧(Localization.Away
      (AdjoinRoot.root yAffinePolynomial)) ⟶ E.left ↦ f ≫ E.hom)
    transition_agreement_y
  simp only [Category.assoc, zChartMap_over, yChartMap_over, ← Spec.map_comp] at h
  have hr := congrArg (fun f ↦ (Spec.homEquiv f).hom) h
  apply RingHom.ext
  intro c
  have hc := DFunLike.congr_fun hr c
  calc
    yToZCoordinates ((algebraMap ℂ W.toAffine.CoordinateRing) c) =
        (algebraMap YCoordinateRing _)
          ((algebraMap ℂ YCoordinateRing) c) := by
            simpa [Spec.homEquiv_apply] using hc
    _ = (algebraMap ℂ _) c := by
      exact DFunLike.congr_fun
        (IsScalarTower.algebraMap_eq ℂ YCoordinateRing
          (Localization.Away (AdjoinRoot.root yAffinePolynomial))) c

private theorem yOverlapNeg_transition :
    yOverlapNeg.comp yToZCoordinates = yToZCoordinates.comp zNegCoordinates := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [show zNegCoordinates
          ((AdjoinRoot.of W.toAffine.polynomial) (Polynomial.C c)) =
          (AdjoinRoot.of W.toAffine.polynomial) (Polynomial.C c) by
        simp [zNegCoordinates]]
      change yOverlapNeg (yToZCoordinates
          ((AdjoinRoot.of W.toAffine.polynomial) (Polynomial.C c))) =
        yToZCoordinates ((AdjoinRoot.of W.toAffine.polynomial) (Polynomial.C c))
      change yOverlapNeg (yToZCoordinates (algebraMap ℂ _ c)) =
        yToZCoordinates (algebraMap ℂ _ c)
      change yOverlapNeg ((yToZCoordinates.comp
        (algebraMap ℂ W.toAffine.CoordinateRing)) c) =
          (yToZCoordinates.comp (algebraMap ℂ W.toAffine.CoordinateRing)) c
      rw [CubicGroupProofsPart1.yToZCoordinates_over]
      calc
        yOverlapNeg ((algebraMap ℂ _) c) =
            yOverlapNeg ((algebraMap YCoordinateRing _)
              ((algebraMap ℂ YCoordinateRing) c)) := by
                congr 1
        _ = (algebraMap YCoordinateRing _)
            (yNegCoordinates ((algebraMap ℂ YCoordinateRing) c)) :=
              yOverlapNeg_algebraMap _
        _ = (algebraMap YCoordinateRing _)
            ((algebraMap ℂ YCoordinateRing) c) := by
              congr 1
              simp [yNegCoordinates, AdjoinRoot.algebraMap_eq']
        _ = (algebraMap ℂ _) c := DFunLike.congr_fun
          (IsScalarTower.algebraMap_eq ℂ YCoordinateRing
            (Localization.Away (AdjoinRoot.root yAffinePolynomial))) c
    · simp [zNegCoordinates_X, yToZCoordinates_x, yOverlapNeg_algebraMap,
        yOverlapNeg_invSelf, yNegCoordinates_U]
  · simp [zNegCoordinates_Y, yToZCoordinates_y, yOverlapNeg_invSelf]

private theorem chartNeg_agree_on_yOverlap :
    Spec.map (CommRingCat.ofHom yToZCoordinates) ≫ zChartIso.inv ≫ zChartNeg =
      Spec.map (CommRingCat.ofHom (algebraMap YCoordinateRing
        (Localization.Away (AdjoinRoot.root yAffinePolynomial)))) ≫
          yChartIso.inv ≫ yChartNeg := by
  rw [zChartNeg, yChartNeg]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [← Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  rw [show CommRingCat.ofHom zNegCoordinates ≫ CommRingCat.ofHom yToZCoordinates =
      CommRingCat.ofHom yToZCoordinates ≫ CommRingCat.ofHom yOverlapNeg by
    apply CommRingCat.hom_ext
    exact yOverlapNeg_transition.symm]
  rw [show CommRingCat.ofHom yNegCoordinates ≫
      CommRingCat.ofHom (algebraMap YCoordinateRing
        (Localization.Away (AdjoinRoot.root yAffinePolynomial))) =
      CommRingCat.ofHom (algebraMap YCoordinateRing
        (Localization.Away (AdjoinRoot.root yAffinePolynomial))) ≫
          CommRingCat.ofHom yOverlapNeg by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (yOverlapNeg_algebraMap a).symm]
  rw [Spec.map_comp, Spec.map_comp]
  simp only [Category.assoc]
  rw [transition_agreement_y]

private noncomputable def yOverlapToE :
    Spec ↧(Localization.Away (AdjoinRoot.root yAffinePolynomial)) ⟶ E.left :=
  Spec.map (CommRingCat.ofHom (algebraMap YCoordinateRing
    (Localization.Away (AdjoinRoot.root yAffinePolynomial)))) ≫ yChartMap

public instance CubicGroupProofsPart1.yChartMap_isOpenImmersion : IsOpenImmersion yChartMap := by
  dsimp [yChartMap]
  infer_instance

private instance : IsOpenImmersion yOverlapToE := by
  dsimp [yOverlapToE]
  infer_instance

private theorem yOverlapToE_opensRange :
    yOverlapToE.opensRange = zChart ⊓ yChart := by
  change (Spec.map (CommRingCat.ofHom (algebraMap YCoordinateRing
    (Localization.Away (AdjoinRoot.root yAffinePolynomial)))) ≫ yChartMap).opensRange = _
  rw [Scheme.Hom.opensRange_comp,
    Scheme.Hom.opensRange_localizationAway
      (R := CommRingCat.of YCoordinateRing) (AdjoinRoot.root yAffinePolynomial),
    ← yChartMap_preimage_z,
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  have hy : yChartMap.opensRange = yChart := by
    change (yChartIso.inv ≫ yChart.ι).opensRange = yChart
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    simp
  rw [hy, inf_comm]

private noncomputable def yOverlapIso :
    Spec ↧(Localization.Away (AdjoinRoot.root yAffinePolynomial)) ≅
      (zChart ⊓ yChart).toScheme :=
  IsOpenImmersion.isoOfRangeEq yOverlapToE (zChart ⊓ yChart).ι (by
    rw [← Scheme.Hom.coe_opensRange, yOverlapToE_opensRange,
      Scheme.Opens.range_ι])

private theorem yOverlapIso_hom_ι :
    yOverlapIso.hom ≫ (zChart ⊓ yChart).ι = yOverlapToE :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private theorem yOverlapIso_hom_to_yChart :
    yOverlapIso.hom ≫ E.left.homOfLE inf_le_right =
      Spec.map (CommRingCat.ofHom (algebraMap YCoordinateRing
        (Localization.Away (AdjoinRoot.root yAffinePolynomial)))) ≫ yChartIso.inv := by
  rw [← cancel_mono yChart.ι]
  simp only [Category.assoc, Scheme.homOfLE_ι, yOverlapIso_hom_ι]
  rfl

private theorem yOverlapIso_hom_to_zChart :
    yOverlapIso.hom ≫ E.left.homOfLE inf_le_left =
      Spec.map (CommRingCat.ofHom yToZCoordinates) ≫ zChartIso.inv := by
  rw [← cancel_mono zChart.ι]
  simp only [Category.assoc, Scheme.homOfLE_ι, yOverlapIso_hom_ι]
  change yOverlapToE = Spec.map (CommRingCat.ofHom yToZCoordinates) ≫ zChartMap
  exact transition_agreement_y.symm

private theorem chartNeg_agree :
    E.left.homOfLE inf_le_left ≫ zChartNeg =
      E.left.homOfLE inf_le_right ≫ yChartNeg := by
  rw [← cancel_epi yOverlapIso.hom]
  rw [← Category.assoc, yOverlapIso_hom_to_zChart,
    ← Category.assoc, yOverlapIso_hom_to_yChart]
  exact chartNeg_agree_on_yOverlap

private theorem chartNeg_pullback :
    pullback.fst zChart.ι yChart.ι ≫ zChartNeg =
      pullback.snd zChart.ι yChart.ι ≫ yChartNeg := by
  rw [← cancel_epi (isPullback_opens_inf zChart yChart).isoPullback.hom]
  simpa [Category.assoc] using chartNeg_agree

private theorem chartNeg_pullback_symm :
    pullback.fst yChart.ι zChart.ι ≫ yChartNeg =
      pullback.snd yChart.ι zChart.ι ≫ zChartNeg := by
  rw [← cancel_epi (pullbackSymmetry zChart.ι yChart.ι).hom]
  simpa [Category.assoc] using chartNeg_pullback.symm

private noncomputable abbrev negCoverOpen : Bool → E.left.Opens
  | false => zChart
  | true => yChart

private theorem negCoverOpen_isCover : TopologicalSpace.IsOpenCover negCoverOpen := by
  change (⨆ b, negCoverOpen b) = ⊤
  rw [iSup_bool_eq]
  change yChart ⊔ zChart = ⊤
  rw [sup_comm, charts_cover]

private noncomputable abbrev negCover : E.left.OpenCover :=
  E.left.openCoverOfIsOpenCover negCoverOpen negCoverOpen_isCover

private noncomputable abbrev negLocal : (b : Bool) → negCover.X b ⟶ E.left
  | false => zChartNeg
  | true => yChartNeg

private theorem negLocal_compatible_ff :
    pullback.fst (negCover.f false) (negCover.f false) ≫ negLocal false =
      pullback.snd (negCover.f false) (negCover.f false) ≫ negLocal false := by
  have h : pullback.fst zChart.ι zChart.ι = pullback.snd zChart.ι zChart.ι :=
    (cancel_mono zChart.ι).mp pullback.condition
  exact congrArg (fun f ↦ f ≫ zChartNeg) h

private theorem negLocal_compatible_ft :
    pullback.fst (negCover.f false) (negCover.f true) ≫ negLocal false =
      pullback.snd (negCover.f false) (negCover.f true) ≫ negLocal true := by
  exact chartNeg_pullback

private theorem negLocal_compatible_tf :
    pullback.fst (negCover.f true) (negCover.f false) ≫ negLocal true =
      pullback.snd (negCover.f true) (negCover.f false) ≫ negLocal false := by
  exact chartNeg_pullback_symm

private theorem negLocal_compatible_tt :
    pullback.fst (negCover.f true) (negCover.f true) ≫ negLocal true =
      pullback.snd (negCover.f true) (negCover.f true) ≫ negLocal true := by
  have h : pullback.fst yChart.ι yChart.ι = pullback.snd yChart.ι yChart.ι :=
    (cancel_mono yChart.ι).mp pullback.condition
  exact congrArg (fun f ↦ f ≫ yChartNeg) h

private theorem negLocal_compatible (b c : Bool) :
    pullback.fst (negCover.f b) (negCover.f c) ≫ negLocal b =
      pullback.snd (negCover.f b) (negCover.f c) ≫ negLocal c := by
  exact Bool.rec (Bool.rec negLocal_compatible_ff negLocal_compatible_ft c)
    (Bool.rec negLocal_compatible_tf negLocal_compatible_tt c) b

public noncomputable def CubicGroupProofsPart1.cubicNeg : E.left ⟶ E.left :=
  negCover.glueMorphisms negLocal negLocal_compatible

private theorem zChart_cubicNeg : zChart.ι ≫ CubicGroupProofsPart1.cubicNeg = zChartNeg := by
  exact negCover.ι_glueMorphisms negLocal negLocal_compatible false

private theorem yChart_cubicNeg : yChart.ι ≫ CubicGroupProofsPart1.cubicNeg = yChartNeg := by
  exact negCover.ι_glueMorphisms negLocal negLocal_compatible true

public theorem CubicGroupProofsPart1.cubicNeg_over : CubicGroupProofsPart1.cubicNeg ≫ E.hom = E.hom := by
  apply Scheme.hom_ext_of_forall
  intro x
  have hx : x ∈ zChart ∨ x ∈ yChart := by
    have h : x ∈ zChart ⊔ yChart := by rw [charts_cover]; trivial
    exact h
  rcases hx with hx | hx
  · refine ⟨zChart, hx, ?_⟩
    rw [← Category.assoc, zChart_cubicNeg, zChartNeg_over]
  · refine ⟨yChart, hx, ?_⟩
    rw [← Category.assoc, yChart_cubicNeg, yChartNeg_over]

@[expose] public noncomputable def CubicGroupProofsPart1.cubicNegOver : E ⟶ E :=
  Over.homMk CubicGroupProofsPart1.cubicNeg CubicGroupProofsPart1.cubicNeg_over

private theorem yChartMap_cubicNeg :
    yChartMap ≫ CubicGroupProofsPart1.cubicNeg =
      Spec.map (CommRingCat.ofHom yNegCoordinates) ≫ yChartMap := by
  calc
    yChartMap ≫ CubicGroupProofsPart1.cubicNeg = yChartIso.inv ≫ (yChart.ι ≫ CubicGroupProofsPart1.cubicNeg) := by rfl
    _ = yChartIso.inv ≫ yChartNeg := by rw [yChart_cubicNeg]
    _ = Spec.map (CommRingCat.ofHom yNegCoordinates) ≫ yChartMap := by
      simp [yChartNeg, Category.assoc]

private theorem zChartMap_cubicNeg :
    zChartMap ≫ CubicGroupProofsPart1.cubicNeg =
      Spec.map (CommRingCat.ofHom zNegCoordinates) ≫ zChartMap := by
  calc
    zChartMap ≫ CubicGroupProofsPart1.cubicNeg = zChartIso.inv ≫ (zChart.ι ≫ CubicGroupProofsPart1.cubicNeg) := by rfl
    _ = zChartIso.inv ≫ zChartNeg := by rw [zChart_cubicNeg]
    _ = Spec.map (CommRingCat.ofHom zNegCoordinates) ≫ zChartMap := by
      simp [zChartNeg, Category.assoc]

public theorem CubicGroupProofsPart1.neg_equation {x y : ℂ} (h : W.toAffine.Equation x y) :
    W.toAffine.Equation x (-y) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  simpa [W, WeierstrassCurve.ofJ1728] using h

private theorem affineEval_comp_zNegCoordinates (x y : ℂ)
    (h : W.toAffine.Equation x y) :
    (affineEval x y h).comp zNegCoordinates =
      affineEval x (-y) (CubicGroupProofsPart1.neg_equation h) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      simp [affineEval, zNegCoordinates, AdjoinRoot.algebraMap_eq']
    · simp [affineEval, zNegCoordinates_X]
  · simp [affineEval, zNegCoordinates_Y]

public theorem CubicGroupProofsPart1.affineComplexPoint_cubicNeg (x y : ℂ)
    (h : W.toAffine.Equation x y) :
    (CubicGroupProofsPart1.affineComplexPoint x y h).left ≫ CubicGroupProofsPart1.cubicNeg =
      (CubicGroupProofsPart1.affineComplexPoint x (-y) (CubicGroupProofsPart1.neg_equation h)).left := by
  rw [CubicGroupProofsPart1.affineComplexPoint_left, CubicGroupProofsPart1.affineComplexPoint_left, Category.assoc,
    zChartMap_cubicNeg, ← Category.assoc, ← Spec.map_comp]
  rw [show CommRingCat.ofHom zNegCoordinates ≫ CommRingCat.ofHom (affineEval x y h) =
      CommRingCat.ofHom (affineEval x (-y) (CubicGroupProofsPart1.neg_equation h)) by
    apply CommRingCat.hom_ext
    exact affineEval_comp_zNegCoordinates x y h]

public theorem CubicGroupProofsPart1.cubicNeg_infinity : infinity ≫ CubicGroupProofsPart1.cubicNeg = infinity := by
  rw [← infinity_chart, Category.assoc]
  rw [yChartMap_cubicNeg]
  simp only [← Category.assoc, ← Spec.map_comp]
  rw [show CommRingCat.ofHom yNegCoordinates ≫
      CommRingCat.ofHom infinityCoordinates =
      CommRingCat.ofHom infinityCoordinates by
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        simp [yNegCoordinates, infinityCoordinates, AdjoinRoot.algebraMap_eq']
      · change infinityCoordinates (yNegCoordinates
          (AdjoinRoot.of yAffinePolynomial Polynomial.X)) = _
        rw [yNegCoordinates_U, map_neg, infinityCoordinates_values.1, neg_zero]
        exact infinityCoordinates_values.1.symm
    · change infinityCoordinates (yNegCoordinates
        (AdjoinRoot.root yAffinePolynomial)) = _
      rw [yNegCoordinates_V, map_neg, infinityCoordinates_values.2, neg_zero]
      exact infinityCoordinates_values.2.symm]

/-- Spec S1: the complex points of `E` are Mathlib's points of `W`, compatibly with the charts. -/
public theorem exists_isCubicPointEquiv_aux :
    ∃ e : ComplexPoint E ≃ W.toAffine.Point, IsCubicPointEquiv e := by
  let g : W.toAffine.Point ≃ ComplexPoint E :=
    Equiv.ofBijective CubicGroupProofsPart1.complexPointOfAffine
      ⟨CubicGroupProofsPart1.complexPointOfAffine_injective, CubicGroupProofsPart1.complexPointOfAffine_surjective⟩
  refine ⟨g.symm, ?_, ?_⟩
  · intro P hP
    have hP' : P = Over.homMk infinity infinity_over := by
      apply Over.OverMorphism.ext
      exact hP
    rw [hP']
    apply g.injective
    rw [g.apply_symm_apply]
    rfl
  · intro x y h P hP
    have hP' : P = CubicGroupProofsPart1.affineComplexPoint x y h.1 := by
      apply Over.OverMorphism.ext
      rw [CubicGroupProofsPart1.affineComplexPoint_left]
      exact hP
    rw [hP']
    apply g.injective
    rw [g.apply_symm_apply]
    rfl

end HodgeLean.Foundations.Curves
