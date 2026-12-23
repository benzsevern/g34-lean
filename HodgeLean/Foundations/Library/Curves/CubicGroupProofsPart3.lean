module

public import HodgeLean.Foundations.Library.Curves.CubicGroupProofsPart2


set_option maxHeartbeats 400000

namespace HodgeLean.Foundations.Curves

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry.ComplexPoint
open scoped TensorProduct

/-! The global addition morphism. Sixteen local pieces (a pair of affine charts, one of the two
homogeneous addition laws of `CubicAddLaws.lean`, an output chart) cover `E ⊗ E`; each one
computes the sum on complex points, so the pieces agree on overlaps because the chart products
are reduced. -/

noncomputable section

/-! Morphisms into `E` from a reduced scheme of finite type over `ℂ` are determined by their
values on complex points. -/

private instance : IsSeparated E.hom := inferInstance

private instance : LocallyOfFiniteType E.hom := inferInstance

private theorem hom_ext_of_complexPoints {X : Scheme} (s : X ⟶ Spec ↧ℂ) [IsReduced X]
    [LocallyOfFiniteType s] {f g : X ⟶ E.left} (hf : f ≫ E.hom = s) (hg : g ≫ E.hom = s)
    (H : ∀ p : Spec ↧ℂ ⟶ X, p ≫ s = 𝟙 _ → p ≫ f = p ≫ g) : f = g := by
  have : LocallyOfFiniteType (f ≫ E.hom) := by rw [hf]; infer_instance
  refine ext_of_apply_eq (K := ℂ) E.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    (hf.trans hg.symm)
  intro x _ hx
  have hp := pointOfClosedPoint_comp s x hx
  obtain ⟨a⟩ : Nonempty (Spec ↧ℂ) := inferInstance
  rw [← pointOfClosedPoint_apply s x hx a]
  change (pointOfClosedPoint s x hx ≫ f) a = (pointOfClosedPoint s x hx ≫ g) a
  rw [H _ hp]

/-- An affine chart of `E` with homogeneous coordinates, normalized at index `j`. -/
private structure CubicChart where
  A : Type
  [cr : CommRing A]
  [alg : Algebra ℂ A]
  [dom : IsDomain A]
  map : Spec ↧A ⟶ E.left
  [isOpen : IsOpenImmersion map]
  over : map ≫ E.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  coords : Fin 3 → A
  isCubic : IsCubicTriple coords
  j : Fin 3
  out : ∀ {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L), IsCubicTriple s →
    ∀ u : L, s j * u = 1 → (A →+* L)
  out_coords : ∀ {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L) (hs : IsCubicTriple s)
    (u : L) (hu : s j * u = 1) (k : Fin 3), out s hs u hu (coords k) = s k * u
  out_algebraMap : ∀ {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L)
    (hs : IsCubicTriple s) (u : L) (hu : s j * u = 1),
    (out s hs u hu).comp (algebraMap ℂ A) = algebraMap ℂ L
  point : ∀ ψ : A →+* ℂ, ψ.comp (algebraMap ℂ A) = RingHom.id ℂ →
    ∃ t : ℂ, t ≠ 0 ∧ ∃ P : W.toAffine.Point,
      Spec.map (CommRingCat.ofHom ψ) ≫ map = (CubicGroupProofsPart1.complexPointOfAffine P).left ∧
        ∀ k, ψ (coords k) = t * cubicHomCoords P k

attribute [instance] CubicChart.cr CubicChart.alg CubicChart.dom CubicChart.isOpen

private instance : IsOpenImmersion zChartMap := by
  dsimp [zChartMap]
  infer_instance

private theorem addA_isCubicTriple : IsCubicTriple (![CubicGroupProofsPart2.addXCoord, CubicGroupProofsPart2.addYCoord, 1] : Fin 3 → CubicGroupProofsPart2.AddA) := by
  simp only [IsCubicTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination CubicGroupProofsPart2.addA_relation

private theorem zOut_eval {L : Type} [CommRing L] [Algebra ℂ L] (a b : L) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℂ L) a) b W.toAffine.polynomial =
      b ^ 2 - a ^ 3 - a := by
  simp [WeierstrassCurve.Affine.polynomial, W, WeierstrassCurve.ofJ1728,
    Polynomial.eval₂_eval₂RingHom_apply, Polynomial.evalEval_C]
  ring

private def zOut {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L) (hs : IsCubicTriple s) (u : L)
    (hu : s 2 * u = 1) : CubicGroupProofsPart2.AddA →+* L :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap ℂ L) (s 0 * u)) (s 1 * u) (by
    rw [zOut_eval]
    unfold IsCubicTriple at hs
    linear_combination u ^ 3 * hs + (s 0 * u * (s 2 * u + 1) - s 1 ^ 2 * u ^ 2) * hu)

private theorem zOut_coords {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L) (hs : IsCubicTriple s)
    (u : L) (hu : s 2 * u = 1) (k : Fin 3) :
    zOut s hs u hu ((![CubicGroupProofsPart2.addXCoord, CubicGroupProofsPart2.addYCoord, 1] : Fin 3 → CubicGroupProofsPart2.AddA) k) = s k * u := by
  fin_cases k
  · simp [zOut, CubicGroupProofsPart2.addXCoord]
  · simp [zOut, CubicGroupProofsPart2.addYCoord]
  · simpa using hu.symm

private theorem zOut_algebraMap {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L)
    (hs : IsCubicTriple s) (u : L) (hu : s 2 * u = 1) :
    (zOut s hs u hu).comp (algebraMap ℂ CubicGroupProofsPart2.AddA) = algebraMap ℂ L := by
  ext c
  change zOut s hs u hu ((AdjoinRoot.mk W.toAffine.polynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [zOut]

private theorem zChart_point (ψ : CubicGroupProofsPart2.AddA →+* ℂ) (hψ : ψ.comp (algebraMap ℂ CubicGroupProofsPart2.AddA) = RingHom.id ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ ∃ P : W.toAffine.Point,
      Spec.map (CommRingCat.ofHom ψ) ≫ zChartMap = (CubicGroupProofsPart1.complexPointOfAffine P).left ∧
        ∀ k, ψ ((![CubicGroupProofsPart2.addXCoord, CubicGroupProofsPart2.addYCoord, 1] : Fin 3 → CubicGroupProofsPart2.AddA) k) = t * cubicHomCoords P k := by
  let x := ψ CubicGroupProofsPart2.addXCoord
  let y := ψ CubicGroupProofsPart2.addYCoord
  have hxy : W.toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff_nonsingular, cubic_nonsingular_iff]
    have h := congrArg ψ CubicGroupProofsPart2.addA_relation
    simp only [map_sub, map_pow, map_zero] at h
    linear_combination h
  have hψ' : ψ = affineEval x y hxy := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        have hc := DFunLike.congr_fun hψ c
        simp only [RingHom.comp_apply, RingHom.id_apply, AdjoinRoot.algebraMap_eq',
          Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply] at hc
        simpa only [RingHom.comp_apply, affineEval, AdjoinRoot.lift_of,
          Polynomial.coe_evalRingHom, Polynomial.eval_C] using hc
      · simp [affineEval, x, CubicGroupProofsPart2.addXCoord]
    · simp [affineEval, y, CubicGroupProofsPart2.addYCoord]
  refine ⟨1, one_ne_zero, .some x y (CubicGroupProofsPart1.W_equation_iff_nonsingular.mp hxy), ?_, ?_⟩
  · rw [hψ']
    rfl
  · intro k
    fin_cases k <;> simp [cubicHomCoords, x, y]

private def zCubicChart : CubicChart where
  A := CubicGroupProofsPart2.AddA
  dom := zCoordinateRing_isDomain
  map := zChartMap
  over := zChartMap_over
  coords := ![CubicGroupProofsPart2.addXCoord, CubicGroupProofsPart2.addYCoord, 1]
  isCubic := addA_isCubicTriple
  j := 2
  out s hs u hu := zOut s hs u hu
  out_coords := zOut_coords
  out_algebraMap := zOut_algebraMap
  point := zChart_point

private abbrev yU : YCoordinateRing := AdjoinRoot.of yAffinePolynomial Polynomial.X
private abbrev yV : YCoordinateRing := AdjoinRoot.root yAffinePolynomial

private theorem yCoords_isCubicTriple : IsCubicTriple (![yU, 1, yV] : Fin 3 → YCoordinateRing) := by
  simp only [IsCubicTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination yChart_equation

private def yOut {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L) (hs : IsCubicTriple s) (w : L)
    (hw : s 1 * w = 1) : YCoordinateRing →+* L :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap ℂ L) (s 0 * w)) (s 2 * w) (by
    simp [yAffinePolynomial, Polynomial.eval₂_eval₂RingHom_apply, Polynomial.evalEval_C]
    unfold IsCubicTriple at hs
    linear_combination w ^ 3 * hs - s 2 * w * (1 + s 1 * w) * hw)

private theorem yOut_coords {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L) (hs : IsCubicTriple s)
    (w : L) (hw : s 1 * w = 1) (k : Fin 3) :
    yOut s hs w hw ((![yU, 1, yV] : Fin 3 → YCoordinateRing) k) = s k * w := by
  fin_cases k
  · simp [yOut, yU]
  · simpa using hw.symm
  · simp [yOut, yV]

private theorem yOut_algebraMap {L : Type} [CommRing L] [Algebra ℂ L] (s : Fin 3 → L)
    (hs : IsCubicTriple s) (w : L) (hw : s 1 * w = 1) :
    (yOut s hs w hw).comp (algebraMap ℂ YCoordinateRing) = algebraMap ℂ L := by
  ext c
  change yOut s hs w hw ((AdjoinRoot.mk yAffinePolynomial)
    (Polynomial.C (Polynomial.C c))) = _
  simp [yOut]

private theorem yChart_point (ψ : YCoordinateRing →+* ℂ)
    (hψ : ψ.comp (algebraMap ℂ YCoordinateRing) = RingHom.id ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ ∃ P : W.toAffine.Point,
      Spec.map (CommRingCat.ofHom ψ) ≫ yChartMap = (CubicGroupProofsPart1.complexPointOfAffine P).left ∧
        ∀ k, ψ ((![yU, 1, yV] : Fin 3 → YCoordinateRing) k) = t * cubicHomCoords P k := by
  let u := ψ yU
  let v := ψ yV
  have huv : v = u ^ 3 + u * v ^ 2 := by
    have h := congrArg ψ yChart_equation
    simpa [u, v] using h
  have hC (c : ℂ) : ψ (AdjoinRoot.of yAffinePolynomial (Polynomial.C c)) = c := by
    have := DFunLike.congr_fun hψ c
    simp only [RingHom.comp_apply, RingHom.id_apply, AdjoinRoot.algebraMap_eq'] at this
    exact this
  by_cases hv : v = 0
  · have hu : u = 0 := CubicGroupProofsPart1.yChart_zero_second_coordinate huv hv
    have hψ' : ψ = infinityCoordinates := by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro c
          have hscalar : infinityCoordinates.comp (algebraMap ℂ YCoordinateRing) =
              RingHom.id ℂ := by
            have hp : Spec.map (CommRingCat.ofHom infinityCoordinates) ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ YCoordinateRing)) = 𝟙 (Spec ↧ℂ) := by
              rw [← yChartMap_over, ← Category.assoc, infinity_chart, infinity_over]
            apply DFunLike.ext
            intro c
            have h' := congrArg Spec.preimage hp
            simpa [Spec.preimage_comp] using
              DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') c
          rw [RingHom.comp_apply, RingHom.comp_apply, hC]
          exact (DFunLike.congr_fun hscalar c).symm
        · change u = infinityCoordinates yU
          rw [hu, infinityCoordinates_values.1]
      · change v = infinityCoordinates yV
        rw [hv, infinityCoordinates_values.2]
    refine ⟨1, one_ne_zero, 0, ?_, ?_⟩
    · rw [hψ', infinity_chart]
      rfl
    · intro k
      fin_cases k
      · simpa [cubicHomCoords] using hu
      · simp [cubicHomCoords]
      · simpa [cubicHomCoords] using hv
  · have hP : W.toAffine.Nonsingular (u / v) (1 / v) := by
      rw [cubic_nonsingular_iff]
      field_simp
      linear_combination huv
    refine ⟨v, hv, .some (u / v) (1 / v) hP, ?_, ?_⟩
    · let ψ' := IsLocalization.Away.lift (S := Localization.Away yV) yV
        (g := ψ) (isUnit_iff_ne_zero.mpr hv)
      have hψψ' : ψ = ψ'.comp (algebraMap YCoordinateRing (Localization.Away yV)) :=
        (IsLocalization.Away.lift_comp _ _).symm
      have hinv : ψ' (IsLocalization.Away.invSelf yV) = 1 / v := by
        have h := congrArg ψ' (IsLocalization.Away.mul_invSelf yV (S := Localization.Away yV))
        rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h
        field_simp
        linear_combination h
      have heval : ψ'.comp yToZCoordinates = affineEval (u / v) (1 / v) hP.1 := by
        apply AdjoinRoot.ringHom_ext
        · apply Polynomial.ringHom_ext
          · intro c
            have h1 := DFunLike.congr_fun CubicGroupProofsPart1.yToZCoordinates_over c
            simp only [RingHom.comp_apply] at h1 ⊢
            change ψ' (yToZCoordinates (algebraMap ℂ _ c)) = _
            rw [h1, IsScalarTower.algebraMap_apply ℂ YCoordinateRing (Localization.Away yV),
              IsLocalization.Away.lift_eq]
            simp only [affineEval, AdjoinRoot.lift_of, Polynomial.coe_evalRingHom,
              Polynomial.eval_C]
            exact hC c
          · simp only [RingHom.comp_apply]
            rw [yToZCoordinates_x, map_mul, IsLocalization.Away.lift_eq, hinv]
            simp [affineEval, u]
            ring
        · simp only [RingHom.comp_apply]
          rw [yToZCoordinates_y, hinv]
          simp [affineEval]
      change Spec.map (CommRingCat.ofHom ψ) ≫ yChartMap =
        Spec.map (CommRingCat.ofHom (affineEval (u / v) (1 / v) hP.1)) ≫ zChartMap
      have e₁ : Spec.map (CommRingCat.ofHom ψ) = Spec.map (CommRingCat.ofHom ψ') ≫
          Spec.map (CommRingCat.ofHom (algebraMap YCoordinateRing (Localization.Away yV))) := by
        rw [← Spec.map_comp, hψψ']
        rfl
      have e₂ : Spec.map (CommRingCat.ofHom (affineEval (u / v) (1 / v) hP.1)) =
          Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom yToZCoordinates) := by
        rw [← Spec.map_comp, ← heval]
        rfl
      rw [e₁, e₂, Category.assoc, Category.assoc, transition_agreement_y]
    · intro k
      fin_cases k
      · simp [cubicHomCoords, u]
        field_simp
      · simp [cubicHomCoords]
        field_simp
      · simp [cubicHomCoords, v]

private def yCubicChart : CubicChart where
  A := YCoordinateRing
  dom := yCoordinateRing_isDomain
  map := yChartMap
  over := yChartMap_over
  coords := ![yU, 1, yV]
  isCubic := yCoords_isCubicTriple
  j := 1
  out s hs u hu := yOut s hs u hu
  out_coords := yOut_coords
  out_algebraMap := yOut_algebraMap
  point := yChart_point

private def cubicChart : Bool → CubicChart
  | false => zCubicChart
  | true => yCubicChart

private abbrev PairRing (b : Bool × Bool) : Type := (cubicChart b.1).A ⊗[ℂ] (cubicChart b.2).A

private def pairLeft (b : Bool × Bool) : Fin 3 → PairRing b := fun k ↦
  Algebra.TensorProduct.includeLeftRingHom ((cubicChart b.1).coords k)

private def pairRight (b : Bool × Bool) : Fin 3 → PairRing b := fun k ↦
  Algebra.TensorProduct.includeRight ((cubicChart b.2).coords k)

private def cubicLaw (ℓ : Bool) {R : Type*} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  cond ℓ (cubicLawY p q) (cubicLawZ p q)

private theorem cubicLaw_isCubicTriple (ℓ : Bool) {R : Type*} [CommRing R] {p q : Fin 3 → R}
    (hp : IsCubicTriple p) (hq : IsCubicTriple q) : IsCubicTriple (cubicLaw ℓ p q) := by
  cases ℓ
  · exact cubicLawZ_isCubicTriple hp hq
  · exact cubicLawY_isCubicTriple hp hq

private theorem cubicLaw_smul (ℓ : Bool) {R : Type*} [CommRing R] (c d : R) (p q : Fin 3 → R) :
    cubicLaw ℓ (fun k ↦ c * p k) (fun k ↦ d * q k) =
      fun k ↦ c ^ 2 * d ^ 2 * cubicLaw ℓ p q k := by
  cases ℓ
  · exact cubicLawZ_smul c d p q
  · exact cubicLawY_smul c d p q

private theorem map_cubicLaw (ℓ : Bool) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : Fin 3 → R) (k : Fin 3) :
    f (cubicLaw ℓ p q k) = cubicLaw ℓ (fun i ↦ f (p i)) (fun i ↦ f (q i)) k := by
  cases ℓ
  · exact map_cubicLawZ f p q k
  · exact map_cubicLawY f p q k

private theorem cubicLaw_correct (ℓ : Bool) (P Q : W.toAffine.Point)
    (h : cubicLaw ℓ (cubicHomCoords P) (cubicHomCoords Q) 1 ≠ 0 ∨
      cubicLaw ℓ (cubicHomCoords P) (cubicHomCoords Q) 2 ≠ 0) :
    cubicProjPoint (cubicLaw ℓ (cubicHomCoords P) (cubicHomCoords Q))
      (cubicLaw_isCubicTriple ℓ (cubicHomCoords_isCubicTriple P)
        (cubicHomCoords_isCubicTriple Q)) = P + Q := by
  cases ℓ
  · exact cubicLawZ_correct P Q h
  · exact cubicLawY_correct P Q h

private theorem pairLeft_isCubicTriple (b : Bool × Bool) : IsCubicTriple (pairLeft b) := by
  have h := congrArg (Algebra.TensorProduct.includeLeftRingHom (R := ℂ)
    (A := (cubicChart b.1).A) (B := (cubicChart b.2).A)) (cubicChart b.1).isCubic
  unfold IsCubicTriple at h ⊢
  simp only [pairLeft, map_mul, map_pow, map_add] at h ⊢
  exact h

private theorem pairRight_isCubicTriple (b : Bool × Bool) : IsCubicTriple (pairRight b) := by
  have h := congrArg (Algebra.TensorProduct.includeRight (R := ℂ)
    (A := (cubicChart b.1).A) (B := (cubicChart b.2).A)) (cubicChart b.2).isCubic
  unfold IsCubicTriple at h ⊢
  simp only [pairRight, map_mul, map_pow, map_add] at h ⊢
  exact h

private abbrev PieceIndex : Type := (Bool × Bool) × Bool × Bool

private def pieceTriple (i : PieceIndex) : Fin 3 → PairRing i.1 :=
  cubicLaw i.2.1 (pairLeft i.1) (pairRight i.1)

private theorem pieceTriple_isCubicTriple (i : PieceIndex) : IsCubicTriple (pieceTriple i) :=
  cubicLaw_isCubicTriple _ (pairLeft_isCubicTriple _) (pairRight_isCubicTriple _)

private abbrev PieceRing (i : PieceIndex) : Type :=
  Localization.Away (pieceTriple i (cubicChart i.2.2).j)

private def pieceValues (i : PieceIndex) : Fin 3 → PieceRing i := fun k ↦
  algebraMap (PairRing i.1) (PieceRing i) (pieceTriple i k)

private theorem pieceValues_isCubicTriple (i : PieceIndex) : IsCubicTriple (pieceValues i) := by
  have h := congrArg (algebraMap (PairRing i.1) (PieceRing i)) (pieceTriple_isCubicTriple i)
  unfold IsCubicTriple at h ⊢
  simp only [pieceValues, map_mul, map_pow, map_add] at h ⊢
  exact h

private theorem pieceValues_inv (i : PieceIndex) :
    pieceValues i (cubicChart i.2.2).j * IsLocalization.Away.invSelf
      (pieceTriple i (cubicChart i.2.2).j) = 1 :=
  IsLocalization.Away.mul_invSelf _

private def pieceOut (i : PieceIndex) : (cubicChart i.2.2).A →+* PieceRing i :=
  (cubicChart i.2.2).out (pieceValues i) (pieceValues_isCubicTriple i) _ (pieceValues_inv i)

private def pieceLocal (i : PieceIndex) : Spec ↧(PieceRing i) ⟶ E.left :=
  Spec.map (CommRingCat.ofHom (pieceOut i)) ≫ (cubicChart i.2.2).map

private def pairMap (b : Bool × Bool) : Spec ↧(PairRing b) ⟶ (E ⊗ E).left :=
  (pullbackSpecIso ℂ (cubicChart b.1).A (cubicChart b.2).A).inv ≫
    pullback.map _ _ _ _ (cubicChart b.1).map (cubicChart b.2).map (𝟙 _)
      (by rw [Category.comp_id, (cubicChart b.1).over])
      (by rw [Category.comp_id, (cubicChart b.2).over])

private instance (b : Bool × Bool) : IsOpenImmersion (pairMap b) := by
  dsimp [pairMap]
  infer_instance

private def pieceMap (i : PieceIndex) : Spec ↧(PieceRing i) ⟶ (E ⊗ E).left :=
  Spec.map (CommRingCat.ofHom (algebraMap (PairRing i.1) (PieceRing i))) ≫ pairMap i.1

private instance (i : PieceIndex) : IsOpenImmersion (pieceMap i) := by
  dsimp [pieceMap]
  infer_instance

private theorem pairMap_fst (b : Bool × Bool) :
    pairMap b ≫ pullback.fst E.hom E.hom =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        (cubicChart b.1).map := by
  rw [pairMap, Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]

private theorem pairMap_snd (b : Bool × Bool) :
    pairMap b ≫ pullback.snd E.hom E.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℂ)
        (A := (cubicChart b.1).A) (B := (cubicChart b.2).A)).toRingHom) ≫
        (cubicChart b.2).map := by
  rw [pairMap, Category.assoc, pullback.lift_snd, ← Category.assoc, pullbackSpecIso_inv_snd]
  rfl

private theorem pairMap_over (b : Bool × Bool) :
    pairMap b ≫ (E ⊗ E).hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (PairRing b))) := by
  rw [Over.tensorObj_hom, ← Category.assoc, pairMap_fst, Category.assoc, (cubicChart b.1).over,
    ← Spec.map_comp]
  rfl

private theorem pieceMap_over (i : PieceIndex) :
    pieceMap i ≫ (E ⊗ E).hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i))) := by
  rw [pieceMap, Category.assoc, pairMap_over, ← Spec.map_comp]
  congr 1

private theorem pieceLocal_over (i : PieceIndex) :
    pieceLocal i ≫ E.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i))) := by
  rw [pieceLocal, Category.assoc, (cubicChart i.2.2).over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (cubicChart i.2.2).out_algebraMap _ _ _ _

/-- A complex point of an affine `ℂ`-scheme is a `ℂ`-algebra map to `ℂ`. -/
private theorem exists_ringHom_of_point {R : Type} [CommRing R] [Algebra ℂ R]
    (r : Spec ↧ℂ ⟶ Spec ↧R)
    (hr : r ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = 𝟙 _) :
    ∃ ρ : R →+* ℂ, ρ.comp (algebraMap ℂ R) = RingHom.id ℂ ∧
      r = Spec.map (CommRingCat.ofHom ρ) := by
  refine ⟨(Spec.preimage r).hom, ?_, by simp⟩
  have h := congrArg Spec.preimage hr
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at h
  exact congrArg CommRingCat.Hom.hom h

private noncomputable def cubicPointEquiv : W.toAffine.Point ≃ ComplexPoint E :=
  Equiv.ofBijective CubicGroupProofsPart1.complexPointOfAffine
    ⟨CubicGroupProofsPart1.complexPointOfAffine_injective, CubicGroupProofsPart1.complexPointOfAffine_surjective⟩

open scoped Classical in
/-- The point of `W` attached to a complex point of `E`, or zero for a morphism not over `ℂ`. -/
private def pointOf (p : Spec ↧ℂ ⟶ E.left) : W.toAffine.Point :=
  if h : p ≫ E.hom = 𝟙 _ then cubicPointEquiv.symm (Over.homMk p h) else 0

private theorem pointOf_left (P : W.toAffine.Point) : pointOf (CubicGroupProofsPart1.complexPointOfAffine P).left = P := by
  have h : (CubicGroupProofsPart1.complexPointOfAffine P).left ≫ E.hom = 𝟙 (Spec ↧ℂ) := Over.w (CubicGroupProofsPart1.complexPointOfAffine P)
  simp only [pointOf, h, ↓reduceDIte]
  apply cubicPointEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The sum of the two components of a complex point of `E ⊗ E`. -/
private def cubicAddPoint (q : Spec ↧ℂ ⟶ (E ⊗ E).left) : Spec ↧ℂ ⟶ E.left :=
  (CubicGroupProofsPart1.complexPointOfAffine (pointOf (q ≫ pullback.fst _ _) + pointOf (q ≫ pullback.snd _ _))).left

private theorem cubicHomCoords_ne (P : W.toAffine.Point) :
    cubicHomCoords P 1 ≠ 0 ∨ cubicHomCoords P 2 ≠ 0 := by
  cases P with
  | zero => left; simp [cubicHomCoords]
  | some x y h => right; simp [cubicHomCoords]

private theorem cubicProjPoint_congr {s s' : Fin 3 → ℂ} (h : s = s') (hs : IsCubicTriple s)
    (hs' : IsCubicTriple s') : cubicProjPoint s hs = cubicProjPoint s' hs' := by
  subst h
  rfl

private theorem includeLeft_over {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (Ψ : A ⊗[ℂ] B →+* ℂ) (hΨ : Ψ.comp (algebraMap ℂ (A ⊗[ℂ] B)) = RingHom.id ℂ) :
    (Ψ.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap ℂ A) = RingHom.id ℂ := by
  ext c
  have := DFunLike.congr_fun hΨ c
  simpa [Algebra.TensorProduct.algebraMap_apply] using this

private theorem includeRight_over {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (Ψ : A ⊗[ℂ] B →+* ℂ) (hΨ : Ψ.comp (algebraMap ℂ (A ⊗[ℂ] B)) = RingHom.id ℂ) :
    (Ψ.comp (Algebra.TensorProduct.includeRight (R := ℂ) (A := A) (B := B)).toRingHom).comp
      (algebraMap ℂ B) = RingHom.id ℂ := by
  ext c
  have := DFunLike.congr_fun hΨ c
  simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes] at this ⊢
  exact this

private theorem pairMap_spec (b : Bool × Bool) (Ψ : PairRing b →+* ℂ) :
    Spec.map (CommRingCat.ofHom Ψ) ≫ pairMap b ≫ pullback.fst E.hom E.hom =
        Spec.map (CommRingCat.ofHom (Ψ.comp Algebra.TensorProduct.includeLeftRingHom)) ≫
          (cubicChart b.1).map ∧
      Spec.map (CommRingCat.ofHom Ψ) ≫ pairMap b ≫ pullback.snd E.hom E.hom =
        Spec.map (CommRingCat.ofHom (Ψ.comp (Algebra.TensorProduct.includeRight (R := ℂ)
          (A := (cubicChart b.1).A) (B := (cubicChart b.2).A)).toRingHom)) ≫
          (cubicChart b.2).map := by
  constructor
  · rw [pairMap_fst, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [pairMap_snd, ← Category.assoc, ← Spec.map_comp]
    rfl

private theorem pieceTriple_values (i : PieceIndex) (Ψ : PairRing i.1 →+* ℂ) {t₁ t₂ : ℂ}
    {P₁ P₂ : W.toAffine.Point}
    (hv₁ : ∀ k, (Ψ.comp Algebra.TensorProduct.includeLeftRingHom) ((cubicChart i.1.1).coords k) =
      t₁ * cubicHomCoords P₁ k)
    (hv₂ : ∀ k, (Ψ.comp (Algebra.TensorProduct.includeRight (R := ℂ)
      (A := (cubicChart i.1.1).A) (B := (cubicChart i.1.2).A)).toRingHom)
        ((cubicChart i.1.2).coords k) = t₂ * cubicHomCoords P₂ k) (k : Fin 3) :
    Ψ (pieceTriple i k) =
      t₁ ^ 2 * t₂ ^ 2 * cubicLaw i.2.1 (cubicHomCoords P₁) (cubicHomCoords P₂) k := by
  rw [pieceTriple, map_cubicLaw]
  have e₁ : (fun k ↦ Ψ (pairLeft i.1 k)) = fun k ↦ t₁ * cubicHomCoords P₁ k := funext hv₁
  have e₂ : (fun k ↦ Ψ (pairRight i.1 k)) = fun k ↦ t₂ * cubicHomCoords P₂ k := funext hv₂
  rw [e₁, e₂, cubicLaw_smul]

private theorem pieceLocal_point (i : PieceIndex) (r : Spec ↧ℂ ⟶ Spec ↧(PieceRing i))
    (hr : r ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i))) = 𝟙 _) :
    r ≫ pieceLocal i = cubicAddPoint (r ≫ pieceMap i) := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_ringHom_of_point r hr
  set Ψ : PairRing i.1 →+* ℂ := ρ.comp (algebraMap (PairRing i.1) (PieceRing i)) with hΨ
  have hΨalg : Ψ.comp (algebraMap ℂ (PairRing i.1)) = RingHom.id ℂ := by
    rw [hΨ, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hρ]
  obtain ⟨t₁, ht₁, P₁, hP₁, hv₁⟩ := (cubicChart i.1.1).point _ (includeLeft_over Ψ hΨalg)
  obtain ⟨t₂, ht₂, P₂, hP₂, hv₂⟩ := (cubicChart i.1.2).point _ (includeRight_over Ψ hΨalg)
  have hspec := pairMap_spec i.1 Ψ
  have hfst : (Spec.map (CommRingCat.ofHom ρ) ≫ pieceMap i) ≫ pullback.fst E.hom E.hom =
      (CubicGroupProofsPart1.complexPointOfAffine P₁).left := by
    rw [← hP₁, ← hspec.1, pieceMap]
    simp only [Category.assoc]
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp]
    rfl
  have hsnd : (Spec.map (CommRingCat.ofHom ρ) ≫ pieceMap i) ≫ pullback.snd E.hom E.hom =
      (CubicGroupProofsPart1.complexPointOfAffine P₂).left := by
    rw [← hP₂, ← hspec.2, pieceMap]
    simp only [Category.assoc]
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp]
    rfl
  set χ := ρ.comp (pieceOut i) with hχdef
  have hχ : χ.comp (algebraMap ℂ _) = RingHom.id ℂ := by
    rw [hχdef, RingHom.comp_assoc, pieceOut, (cubicChart i.2.2).out_algebraMap, hρ]
  obtain ⟨t₃, ht₃, P₃, hP₃, hv₃⟩ := (cubicChart i.2.2).point χ hχ
  set lam := ρ (IsLocalization.Away.invSelf (pieceTriple i (cubicChart i.2.2).j)) with hlamdef
  have hout (k : Fin 3) : χ ((cubicChart i.2.2).coords k) = Ψ (pieceTriple i k) * lam := by
    rw [hχdef, RingHom.comp_apply, pieceOut, (cubicChart i.2.2).out_coords, map_mul]
    rfl
  have hlam : Ψ (pieceTriple i (cubicChart i.2.2).j) * lam = 1 := by
    have h := congrArg ρ (pieceValues_inv i)
    rw [map_mul, map_one] at h
    exact h
  have hlam0 : lam ≠ 0 := right_ne_zero_of_mul_eq_one hlam
  have hval := pieceTriple_values i Ψ hv₁ hv₂
  have hlaw : cubicLaw i.2.1 (cubicHomCoords P₁) (cubicHomCoords P₂) =
      fun k ↦ t₃ / (t₁ ^ 2 * t₂ ^ 2 * lam) * cubicHomCoords P₃ k := by
    funext k
    have h := hv₃ k
    rw [hout, hval] at h
    field_simp
    linear_combination h
  have hc : t₃ / (t₁ ^ 2 * t₂ ^ 2 * lam) ≠ 0 := by
    have := pow_ne_zero 2 ht₁
    have := pow_ne_zero 2 ht₂
    positivity
  have hne : cubicLaw i.2.1 (cubicHomCoords P₁) (cubicHomCoords P₂) 1 ≠ 0 ∨
      cubicLaw i.2.1 (cubicHomCoords P₁) (cubicHomCoords P₂) 2 ≠ 0 := by
    rw [hlaw]
    rcases cubicHomCoords_ne P₃ with h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (mul_ne_zero hc h)
  have hsum : P₁ + P₂ = P₃ := by
    rw [← cubicLaw_correct _ P₁ P₂ hne]
    rw [cubicProjPoint_congr hlaw _ (by
      rw [← hlaw]
      exact cubicLaw_isCubicTriple _ (cubicHomCoords_isCubicTriple P₁)
        (cubicHomCoords_isCubicTriple P₂))]
    rw [cubicProjPoint_smul (cubicHomCoords_isCubicTriple P₃) hc, cubicProjPoint_homCoords]
  calc Spec.map (CommRingCat.ofHom ρ) ≫ pieceLocal i =
        Spec.map (CommRingCat.ofHom χ) ≫ (cubicChart i.2.2).map := by
          rw [pieceLocal, ← Category.assoc, ← Spec.map_comp]
          rfl
    _ = (CubicGroupProofsPart1.complexPointOfAffine P₃).left := hP₃
    _ = cubicAddPoint (Spec.map (CommRingCat.ofHom ρ) ≫ pieceMap i) := by
          rw [cubicAddPoint, hfst, hsnd, pointOf_left, pointOf_left, hsum]

private theorem infinityCoordinates_comp :
    infinityCoordinates.comp (algebraMap ℂ YCoordinateRing) = RingHom.id ℂ := by
  have hp : Spec.map (CommRingCat.ofHom infinityCoordinates) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ YCoordinateRing)) = 𝟙 (Spec ↧ℂ) := by
    rw [← yChartMap_over, ← Category.assoc, infinity_chart, infinity_over]
  apply DFunLike.ext
  intro c
  have h' := congrArg Spec.preimage hp
  simpa [Spec.preimage_comp] using DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') c

private theorem affineEval_comp (x y : ℂ) (h : W.toAffine.Equation x y) :
    (affineEval x y h).comp (algebraMap ℂ W.toAffine.CoordinateRing) = RingHom.id ℂ := by
  ext c
  change (affineEval x y h)
    ((AdjoinRoot.mk W.toAffine.polynomial) (Polynomial.C (Polynomial.C c))) = c
  simp [affineEval]

/-- Every complex point of `E` lies in one of the two charts. -/
private theorem exists_chart_point (p : Spec ↧ℂ ⟶ E.left) (hp : p ≫ E.hom = 𝟙 _) :
    ∃ b : Bool, ∃ ψ : (cubicChart b).A →+* ℂ, ψ.comp (algebraMap ℂ _) = RingHom.id ℂ ∧
      Spec.map (CommRingCat.ofHom ψ) ≫ (cubicChart b).map = p := by
  let P : ComplexPoint E := Over.homMk p hp
  by_cases hP : P = Over.homMk infinity infinity_over
  · refine ⟨true, infinityCoordinates, infinityCoordinates_comp, ?_⟩
    have := congrArg Over.Hom.left hP
    exact infinity_chart.trans this.symm
  · obtain ⟨x, y, h, hxy⟩ := CubicGroupProofsPart1.zChart_factorization P (CubicGroupProofsPart1.mem_zChart_of_ne_infinity P hP)
    exact ⟨false, affineEval x y h, affineEval_comp x y h, hxy.symm⟩

private theorem exists_piece_lift (i : PieceIndex) (Ψ : PairRing i.1 →+* ℂ)
    (hne : Ψ (pieceTriple i (cubicChart i.2.2).j) ≠ 0) (q : Spec ↧ℂ ⟶ (E ⊗ E).left)
    (hq : Spec.map (CommRingCat.ofHom Ψ) ≫ pairMap i.1 = q) :
    ∃ r : Spec ↧ℂ ⟶ Spec ↧(PieceRing i), r ≫ pieceMap i = q := by
  let ρ : PieceRing i →+* ℂ := IsLocalization.Away.lift (S := PieceRing i)
    (pieceTriple i (cubicChart i.2.2).j) (g := Ψ) (isUnit_iff_ne_zero.mpr hne)
  have hρ : ρ.comp (algebraMap (PairRing i.1) (PieceRing i)) = Ψ :=
    IsLocalization.Away.lift_comp _ _
  refine ⟨Spec.map (CommRingCat.ofHom ρ), ?_⟩
  rw [pieceMap, ← Category.assoc, ← Spec.map_comp, ← hq, ← hρ]
  rfl

/-- Every complex point of `E ⊗ E` lies in one of the sixteen pieces. -/
private theorem exists_piece_point (q : Spec ↧ℂ ⟶ (E ⊗ E).left) (hq : q ≫ (E ⊗ E).hom = 𝟙 _) :
    ∃ i : PieceIndex, ∃ r : Spec ↧ℂ ⟶ Spec ↧(PieceRing i), r ≫ pieceMap i = q := by
  have hq₁ : (q ≫ pullback.fst E.hom E.hom) ≫ E.hom = 𝟙 _ := by
    rw [Category.assoc]
    exact hq
  have hq₂ : (q ≫ pullback.snd E.hom E.hom) ≫ E.hom = 𝟙 _ := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact hq₁
  obtain ⟨b₁, ψ₁, hψ₁, h₁⟩ := exists_chart_point _ hq₁
  obtain ⟨b₂, ψ₂, hψ₂, h₂⟩ := exists_chart_point _ hq₂
  let ψ₁' : (cubicChart b₁).A →ₐ[ℂ] ℂ :=
    { toRingHom := ψ₁, commutes' := fun c ↦ DFunLike.congr_fun hψ₁ c }
  let ψ₂' : (cubicChart b₂).A →ₐ[ℂ] ℂ :=
    { toRingHom := ψ₂, commutes' := fun c ↦ DFunLike.congr_fun hψ₂ c }
  let Ψ' := Algebra.TensorProduct.lift ψ₁' ψ₂' (fun _ _ ↦ Commute.all _ _)
  let Ψ : PairRing (b₁, b₂) →+* ℂ := Ψ'.toRingHom
  have hΨalg : Ψ.comp (algebraMap ℂ (PairRing (b₁, b₂))) = RingHom.id ℂ := by
    ext c
    exact Ψ'.commutes c
  have hΨ₁ : Ψ.comp Algebra.TensorProduct.includeLeftRingHom = ψ₁ := by
    ext a
    simp [Ψ, Ψ', ψ₁']
  have hΨ₂ : Ψ.comp (Algebra.TensorProduct.includeRight (R := ℂ)
      (A := (cubicChart b₁).A) (B := (cubicChart b₂).A)).toRingHom = ψ₂ := by
    ext a
    simp [Ψ, Ψ', ψ₂']
  have hΨq : Spec.map (CommRingCat.ofHom Ψ) ≫ pairMap (b₁, b₂) = q := by
    have hspec := pairMap_spec (b₁, b₂) Ψ
    apply pullback.hom_ext
    · rw [Category.assoc, hspec.1]
      exact (congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f) ≫ (cubicChart b₁).map) hΨ₁).trans h₁
    · rw [Category.assoc, hspec.2]
      exact (congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f) ≫ (cubicChart b₂).map) hΨ₂).trans h₂
  obtain ⟨t₁, ht₁, P₁, -, hv₁⟩ := (cubicChart b₁).point _ (includeLeft_over Ψ hΨalg)
  obtain ⟨t₂, ht₂, P₂, -, hv₂⟩ := (cubicChart b₂).point _ (includeRight_over Ψ hΨalg)
  have ht : t₁ ^ 2 * t₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht₁) (pow_ne_zero 2 ht₂)
  have key (ℓ o : Bool) (h : cubicLaw ℓ (cubicHomCoords P₁) (cubicHomCoords P₂)
      (cubicChart o).j ≠ 0) :
      ∃ i : PieceIndex, ∃ r : Spec ↧ℂ ⟶ Spec ↧(PieceRing i), r ≫ pieceMap i = q := by
    obtain ⟨r, hr⟩ := exists_piece_lift ((b₁, b₂), ℓ, o) Ψ (by
      rw [pieceTriple_values ((b₁, b₂), ℓ, o) Ψ hv₁ hv₂]
      exact mul_ne_zero ht h) q hΨq
    exact ⟨_, r, hr⟩
  rcases cubicLaw_exists_ne P₁ P₂ with h | h | h | h
  · exact key false true h
  · exact key false false h
  · exact key true true h
  · exact key true false h

private instance : LocallyOfFiniteType (E ⊗ E).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

private instance : JacobsonSpace (E ⊗ E).left := LocallyOfFiniteType.jacobsonSpace (E ⊗ E).hom

private theorem pieces_cover (x : (E ⊗ E).left) : ∃ i y, pieceMap i y = x := by
  by_contra hx
  push Not at hx
  let Z : Set (E ⊗ E).left := ⋂ i, (Set.range (pieceMap i))ᶜ
  have hZ : IsClosed Z :=
    isClosed_iInter fun i ↦ (pieceMap i).isOpenEmbedding.isOpen_range.isClosed_compl
  have hxZ : x ∈ Z := Set.mem_iInter.mpr fun i ⟨y, hy⟩ ↦ hx i y hy
  obtain ⟨c, hcZ, hc'⟩ := nonempty_inter_closedPoints ⟨x, hxZ⟩ hZ.isLocallyClosed
  have hc : IsClosed {c} := hc'
  obtain ⟨i, r, hr⟩ := exists_piece_point (pointOfClosedPoint (E ⊗ E).hom c hc)
    (pointOfClosedPoint_comp _ _ _)
  obtain ⟨a⟩ : Nonempty (Spec ↧ℂ) := inferInstance
  have h : pieceMap i (r a) = c := by
    rw [← Scheme.Hom.comp_apply, hr, pointOfClosedPoint_apply]
  exact Set.mem_iInter.mp hcZ i ⟨r a, h⟩

private def pieceCover : (E ⊗ E).left.OpenCover :=
  Scheme.Cover.mkOfCovers PieceIndex (fun i ↦ Spec ↧(PieceRing i)) pieceMap pieces_cover

private theorem pairRing_isReduced (b : Bool × Bool) : _root_.IsReduced (PairRing b) := by
  rcases b with ⟨b₁, b₂⟩
  cases b₂
  · exact isReduced_tensor_zCoordinateRing (cubicChart b₁).A
  · exact isReduced_tensor_yCoordinateRing (cubicChart b₁).A

private instance (b : Bool × Bool) : _root_.IsReduced (PairRing b) := pairRing_isReduced b

private theorem pieceLocal_compatible (i j : PieceIndex) :
    pullback.fst (pieceMap i) (pieceMap j) ≫ pieceLocal i =
      pullback.snd (pieceMap i) (pieceMap j) ≫ pieceLocal j := by
  have : IsReduced (pullback (pieceMap i) (pieceMap j)) :=
    isReduced_of_isOpenImmersion (pullback.fst (pieceMap i) (pieceMap j))
  have hs : pullback.fst (pieceMap i) (pieceMap j) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i))) =
      pullback.fst (pieceMap i) (pieceMap j) ≫ pieceMap i ≫ (E ⊗ E).hom := by
    rw [pieceMap_over]
  have : LocallyOfFiniteType (pullback.fst (pieceMap i) (pieceMap j) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i)))) := by
    rw [hs]
    infer_instance
  have hj : pullback.snd (pieceMap i) (pieceMap j) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing j))) =
      pullback.fst (pieceMap i) (pieceMap j) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i))) := by
    rw [hs, ← pieceMap_over, ← Category.assoc, ← pullback.condition, Category.assoc]
  apply hom_ext_of_complexPoints _ (by rw [Category.assoc, pieceLocal_over])
    (by rw [Category.assoc, pieceLocal_over, hj])
  intro p hp
  have hr : (p ≫ pullback.fst (pieceMap i) (pieceMap j)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i))) = 𝟙 _ := by
    rw [Category.assoc]
    exact hp
  have hr' : (p ≫ pullback.snd (pieceMap i) (pieceMap j)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing j))) = 𝟙 _ := by
    rw [Category.assoc, hj]
    exact hp
  rw [← Category.assoc, pieceLocal_point i _ hr, ← Category.assoc, pieceLocal_point j _ hr',
    Category.assoc, Category.assoc, pullback.condition]

private def cubicAddLeft : (E ⊗ E).left ⟶ E.left :=
  pieceCover.glueMorphisms pieceLocal pieceLocal_compatible

private theorem pieceMap_cubicAddLeft (i : PieceIndex) : pieceMap i ≫ cubicAddLeft = pieceLocal i :=
  pieceCover.ι_glueMorphisms pieceLocal pieceLocal_compatible i

private theorem cubicAddLeft_over : cubicAddLeft ≫ E.hom = (E ⊗ E).hom := by
  refine pieceCover.hom_ext _ _ fun (i : PieceIndex) ↦ ?_
  change pieceMap i ≫ cubicAddLeft ≫ E.hom = pieceMap i ≫ (E ⊗ E).hom
  rw [← Category.assoc, pieceMap_cubicAddLeft, pieceLocal_over, pieceMap_over]

private def cubicAdd : E ⊗ E ⟶ E := Over.homMk cubicAddLeft cubicAddLeft_over

private theorem cubicAddLeft_point (q : Spec ↧ℂ ⟶ (E ⊗ E).left) (hq : q ≫ (E ⊗ E).hom = 𝟙 _) :
    q ≫ cubicAddLeft = cubicAddPoint q := by
  obtain ⟨i, r, hr⟩ := exists_piece_point q hq
  have hr' : r ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (PieceRing i))) = 𝟙 _ := by
    rw [← pieceMap_over, ← Category.assoc, hr, hq]
  rw [← hr, Category.assoc, pieceMap_cubicAddLeft, pieceLocal_point i r hr']

private theorem eq_cubicPointEquiv_symm (e : ComplexPoint E ≃ W.toAffine.Point)
    (he : IsCubicPointEquiv e) : e = cubicPointEquiv.symm := by
  ext P
  obtain ⟨A, rfl⟩ := cubicPointEquiv.surjective P
  rw [Equiv.symm_apply_apply]
  cases A with
  | zero => exact he.1 _ rfl
  | some x y h => exact he.2 x y h _ rfl

private theorem pointOf_complexPoint (P : ComplexPoint E) : pointOf P.left = cubicPointEquiv.symm P := by
  obtain ⟨A, rfl⟩ := cubicPointEquiv.surjective P
  rw [Equiv.symm_apply_apply]
  exact pointOf_left A

private theorem exists_add_morphism_main (e : ComplexPoint E ≃ W.toAffine.Point)
    (he : IsCubicPointEquiv e) :
    ∃ m : E ⊗ E ⟶ E, ∀ P Q : ComplexPoint E, lift P Q ≫ m = e.symm (e P + e Q) := by
  obtain rfl := eq_cubicPointEquiv_symm e he
  refine ⟨cubicAdd, fun P Q ↦ ?_⟩
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change (lift P Q).left ≫ cubicAddLeft = _
  rw [cubicAddLeft_point _ (Over.w (lift P Q)), cubicAddPoint, Over.lift_left, pullback.lift_fst,
    pullback.lift_snd, pointOf_complexPoint, pointOf_complexPoint, Equiv.symm_symm]
  rfl

end

/-- Spec S2: addition is a morphism `E ⊗ E ⟶ E` over `Spec ℂ`. -/
public theorem exists_add_morphism_aux (e : ComplexPoint E ≃ W.toAffine.Point)
    (he : IsCubicPointEquiv e) :
    ∃ m : E ⊗ E ⟶ E, ∀ P Q : ComplexPoint E, lift P Q ≫ m = e.symm (e P + e Q) :=
  exists_add_morphism_main e he

/-- Spec S3: negation is a morphism `E ⟶ E` over `Spec ℂ`. -/
public theorem exists_neg_morphism_aux (e : ComplexPoint E ≃ W.toAffine.Point)
    (he : IsCubicPointEquiv e) :
    ∃ i : E ⟶ E, ∀ P : ComplexPoint E, P ≫ i = e.symm (-e P) := by
  refine ⟨CubicGroupProofsPart1.cubicNegOver, ?_⟩
  intro P
  by_cases hP : P = Over.homMk infinity infinity_over
  · subst P
    have he0 : e (Over.homMk infinity infinity_over) = 0 :=
      he.1 _ rfl
    have ht : e.symm (-e (Over.homMk infinity infinity_over)) =
        Over.homMk infinity infinity_over := by
      apply e.injective
      rw [e.apply_symm_apply, he0, neg_zero]
    rw [ht]
    apply Over.OverMorphism.ext
    exact CubicGroupProofsPart1.cubicNeg_infinity
  · obtain ⟨x, y, hxy, hleft⟩ :=
      CubicGroupProofsPart1.zChart_point_eq_affineComplexPoint P (CubicGroupProofsPart1.mem_zChart_of_ne_infinity P hP)
    have hPeq : P = CubicGroupProofsPart1.affineComplexPoint x y hxy := hleft
    subst P
    let hns : W.toAffine.Nonsingular x y := CubicGroupProofsPart1.W_equation_iff_nonsingular.mp hxy
    let hn := CubicGroupProofsPart1.neg_equation hxy
    let hnns : W.toAffine.Nonsingular x (-y) := CubicGroupProofsPart1.W_equation_iff_nonsingular.mp hn
    have heP : e (CubicGroupProofsPart1.affineComplexPoint x y hxy) = .some x y hns :=
      he.2 x y hns _ (by simpa using CubicGroupProofsPart1.affineComplexPoint_left x y hxy)
    have heN : e (CubicGroupProofsPart1.affineComplexPoint x (-y) hn) = .some x (-y) hnns :=
      he.2 x (-y) hnns _ (by simpa using CubicGroupProofsPart1.affineComplexPoint_left x (-y) hn)
    have hneg : -(.some x y hns : W.toAffine.Point) = .some x (-y) hnns := by
      rw [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨rfl, ?_⟩
      simp [WeierstrassCurve.Affine.negY, W, WeierstrassCurve.ofJ1728]
    have ht : e.symm (-e (CubicGroupProofsPart1.affineComplexPoint x y hxy)) =
        CubicGroupProofsPart1.affineComplexPoint x (-y) hn := by
      apply e.injective
      rw [e.apply_symm_apply, heP, hneg, heN]
    rw [ht]
    apply Over.OverMorphism.ext
    exact CubicGroupProofsPart1.affineComplexPoint_cubicNeg x y hxy

end HodgeLean.Foundations.Curves
