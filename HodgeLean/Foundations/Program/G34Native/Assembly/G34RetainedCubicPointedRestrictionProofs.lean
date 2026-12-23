module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPointedGoodOpenDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.DivisorPullbackSquares
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap (A3MarkedPivots orderedMark)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open scoped Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "X(" b ")" => degreeProjectiveSpace (N(b))
local notation "loc(" R ", " s ")" => IsScalarTower.toAlgHom ℂ R (Localization.Away s)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "p(" b ", " S ")" => pullback.snd (Over.hom (X(b))) (Over.hom (coefficientSpec S))
local notation "f₀(" b ", " A ")" =>
  (Scheme.IdealSheafData.subschemeι (RetainedCubicFlatChart.J A) ≫
    p(b, Localization.Away (RetainedCubicFlatChart.s A)))
local notation "Tests(" q ", " s ")" => {w : _ // q w s ≠ 0}

namespace G34RetainedCubicPointedRestrictionProofs

open HodgeLean.Foundations.Curves.Picard.LineBundles (ideal_parameter_square productMap_isPullback)

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The combined denominator on the coefficient ring -/

/-- The original denominator becomes a unit after inverting the combined denominator. -/
theorem combinedLift_isUnit {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (s num : R₀) :
    IsUnit (loc(R₀, s * num) s) :=
  IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (s * num)) (s * num)
    (dvd_mul_right s num)

/-- The ℂ-algebra map from the first principal localization to the combined one. -/
def combinedLift {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (s num : R₀) :
    Localization.Away s →ₐ[ℂ] Localization.Away (s * num) :=
  IsLocalization.Away.liftAlgHom s (f := loc(R₀, s * num)) (combinedLift_isUnit s num)

theorem combinedLift_comp {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (s num : R₀) :
    (combinedLift s num).comp (loc(R₀, s)) = loc(R₀, s * num) := by
  refine AlgHom.ext fun x ↦ ?_
  rw [AlgHom.comp_apply, combinedLift, IsLocalization.Away.liftAlgHom_apply,
    IsScalarTower.toAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-! ### The retained periods and their evaluations -/

/-- The periods where an evaluation of `d` does not vanish. -/
def combinedOpen {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (d : R) (hd : Continuous fun w ↦ q w d) :
    TopologicalSpace.Opens W :=
  ⟨{w | q w d ≠ 0}, isOpen_ne_fun hd continuous_const⟩

theorem combinedOpen_ne {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (d : R) (hd : Continuous fun w ↦ q w d)
    (w : combinedOpen q d hd) : q w.val d ≠ 0 :=
  w.prop

theorem combinedOpen_left {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (s num : R) (hd : Continuous fun w ↦ q w (s * num))
    (w : combinedOpen q (s * num) hd) : q w.val s ≠ 0 :=
  left_ne_zero_of_mul ((map_mul (q w.val) s num).symm.trans_ne (combinedOpen_ne q (s * num) hd w))

theorem combinedOpen_mem {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (s num : R) (hd : Continuous fun w ↦ q w (s * num)) (w : W)
    (hs : q w s ≠ 0) (hn : q w num ≠ 0) : w ∈ combinedOpen q (s * num) hd := by
  show q w (s * num) ≠ 0
  rw [map_mul]
  exact mul_ne_zero hs hn

/-- A retained period, seen as a period where the first denominator does not vanish. -/
def combinedForget {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (s num : R) (hd : Continuous fun w ↦ q w (s * num))
    (w : combinedOpen q (s * num) hd) : {w : W // q w s ≠ 0} :=
  ⟨w.val, combinedOpen_left q s num hd w⟩

/-- Evaluation of the localized coefficient ring at a retained period. -/
def combinedEval {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (d : R) (U : TopologicalSpace.Opens W)
    (hU : ∀ w : U, q w.val d ≠ 0) (w : U) : Localization.Away d →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom d (f := q w.val) (hU w).isUnit

theorem combinedEval_algebraMap {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (d : R) (U : TopologicalSpace.Opens W)
    (hU : ∀ w : U, q w.val d ≠ 0) (w : U) (x : R) :
    combinedEval q d U hU w (algebraMap R (Localization.Away d) x) = q w.val x :=
  IsLocalization.Away.lift_eq d (g := (q w.val).toRingHom) (hU w).isUnit x

theorem combinedEval_comp {W R : Type} [TopologicalSpace W] [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (s num : R) (hd : Continuous fun w ↦ q w (s * num))
    (q' : {w : W // q w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ)
    (hq' : EvaluationsOver (loc(R, s)) (fun w ↦ q w.val) q')
    (w : combinedOpen q (s * num) hd) :
    (combinedEval q (s * num) (combinedOpen q (s * num) hd) (combinedOpen_ne q (s * num) hd) w).comp
      (combinedLift s num) = q' (combinedForget q s num hd w) := by
  refine IsLocalization.algHom_ext (Submonoid.powers s) ?_
  have h₁ : ((combinedEval q (s * num) (combinedOpen q (s * num) hd)
      (combinedOpen_ne q (s * num) hd) w).comp (combinedLift s num)).comp (loc(R, s)) = q w.val :=
    AlgHom.ext fun x ↦ (congrArg (combinedEval q (s * num) (combinedOpen q (s * num) hd)
      (combinedOpen_ne q (s * num) hd) w) (DFunLike.congr_fun (combinedLift_comp s num) x)).trans
        (combinedEval_algebraMap q (s * num) _ (combinedOpen_ne q (s * num) hd) w x)
  have h₂ : (q' (combinedForget q s num hd w)).comp (loc(R, s)) = q w.val :=
    hq' (combinedForget q s num hd w)
  exact h₁.trans h₂.symm

theorem combinedEval_holomorphic {W R : Type} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace W] [ChartedSpace Model W]
    (q : W → R →ₐ[ℂ] ℂ) (d : R)
    (hq : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w ↦ q w x))
    (U : TopologicalSpace.Opens W) (hU : ∀ w : U, q w.val d ≠ 0) :
    ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : U ↦ combinedEval q d U hU w x) := by
  intro x
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj d x
  have heval (w : U) : combinedEval q d U hU w x = q w.val a / (q w.val d) ^ m := by
    apply (eq_div_iff (pow_ne_zero m (hU w))).2
    have hw := congrArg (combinedEval q d U hU w) ha
    simpa only [map_mul, map_pow, combinedEval_algebraMap] using hw
  have hres (y : R) : MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : U ↦ q w.val y) :=
    (hq y).comp ((contMDiff_subtype_val (U := U) (n := 1)).mdifferentiable one_ne_zero)
  rw [funext heval]
  exact (hres a).div ((hres d).pow m) (fun w ↦ pow_ne_zero m (hU w))

/-! ### Affine tests -/

theorem spec_comp_of {S₀ S : Type} [CommRing S₀] [CommRing S] [Algebra ℂ S₀] [Algebra ℂ S]
    (a : S₀ →ₐ[ℂ] S) (Q : S →ₐ[ℂ] ℂ) (q' : S₀ →ₐ[ℂ] ℂ) (h : Q.comp a = q') :
    spec(Q) ≫ spec(a) = spec(q') := by
  rw [← h, ← Spec.map_comp]
  rfl

theorem orderedMark_over {n N : ℕ} (F : FramedPolarisedAbelianScheme 8 N n ℂ)
    (j : Fin 17) : orderedMark F j ≫ F.f = 𝟙 _ := by
  refine Fin.cases ?_ (fun i ↦ (F.P i).2) j
  exact (F.L.one (𝟙 _)).2

/-! ### The restricted ideal and its marks -/

theorem restrictProduct_isPullback (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S) :
    IsPullback (productMap C (coefficientSpecMap a))
      (pullback.snd (Over.hom C) (Over.hom (coefficientSpec S)))
      (pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀))) (spec(a)) :=
  productMap_isPullback C (coefficientSpecMap a)

/-- The comparison from the restricted closed subscheme to the original one. -/
def restrictToRaw (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData) :
    (I.comap (productMap C (coefficientSpecMap a))).subscheme ⟶ I.subscheme :=
  (I.comapIso (productMap C (coefficientSpecMap a))).hom ≫ pullback.snd _ _

theorem restrictToRaw_isPullback (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData) :
    IsPullback (restrictToRaw C a I)
      ((I.comap (productMap C (coefficientSpecMap a))).subschemeι ≫
        pullback.snd (Over.hom C) (Over.hom (coefficientSpec S)))
      (I.subschemeι ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀))) (spec(a)) :=
  ideal_parameter_square C (coefficientSpecMap a) I

theorem restrictToRaw_embedded (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData) :
    restrictToRaw C a I ≫ I.subschemeι =
      (I.comap (productMap C (coefficientSpecMap a))).subschemeι ≫
        productMap C (coefficientSpecMap a) := by
  unfold restrictToRaw
  rw [Category.assoc, ← pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

theorem restrict_flat (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData)
    (h : Flat (I.subschemeι ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)))) :
    Flat ((I.comap (productMap C (coefficientSpecMap a))).subschemeι ≫
      pullback.snd (Over.hom C) (Over.hom (coefficientSpec S))) :=
  MorphismProperty.of_isPullback (P := @Flat) (restrictToRaw_isPullback C a I) h

theorem restrict_finitePresentation (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀]
    [CommRing S] [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData)
    (h : LocallyOfFinitePresentation
      (I.subschemeι ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)))) :
    LocallyOfFinitePresentation ((I.comap (productMap C (coefficientSpecMap a))).subschemeι ≫
      pullback.snd (Over.hom C) (Over.hom (coefficientSpec S))) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    (restrictToRaw_isPullback C a I) h

/-- A section of the original product, base changed to the restriction. -/
def restrictMark (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (η₀ : Spec ↧S₀ ⟶ Product C (coefficientSpec S₀))
    (hη : η₀ ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)) = 𝟙 _) :
    Spec ↧S ⟶ Product C (coefficientSpec S) :=
  (restrictProduct_isPullback C a).lift (spec(a) ≫ η₀) (𝟙 _)
    (by rw [Category.assoc, hη, Category.comp_id, Category.id_comp])

theorem restrictMark_section (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (η₀ : Spec ↧S₀ ⟶ Product C (coefficientSpec S₀))
    (hη : η₀ ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)) = 𝟙 _) :
    restrictMark C a η₀ hη ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S)) = 𝟙 _ :=
  (restrictProduct_isPullback C a).lift_snd _ _ _

theorem restrictMark_restricted (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (η₀ : Spec ↧S₀ ⟶ Product C (coefficientSpec S₀))
    (hη : η₀ ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)) = 𝟙 _) :
    restrictMark C a η₀ hη ≫ productMap C (coefficientSpecMap a) = spec(a) ≫ η₀ :=
  (restrictProduct_isPullback C a).lift_fst _ _ _

/-- The section of the restricted family induced by a section of the original one. -/
def restrictZero (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData)
    (z : SchemeHomOver (𝟙 _) (I.subschemeι ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)))) :
    SchemeHomOver (𝟙 (Spec ↧S)) ((I.comap (productMap C (coefficientSpecMap a))).subschemeι ≫
      pullback.snd (Over.hom C) (Over.hom (coefficientSpec S))) :=
  ⟨(restrictToRaw_isPullback C a I).lift (spec(a) ≫ z.1) (𝟙 _)
      (by
        rw [Category.assoc, z.2]
        exact (Category.comp_id _).trans (Category.id_comp _).symm),
    (restrictToRaw_isPullback C a I).lift_snd _ _ _⟩

theorem restrictZero_toRaw (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData)
    (z : SchemeHomOver (𝟙 _) (I.subschemeι ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)))) :
    (restrictZero C a I z).1 ≫ restrictToRaw C a I = spec(a) ≫ z.1 := by
  unfold restrictZero
  exact (restrictToRaw_isPullback C a I).lift_fst _ _ _

theorem restrictZero_mark (C : Over (Spec ↧ℂ)) {S₀ S : Type} [CommRing S₀] [CommRing S]
    [Algebra ℂ S₀] [Algebra ℂ S] (a : S₀ →ₐ[ℂ] S)
    (I : (Product C (coefficientSpec S₀)).IdealSheafData)
    (z : SchemeHomOver (𝟙 _) (I.subschemeι ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀))))
    (η₀ : Spec ↧S₀ ⟶ Product C (coefficientSpec S₀))
    (hη : η₀ ≫ pullback.snd (Over.hom C) (Over.hom (coefficientSpec S₀)) = 𝟙 _)
    (hz : z.1 ≫ I.subschemeι = η₀) :
    (restrictZero C a I z).1 ≫ (I.comap (productMap C (coefficientSpecMap a))).subschemeι =
      restrictMark C a η₀ hη := by
  apply (restrictProduct_isPullback C a).hom_ext
  · calc ((restrictZero C a I z).1 ≫ (I.comap (productMap C (coefficientSpecMap a))).subschemeι) ≫
          productMap C (coefficientSpecMap a)
        = ((restrictZero C a I z).1 ≫ restrictToRaw C a I) ≫ I.subschemeι := by
          rw [Category.assoc, Category.assoc, restrictToRaw_embedded]
      _ = spec(a) ≫ η₀ := by rw [restrictZero_toRaw, Category.assoc, hz]
      _ = restrictMark C a η₀ hη ≫ productMap C (coefficientSpecMap a) :=
          (restrictMark_restricted C a η₀ hη).symm
  · exact (Category.assoc _ _ _).trans ((restrictZero C a I z).2.trans
      (restrictMark_section C a η₀ hη).symm)

/-! ### Fibres over a test that factors through the restriction -/

/-- The fibre inclusion into the restricted family. -/
def fibreLift {Z Z₀ Y T B B₀ M : Scheme} {m : Z ⟶ Z₀} {ι : Z ⟶ M} {π : M ⟶ B}
    {f₀ : Z₀ ⟶ B₀} {v : B ⟶ B₀} (sq : IsPullback m (ι ≫ π) f₀ v) {t : T ⟶ B} {t₀ : T ⟶ B₀}
    (ht : t ≫ v = t₀) {g : Y ⟶ T} (e₀ : Y ≅ pullback f₀ t₀)
    (he₀ : e₀.hom ≫ pullback.snd f₀ t₀ = g) : Y ⟶ Z :=
  sq.lift (e₀.hom ≫ pullback.fst f₀ t₀) (g ≫ t)
    ((Category.assoc _ _ _).trans ((congrArg (e₀.hom ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t₀) he₀).trans
        ((congrArg (g ≫ ·) ht).symm.trans (Category.assoc _ _ _).symm)))))

theorem fibreLift_isPullback {Z Z₀ Y T B B₀ M : Scheme} {m : Z ⟶ Z₀} {ι : Z ⟶ M} {π : M ⟶ B}
    {f₀ : Z₀ ⟶ B₀} {v : B ⟶ B₀} (sq : IsPullback m (ι ≫ π) f₀ v) {t : T ⟶ B} {t₀ : T ⟶ B₀}
    (ht : t ≫ v = t₀) {g : Y ⟶ T} (e₀ : Y ≅ pullback f₀ t₀)
    (he₀ : e₀.hom ≫ pullback.snd f₀ t₀ = g) :
    IsPullback (fibreLift sq ht e₀ he₀) g (ι ≫ π) t := by
  have hj : (e₀.hom ≫ pullback.fst f₀ t₀) ≫ f₀ = g ≫ t₀ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he₀]
  have sq₀ : IsPullback (e₀.hom ≫ pullback.fst f₀ t₀) g f₀ t₀ :=
    IsPullback.of_iso_pullback ⟨hj⟩ e₀ rfl he₀
  have hjm : fibreLift sq ht e₀ he₀ ≫ m = e₀.hom ≫ pullback.fst f₀ t₀ := sq.lift_fst _ _ _
  have hjs : fibreLift sq ht e₀ he₀ ≫ (ι ≫ π) = g ≫ t := sq.lift_snd _ _ _
  exact IsPullback.of_right (by rw [hjm, ht]; exact sq₀) hjs sq

/-- The fibre isomorphism over the restricted family. -/
def fibreIso {Z Z₀ Y T B B₀ M : Scheme} {m : Z ⟶ Z₀} {ι : Z ⟶ M} {π : M ⟶ B}
    {f₀ : Z₀ ⟶ B₀} {v : B ⟶ B₀} (sq : IsPullback m (ι ≫ π) f₀ v) {t : T ⟶ B} {t₀ : T ⟶ B₀}
    (ht : t ≫ v = t₀) {g : Y ⟶ T} (e₀ : Y ≅ pullback f₀ t₀)
    (he₀ : e₀.hom ≫ pullback.snd f₀ t₀ = g) : Y ≅ pullback (ι ≫ π) t :=
  (fibreLift_isPullback sq ht e₀ he₀).isoPullback

theorem fibreIso_snd {Z Z₀ Y T B B₀ M : Scheme} {m : Z ⟶ Z₀} {ι : Z ⟶ M} {π : M ⟶ B}
    {f₀ : Z₀ ⟶ B₀} {v : B ⟶ B₀} (sq : IsPullback m (ι ≫ π) f₀ v) {t : T ⟶ B} {t₀ : T ⟶ B₀}
    (ht : t ≫ v = t₀) {g : Y ⟶ T} (e₀ : Y ≅ pullback f₀ t₀)
    (he₀ : e₀.hom ≫ pullback.snd f₀ t₀ = g) :
    (fibreIso sq ht e₀ he₀).hom ≫ pullback.snd (ι ≫ π) t = g :=
  (fibreLift_isPullback sq ht e₀ he₀).isoPullback_hom_snd

theorem fibreIso_fst {Z Z₀ Y T B B₀ M : Scheme} {m : Z ⟶ Z₀} {ι : Z ⟶ M} {π : M ⟶ B}
    {f₀ : Z₀ ⟶ B₀} {v : B ⟶ B₀} (sq : IsPullback m (ι ≫ π) f₀ v) {t : T ⟶ B} {t₀ : T ⟶ B₀}
    (ht : t ≫ v = t₀) {g : Y ⟶ T} (e₀ : Y ≅ pullback f₀ t₀)
    (he₀ : e₀.hom ≫ pullback.snd f₀ t₀ = g) :
    (fibreIso sq ht e₀ he₀).hom ≫ pullback.fst (ι ≫ π) t ≫ m =
      e₀.hom ≫ pullback.fst f₀ t₀ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m)
    (fibreLift_isPullback sq ht e₀ he₀).isoPullback_hom_fst).trans (sq.lift_fst _ _ _))

theorem fibreIso_marks {Z Z₀ Y T B B₀ M M₀ : Scheme} {m : Z ⟶ Z₀} {ι : Z ⟶ M} {π : M ⟶ B}
    {f₀ : Z₀ ⟶ B₀} {v : B ⟶ B₀} (sq : IsPullback m (ι ≫ π) f₀ v) {t : T ⟶ B} {t₀ : T ⟶ B₀}
    (ht : t ≫ v = t₀) {g : Y ⟶ T} (e₀ : Y ≅ pullback f₀ t₀)
    (he₀ : e₀.hom ≫ pullback.snd f₀ t₀ = g)
    {ι₀ : Z₀ ⟶ M₀} {μ : M ⟶ M₀} {π₀ : M₀ ⟶ B₀} (sqM : IsPullback μ π π₀ v)
    (hm : m ≫ ι₀ = ι ≫ μ) {σ : T ⟶ Y} (hσ : σ ≫ g = 𝟙 T) {η₀ : B₀ ⟶ M₀}
    (hmark : σ ≫ e₀.hom ≫ pullback.fst f₀ t₀ ≫ ι₀ = t₀ ≫ η₀)
    {η : B ⟶ M} (hημ : η ≫ μ = v ≫ η₀) (hηπ : η ≫ π = 𝟙 B) :
    σ ≫ (fibreIso sq ht e₀ he₀).hom ≫ pullback.fst (ι ≫ π) t ≫ ι = t ≫ η := by
  apply sqM.hom_ext
  · calc (σ ≫ (fibreIso sq ht e₀ he₀).hom ≫ pullback.fst (ι ≫ π) t ≫ ι) ≫ μ
        = σ ≫ ((fibreIso sq ht e₀ he₀).hom ≫ pullback.fst (ι ≫ π) t ≫ m) ≫ ι₀ := by
          simp only [Category.assoc, hm]
      _ = σ ≫ (e₀.hom ≫ pullback.fst f₀ t₀) ≫ ι₀ := by rw [fibreIso_fst]
      _ = t₀ ≫ η₀ := by rw [Category.assoc]; exact hmark
      _ = (t ≫ η) ≫ μ := by rw [Category.assoc, hημ, ← Category.assoc, ht]
  · calc (σ ≫ (fibreIso sq ht e₀ he₀).hom ≫ pullback.fst (ι ≫ π) t ≫ ι) ≫ π
        = σ ≫ ((fibreIso sq ht e₀ he₀).hom ≫ pullback.fst (ι ≫ π) t) ≫ (ι ≫ π) := by
          simp only [Category.assoc]
      _ = σ ≫ ((fibreIso sq ht e₀ he₀).hom ≫ pullback.snd (ι ≫ π) t) ≫ t := by
          rw [Category.assoc, Category.assoc, pullback.condition]
      _ = t := by rw [fibreIso_snd, ← Category.assoc, hσ, Category.id_comp]
      _ = (t ≫ η) ≫ π := by rw [Category.assoc, hηπ, Category.comp_id]

/-! ### The projective embedding -/

/-- The closed embedding into relative projective space. -/
def projectiveEmbedding {S : Type} [CommRing S] [Algebra ℂ S] (n : ℕ) {Y : Scheme}
    (ι : Y ⟶ Product (degreeProjectiveSpace n) (coefficientSpec S)) :
    Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S) :=
  ι ≫ (ProjSpace.isPullback_map ℂ S n).isoPullback.inv

theorem projectiveEmbedding_closed {S : Type} [CommRing S] [Algebra ℂ S] (n : ℕ) {Y : Scheme}
    (ι : Y ⟶ Product (degreeProjectiveSpace n) (coefficientSpec S)) [IsClosedImmersion ι] :
    IsClosedImmersion (projectiveEmbedding n ι) := by
  unfold projectiveEmbedding
  infer_instance

theorem projectiveEmbedding_over {S : Type} [CommRing S] [Algebra ℂ S] (n : ℕ) {Y : Scheme}
    (ι : Y ⟶ Product (degreeProjectiveSpace n) (coefficientSpec S)) :
    projectiveEmbedding n ι ≫ ProjSpace.π S n =
      ι ≫ pullback.snd (degreeProjectiveSpace n).hom (coefficientSpec S).hom :=
  Category.assoc _ _ _ |>.trans (congrArg (ι ≫ ·) (ProjSpace.isPullback_map ℂ S n).isoPullback_inv_snd)

theorem projectiveEmbedding_toAmbient {S : Type} [CommRing S] [Algebra ℂ S] (n : ℕ) {Y : Scheme}
    (ι : Y ⟶ Product (degreeProjectiveSpace n) (coefficientSpec S)) :
    projectiveEmbedding n ι ≫ ProjSpace.map ℂ S n =
      ι ≫ pullback.fst (degreeProjectiveSpace n).hom (coefficientSpec S).hom :=
  Category.assoc _ _ _ |>.trans (congrArg (ι ≫ ·) (ProjSpace.isPullback_map ℂ S n).isoPullback_inv_fst)

/-! ### The restricted chart -/

/-- The A7 chart restricted to the combined denominator `A.s * num`. -/
def restrictedChart
    {b : wtr_Domain 4} {d k n : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w)))
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (he₀ : ∀ w, (e₀ w).hom ≫ pullback.snd (f₀(b, A)) (spec(A.q' w)) = (F w.val).f)
    (hmarks : ∀ w j, orderedMark (F w.val) j ≫ (e₀ w).hom ≫
      pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫ A.J.subschemeι = spec(A.q' w) ≫ A.η j)
    (num : R₀) (hnum : q₀ w₀ num ≠ 0)
    (z : SchemeHomOver (𝟙 _) (f₀(b, A)))
    [LocallyOfFinitePresentation (f₀(b, A))] :
    PointedGoodChart A F e₀ (loc(R₀, A.s) num) where
  numerator := num
  numerator_eq := rfl
  localize := combinedLift A.s num
  localize_comp := combinedLift_comp A.s num
  U := combinedOpen q₀ (A.s * num) (hhol (A.s * num)).continuous
  U_eq := rfl
  centre_mem := combinedOpen_mem q₀ A.s num (hhol (A.s * num)).continuous w₀ A.centre hnum
  forget := combinedForget q₀ A.s num (hhol (A.s * num)).continuous
  forget_val := fun _ ↦ rfl
  eval := combinedEval q₀ (A.s * num) (combinedOpen q₀ (A.s * num) (hhol (A.s * num)).continuous)
    (combinedOpen_ne q₀ (A.s * num) (hhol (A.s * num)).continuous)
  holomorphic := combinedEval_holomorphic q₀ (A.s * num) hhol
    (combinedOpen q₀ (A.s * num) (hhol (A.s * num)).continuous)
    (combinedOpen_ne q₀ (A.s * num) (hhol (A.s * num)).continuous)
  J := A.J.comap (productMap (X(b)) (coefficientSpecMap (combinedLift A.s num)))
  J_eq := rfl
  toRaw := restrictToRaw (X(b)) (combinedLift A.s num) A.J
  familyPullback := restrictToRaw_isPullback (X(b)) (combinedLift A.s num) A.J
  flat := restrict_flat (X(b)) (combinedLift A.s num) A.J A.flat
  finitePresentation := restrict_finitePresentation (X(b)) (combinedLift A.s num) A.J inferInstance
  toRaw_embedded := restrictToRaw_embedded (X(b)) (combinedLift A.s num) A.J
  embedding := projectiveEmbedding (N(b))
    (A.J.comap (productMap (X(b)) (coefficientSpecMap (combinedLift A.s num)))).subschemeι
  embedding_closed := projectiveEmbedding_closed (N(b))
    (A.J.comap (productMap (X(b)) (coefficientSpecMap (combinedLift A.s num)))).subschemeι
  embedding_over := projectiveEmbedding_over (N(b))
    (A.J.comap (productMap (X(b)) (coefficientSpecMap (combinedLift A.s num)))).subschemeι
  embedding_toAmbient := projectiveEmbedding_toAmbient (N(b))
    (A.J.comap (productMap (X(b)) (coefficientSpecMap (combinedLift A.s num)))).subschemeι
  η := fun j ↦ restrictMark (X(b)) (combinedLift A.s num) (A.η j) (A.η_section j)
  η_section := fun j ↦ restrictMark_section (X(b)) (combinedLift A.s num) (A.η j) (A.η_section j)
  η_restricted := fun j ↦
    restrictMark_restricted (X(b)) (combinedLift A.s num) (A.η j) (A.η_section j)
  zero := restrictZero (X(b)) (combinedLift A.s num) A.J z
  e := fun w ↦ fibreIso (restrictToRaw_isPullback (X(b)) (combinedLift A.s num) A.J)
    (spec_comp_of (combinedLift A.s num) _ _
      (combinedEval_comp q₀ A.s num (hhol (A.s * num)).continuous A.q' A.overLocalization w))
    (e₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w))
    (he₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w))
  e_over := fun w ↦ fibreIso_snd (restrictToRaw_isPullback (X(b)) (combinedLift A.s num) A.J)
    (spec_comp_of (combinedLift A.s num) _ _
      (combinedEval_comp q₀ A.s num (hhol (A.s * num)).continuous A.q' A.overLocalization w))
    (e₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w))
    (he₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w))
  e_restricted := fun w ↦ fibreIso_fst (restrictToRaw_isPullback (X(b)) (combinedLift A.s num) A.J)
    (spec_comp_of (combinedLift A.s num) _ _
      (combinedEval_comp q₀ A.s num (hhol (A.s * num)).continuous A.q' A.overLocalization w))
    (e₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w))
    (he₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w))
  e_marks := fun w j ↦ fibreIso_marks (restrictToRaw_isPullback (X(b)) (combinedLift A.s num) A.J)
    (spec_comp_of (combinedLift A.s num) _ _
      (combinedEval_comp q₀ A.s num (hhol (A.s * num)).continuous A.q' A.overLocalization w))
    (e₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w))
    (he₀ (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w)) (restrictProduct_isPullback (X(b)) (combinedLift A.s num))
    (restrictToRaw_embedded (X(b)) (combinedLift A.s num) A.J) (orderedMark_over (F (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w).val) j)
    (hmarks (combinedForget q₀ A.s num (hhol (A.s * num)).continuous w) j) (restrictMark_restricted (X(b)) (combinedLift A.s num) (A.η j) (A.η_section j))
    (restrictMark_section (X(b)) (combinedLift A.s num) (A.η j) (A.η_section j))


theorem retainedCubic_restrictPointedChart_aux
    {b : wtr_Domain 4} {d k n : ℕ}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (e₀ : ∀ w : Tests(q₀, A.s), (F w.val).A ≅ pullback (f₀(b, A)) (spec(A.q' w)))
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (he₀ : ∀ w, (e₀ w).hom ≫ pullback.snd (f₀(b, A)) (spec(A.q' w)) = (F w.val).f)
    (hmarks : ∀ w j, orderedMark (F w.val) j ≫ (e₀ w).hom ≫
      pullback.fst (f₀(b, A)) (spec(A.q' w)) ≫ A.J.subschemeι = spec(A.q' w) ≫ A.η j)
    (num : R₀) (hnum : q₀ w₀ num ≠ 0)
    (z : SchemeHomOver (𝟙 _) (f₀(b, A))) (hz : z.1 ≫ A.J.subschemeι = A.η 0)
    [LocallyOfFinitePresentation (f₀(b, A))] :
    ∃ G : PointedGoodChart A F e₀ (loc(R₀, A.s) num), G.numerator = num ∧
      (∀ (w : G.U) (x : R₀), G.eval w (algebraMap R₀ G.ring x) = q₀ w.val x) ∧
      G.zero.1 ≫ G.ι = G.η 0 := by
  exact ⟨restrictedChart A F e₀ hhol he₀ hmarks num hnum z, rfl,
    fun w x ↦ combinedEval_algebraMap q₀ (A.s * num)
      (combinedOpen q₀ (A.s * num) (hhol (A.s * num)).continuous)
      (combinedOpen_ne q₀ (A.s * num) (hhol (A.s * num)).continuous) w x,
    restrictZero_mark (X(b)) (combinedLift A.s num) A.J z (A.η 0) (A.η_section 0) hz⟩

#print axioms retainedCubic_restrictPointedChart_aux

end G34RetainedCubicPointedRestrictionProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
