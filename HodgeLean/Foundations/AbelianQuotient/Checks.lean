module

public import HodgeLean.Foundations.AbelianQuotient.Defs
public import HodgeLean.Foundations.Library.Curves.CubicS13
public import HodgeLean.Foundations.SegreProjectiveProofs

@[expose] public section

/-! # Independent geometric checks on the elliptic cubic

Only the definition module is imported from this library. The cubic has rational H¹ of rank two.
Checks also exercise inversion, the zero subvariety, and integral multiplication fractions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Curves

namespace HodgeLean.Foundations.AbelianQuotient

instance : IsCommMonObj E :=
  isCommMonObj_of_complexSelfProductIntegral E (complexSelfProductIntegral_of_isIntegral E)

abbrev elliptic : Variety :=
  ⟨E, inferInstance, isCommMonObj_of_complexSelfProductIntegral E
    (complexSelfProductIntegral_of_isIntegral E), inferInstance, inferInstance, inferInstance⟩

abbrev point : Variety where
  X := MonoidalCategory.tensorUnit (Over (Spec ↧ℂ))
  group := inferInstance
  commutative := inferInstance
  integral := by change IsIntegral (Spec ↧ℂ); infer_instance
  smooth := by change Smooth (𝟙 (Spec ↧ℂ)); infer_instance
  projective := by change IsProjective (𝟙 (Spec ↧ℂ)); exact isProjective_specComplex_id

abbrev negative : Hom elliptic elliptic := ⟨(𝟙 E)⁻¹, inferInstance⟩
abbrev full : Subvariety elliptic := ⟨elliptic, ⟨𝟙 E, inferInstance⟩, inferInstance⟩
abbrev zeroSub : Subvariety elliptic where
  B := point
  inclusion := ⟨η[E], inferInstance⟩
  embedding := by
    apply AlgebraicGeometry.isClosedImmersion_of_comp_eq_id E.hom
    exact Over.w (η[E])

instance zeroSubSmooth : Smooth zeroSub.B.X.hom := zeroSub.B.smooth
instance zeroSubProjective : IsProjective zeroSub.B.X.hom := zeroSub.B.projective

abbrev negativeProjection : Projection zeroSub := ⟨elliptic, negative⟩
abbrev negativeFraction : FractionHom elliptic elliptic := ⟨negative, 1, by norm_num⟩
abbrev doubledFraction : FractionHom elliptic elliptic :=
  ⟨multiplication elliptic 2, 2, by norm_num⟩

private theorem negative_pullback : homPullback negative.hom 1 = -LinearMap.id := by
  have h := spec_homPullback_mul (𝟙 E) ((𝟙 E)⁻¹)
  rw [mul_inv_cancel, spec_homPullback_one, spec_homPullback_id] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

private theorem negative_points (p : ComplexPoint E) : Point.map negative.hom p = p⁻¹ := by
  change p ≫ (𝟙 E)⁻¹ = p⁻¹
  rw [GrpObj.comp_inv, Category.comp_id]

private theorem nonzero_class : ∃ x : HQ E 1, x ≠ 0 := by
  have := nontrivial_HQ_one_cubic
  exact exists_ne 0

private theorem negative_isogeny : ccm2_IsogenyOnPoints negative.hom := by
  constructor
  · have h : {p : ComplexPoint E | Point.map negative.hom p = 1} = {1} := by
      ext p
      change Point.map negative.hom p = 1 ↔ p = 1
      rw [negative_points p, inv_eq_one]
    rw [h]
    exact Set.finite_singleton _
  · intro p
    exact ⟨p⁻¹, by rw [negative_points, inv_inv]⟩

private theorem image_factorization :
    imageFactor negative ≫ imageInclusion negative = negative.hom := by
  apply Over.OverMorphism.ext
  exact Scheme.Hom.toImage_imageι _

-- Concrete examples for Variety, Hom, multiplication, imageModel, imageFactor and imageInclusion.
example : Module.finrank ℚ (HQ elliptic.X 1) = 2 := (by simpa using finrank_HQ_cubic 1)
example : Function.Surjective (Point.map negative.hom) := negative_isogeny.2
example : (multiplication elliptic 1).hom = 𝟙 E := by
  simp only [multiplication, Int.cast_one, AbelianEnd.one_hom]
example : ∃ x : HQ E 1,
    homPullback (imageFactor negative ≫ imageInclusion negative) 1 x ≠ 0 := by
  obtain ⟨x, hx⟩ := nonzero_class
  refine ⟨x, ?_⟩
  rw [image_factorization, negative_pullback]
  change -x ≠ 0
  exact neg_ne_zero.mpr hx
example : imageFactor negative ≫ imageInclusion negative = negative.hom := image_factorization

-- Concrete examples for Subvariety and Projection.
example : IsClosedImmersion zeroSub.inclusion.hom.left := zeroSub.embedding
example : homPullback negativeProjection.map.hom 1 = -LinearMap.id := negative_pullback

-- Concrete examples for additionMap, FractionHom and rationalPullback.
example (p : ComplexPoint E) :
    Point.map (additionMap zeroSub full) (lift (1 : ComplexPoint point.X) p) = p := by
  change (lift (1 : ComplexPoint point.X) p) ≫
    ((fst point.X E ≫ η[E]) * (snd point.X E ≫ 𝟙 E)) = p
  rw [MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, Category.comp_id]
  change (1 : ComplexPoint E) * p = p
  exact one_mul p

example : negativeFraction.denominator = 1 := rfl
example (x : HQ E 1) : rationalPullback negativeFraction x = -x := by
  change ((1 : ℚ)⁻¹ • homPullback negative.hom 1) x = -x
  rw [negative_pullback, inv_one, one_smul]
  rfl


private theorem hom_ext {A B : Variety} {f g : Hom A B} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem negative_square : negative.hom ≫ negative.hom = 𝟙 E := by
  apply complexPoint_hom_ext
  intro p
  change Point.map negative.hom (Point.map negative.hom p) = p
  rw [negative_points, negative_points, inv_inv]

private theorem zero_inclusion_one : zeroSub.inclusion.hom = (1 : point.X ⟶ E) := by
  change η[E] = (1 : MonoidalCategory.tensorUnit (Over (Spec ↧ℂ)) ⟶ E)
  simp only [Hom.one_def, toUnit_unit, Category.id_comp]

private theorem quotient_kernel :
    {a : ComplexPoint E | Point.map negativeProjection.map.hom a = 1} =
      Set.range (Point.map zeroSub.inclusion.hom) := by
  ext a
  change Point.map negative.hom a = 1 ↔ ∃ p, Point.map zeroSub.inclusion.hom p = a
  rw [negative_points a, inv_eq_one]
  constructor
  · rintro rfl
    refine ⟨(1 : ComplexPoint point.X), ?_⟩
    change (1 : ComplexPoint point.X) ≫ zeroSub.inclusion.hom = 1
    rw [zero_inclusion_one, MonObj.comp_one]
  · rintro ⟨p, hp⟩
    change p ≫ zeroSub.inclusion.hom = a at hp
    rw [zero_inclusion_one, MonObj.comp_one] at hp
    exact hp.symm

private theorem restriction_zero : homPullback zeroSub.inclusion.hom 1 = 0 := by
  rw [zero_inclusion_one, spec_homPullback_one]

private theorem negative_not_identity_on_class {x : HQ E 1} (hx : x ≠ 0) :
    homPullback negative.hom 1 x ≠ x := by
  rw [negative_pullback]
  change -x ≠ x
  intro h
  apply hx
  linear_combination (norm := module) (-1 / 2 : ℚ) • h

-- connected_image and connected_image_aux: the canonical factor is onto for inversion.
private theorem connected_image_check :
    Function.Surjective (Point.map (imageFactor negative)) := by
  haveI : Mono (imageInclusion negative) := by
    unfold imageInclusion
    infer_instance
  intro y
  obtain ⟨x, hx⟩ := negative_isogeny.2 (Point.map (imageInclusion negative) y)
  refine ⟨x, ?_⟩
  apply (cancel_mono (imageInclusion negative)).mp
  change (x ≫ imageFactor negative) ≫ imageInclusion negative = y ≫ imageInclusion negative
  rw [Category.assoc, image_factorization]
  exact hx

-- quotient_exists and quotient_exists_aux: the actual quotient by the zero subvariety.
private theorem quotient_exists_check (T : Variety) (f : Hom elliptic T) :
    ∃! g : Hom negativeProjection.Q T,
      negativeProjection.map.hom ≫ g.hom = f.hom := by
  refine ⟨⟨negative.hom ≫ f.hom, inferInstance⟩, ?_, ?_⟩
  · change negative.hom ≫ negative.hom ≫ f.hom = f.hom
    rw [← Category.assoc, negative_square, Category.id_comp]
  · intro g hg
    apply hom_ext
    change g.hom = negative.hom ≫ f.hom
    rw [← hg, ← Category.assoc, negative_square, Category.id_comp]

private theorem quotient_exists_falsification :
    ¬ ({a : ComplexPoint E | Point.map negativeProjection.map.hom a = 1} =
      Set.range (Point.map full.inclusion.hom)) := by
  intro h
  have huniv (p : ComplexPoint E) : p ∈ Set.range (Point.map full.inclusion.hom) :=
    ⟨p, by change p ≫ 𝟙 E = p; exact Category.comp_id p⟩
  have hone (p : ComplexPoint E) : p = 1 := by
    have hp := h ▸ huniv p
    change Point.map negative.hom p = 1 at hp
    rw [negative_points p, inv_eq_one] at hp
    exact hp
  have hmap : negative.hom = (1 : E ⟶ E) := by
    apply complexPoint_hom_ext
    intro p
    change Point.map negative.hom p = p ≫ (1 : E ⟶ E)
    rw [negative_points p, hone p, inv_one, MonObj.comp_one]
  obtain ⟨x, hx⟩ := nonzero_class
  have hzero := congrArg (fun f : E ⟶ E => homPullback f 1 x) hmap
  rw [negative_pullback, spec_homPullback_one] at hzero
  change -x = 0 at hzero
  exact hx (neg_eq_zero.mp hzero)

-- quotient_h1 and quotient_h1_aux: a positive-dimensional quotient, with non-identity map.
private theorem quotient_h1_check :
    Function.Injective (homPullback negativeProjection.map.hom 1) ∧
      LinearMap.range (homPullback negativeProjection.map.hom 1) =
        LinearMap.ker (homPullback zeroSub.inclusion.hom 1) := by
  change Function.Injective (homPullback negative.hom 1) ∧ _
  rw [negative_pullback, restriction_zero, LinearMap.ker_zero]
  constructor
  · intro x y h
    exact neg_injective h
  · apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨-x, by change - -x = x; exact neg_neg x⟩

private theorem quotient_h1_falsification :
    ¬ (LinearMap.range (homPullback negativeProjection.map.hom 1) =
      LinearMap.ker (homPullback negativeProjection.map.hom 1)) := by
  intro h
  obtain ⟨x, hx⟩ := nonzero_class
  have hr : -x ∈ LinearMap.range (homPullback negativeProjection.map.hom 1) :=
    ⟨x, by rw [negative_pullback]; rfl⟩
  rw [h] at hr
  change homPullback negative.hom 1 (-x) = 0 at hr
  rw [negative_pullback] at hr
  change - -x = 0 at hr
  exact hx (by simpa only [neg_neg] using hr)

-- surjective_of_injective_h1 and its auxiliary: inversion is onto and H¹-injective.
example : Function.Injective (homPullback negative.hom 1) ∧
    Function.Surjective (Point.map negative.hom) :=
  ⟨quotient_h1_check.1, negative_isogeny.2⟩

private theorem surjective_of_injective_h1_falsification :
    ¬ Function.Surjective (Point.map (multiplication elliptic 0).hom) := by
  have hc : (multiplication elliptic 0).hom = (1 : E ⟶ E) := by
    simp only [multiplication, Int.cast_zero, AbelianEnd.zero_hom]
  rw [hc]
  intro h
  have hmap : (1 : E ⟶ E) = 𝟙 E := by
    apply complexPoint_hom_ext
    intro p
    obtain ⟨q, hq⟩ := h p
    change q ≫ (1 : E ⟶ E) = p at hq
    rw [MonObj.comp_one] at hq
    rw [MonObj.comp_one, Category.comp_id, hq]
  obtain ⟨x, hx⟩ := nonzero_class
  have hz := congrArg (fun f : E ⟶ E => homPullback f 1 x) hmap
  rw [spec_homPullback_one, spec_homPullback_id] at hz
  exact hx hz.symm


private theorem addition_zero_full : additionMap zeroSub full = snd point.X E := by
  change (fst point.X E ≫ zeroSub.inclusion.hom) * (snd point.X E ≫ 𝟙 E) = snd point.X E
  rw [zero_inclusion_one, MonObj.comp_one, Category.comp_id, one_mul]

-- complement_exists and its auxiliary: the complement of zero is the full elliptic curve.
private theorem complement_exists_check : ccm2_IsogenyOnPoints (additionMap zeroSub full) := by
  rw [addition_zero_full]
  constructor
  · apply (Set.finite_singleton (1 : ComplexPoint (MonoidalCategory.tensorObj point.X E))).subset
    intro p hp
    change p = 1
    apply CartesianMonoidalCategory.hom_ext
    · apply toUnit_unique
    · change p ≫ snd point.X E = (1 : ComplexPoint _) ≫ snd point.X E
      rw [MonObj.one_comp]
      exact hp
  · intro p
    exact ⟨lift (1 : ComplexPoint point.X) p, lift_snd _ _⟩

private theorem complement_exists_falsification :
    ¬ ccm2_IsogenyOnPoints (additionMap zeroSub zeroSub) := by
  intro h
  apply surjective_of_injective_h1_falsification
  have hc : (multiplication elliptic 0).hom = (1 : E ⟶ E) := by
    simp only [multiplication, Int.cast_zero, AbelianEnd.zero_hom]
  rw [hc]
  intro p
  obtain ⟨q, hq⟩ := h.2 p
  have hz : additionMap zeroSub zeroSub =
      (1 : MonoidalCategory.tensorObj point.X point.X ⟶ E) := by
    change (fst point.X point.X ≫ zeroSub.inclusion.hom) *
      (snd point.X point.X ≫ zeroSub.inclusion.hom) = 1
    rw [zero_inclusion_one, MonObj.comp_one, MonObj.comp_one, one_mul]
  rw [hz] at hq
  change q ≫ (1 : _ ⟶ E) = p at hq
  rw [MonObj.comp_one] at hq
  refine ⟨(1 : ComplexPoint E), ?_⟩
  change (1 : ComplexPoint E) ≫ (1 : E ⟶ E) = p
  rw [MonObj.comp_one, hq]

private theorem multiplication_one : (multiplication elliptic 1).hom = 𝟙 E := by
  simp only [multiplication, Int.cast_one, AbelianEnd.one_hom]

private theorem multiplication_two_pullback :
    homPullback (multiplication elliptic 2).hom 1 =
      (2 : ℚ) • (LinearMap.id : HQ E 1 →ₗ[ℚ] HQ E 1) := by
  have hm : (multiplication elliptic 2).hom = (𝟙 E) * (𝟙 E) := by
    change (2 : AbelianEnd E).hom = _
    rw [show (2 : AbelianEnd E) = 1 + 1 by norm_num, AbelianEnd.add_hom,
      AbelianEnd.one_hom]
  rw [hm, spec_homPullback_mul, spec_homPullback_id]
  exact (two_smul ℚ LinearMap.id).symm

-- rational_inverse and its auxiliary: a genuine non-identity algebraic involution.
private theorem rational_inverse_check :
    negativeFraction.numerator.hom ≫ negative.hom =
        (multiplication elliptic negativeFraction.denominator).hom ∧
      negative.hom ≫ negativeFraction.numerator.hom =
        (multiplication elliptic negativeFraction.denominator).hom ∧
      (homPullback negative.hom 1).comp (rationalPullback negativeFraction) = LinearMap.id ∧
      (rationalPullback negativeFraction).comp (homPullback negative.hom 1) = LinearMap.id := by
  have hr : rationalPullback negativeFraction = -LinearMap.id := by
    change (1 : ℚ)⁻¹ • homPullback negative.hom 1 = -LinearMap.id
    rw [inv_one, one_smul, negative_pullback]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact negative_square.trans multiplication_one.symm
  · exact negative_square.trans multiplication_one.symm
  · rw [negative_pullback, hr]
    ext x
    change - -x = x
    exact neg_neg x
  · rw [negative_pullback, hr]
    ext x
    change - -x = x
    exact neg_neg x

private theorem doubled_fraction_action : rationalPullback doubledFraction = LinearMap.id := by
  change (2 : ℚ)⁻¹ • homPullback (multiplication elliptic 2).hom 1 = LinearMap.id
  rw [multiplication_two_pullback, smul_smul]
  norm_num

private theorem rational_inverse_falsification :
    homPullback doubledFraction.numerator.hom 1 ≠ rationalPullback doubledFraction := by
  rw [doubled_fraction_action, multiplication_two_pullback]
  intro h
  obtain ⟨x, hx⟩ := nonzero_class
  have he := LinearMap.congr_fun h x
  change (2 : ℚ) • x = x at he
  apply hx
  linear_combination (norm := module) he

-- denominator_clearing and its auxiliary: use a nontrivial multiplier, not the unit fraction.
private theorem denominator_clearing_check :
    (0 : ℕ) < 2 ∧
      (multiplication elliptic 2).hom ≫ (multiplication elliptic 1).hom =
        (multiplication elliptic 2).hom ∧
      (homPullback (multiplication elliptic 2).hom 1).comp
          (homPullback (multiplication elliptic 1).hom 1) =
        (2 : ℚ) • (LinearMap.id : HQ E 1 →ₗ[ℚ] HQ E 1) := by
  rw [multiplication_one, Category.comp_id, spec_homPullback_id, LinearMap.comp_id]
  exact ⟨by norm_num, rfl, multiplication_two_pullback⟩

private theorem denominator_clearing_falsification :
    ¬ ((multiplication elliptic 1).hom = (multiplication elliptic 0).hom) := by
  intro h
  have hc : (multiplication elliptic 0).hom = (1 : E ⟶ E) := by
    simp only [multiplication, Int.cast_zero, AbelianEnd.zero_hom]
  obtain ⟨x, hx⟩ := nonzero_class
  have he := congrArg (fun f : E ⟶ E => homPullback f 1 x) h
  rw [multiplication_one, hc, spec_homPullback_id, spec_homPullback_one] at he
  exact hx he


-- Removing positivity permits the zero section and zero multiplier simultaneously.
private theorem denominator_zero_degeneracy :
    (multiplication elliptic (0 : ℤ)).hom ≫ negative.hom =
        (multiplication elliptic (0 : ℤ)).hom ∧
      (homPullback (multiplication elliptic (0 : ℤ)).hom 1).comp
          (homPullback negative.hom 1) =
        (0 : ℚ) • (LinearMap.id : HQ E 1 →ₗ[ℚ] HQ E 1) := by
  simp only [multiplication, Int.cast_zero, AbelianEnd.zero_hom,
    MonObj.one_comp, spec_homPullback_one, LinearMap.zero_comp, zero_smul]
  exact ⟨trivial, trivial⟩

#print axioms denominator_zero_degeneracy

abbrev square : Variety where
  X := MonoidalCategory.tensorObj E E
  group := GrpObj.tensorObj.instTensorObj (G := E) (H := E)
  commutative := CategoryTheory.instIsCommMonObjTensorObj (M := E) (N := E)
  integral := complexSelfProductIntegral_of_isIntegral E
  smooth := by change Smooth (Limits.pullback.fst E.hom E.hom ≫ E.hom); infer_instance
  projective := by
    change IsProjective (Limits.pullback.fst E.hom E.hom ≫ E.hom)
    exact HodgeLean.Foundations.spec_g3c_isProjective_pullback_aux E.hom E.hom

instance : IsIntegral square.X.left := square.integral
instance : Smooth square.X.hom := square.smooth
instance : IsProjective square.X.hom := square.projective
instance : IsMonHom (1 : E ⟶ E) := by
  change IsMonHom (toUnit E ≫ η[E])
  infer_instance

abbrev firstFactor : Subvariety square where
  B := elliptic
  inclusion := ⟨lift (𝟙 E) (1 : E ⟶ E), inferInstance⟩
  embedding := by
    haveI : IsSeparated (fst E E).left := by
      change IsSeparated (Limits.pullback.fst E.hom E.hom)
      infer_instance
    haveI : IsClosedImmersion ((lift (𝟙 E) (1 : E ⟶ E)).left ≫ (fst E E).left) := by
      change IsClosedImmersion ((lift (𝟙 E) (1 : E ⟶ E) ≫ fst E E).left)
      rw [lift_fst]
      infer_instance
    exact IsClosedImmersion.of_comp _ (fst E E).left

abbrev secondFactor : Subvariety square where
  B := elliptic
  inclusion := ⟨lift (1 : E ⟶ E) (𝟙 E), inferInstance⟩
  embedding := by
    haveI : IsSeparated (snd E E).left := by
      change IsSeparated (Limits.pullback.snd E.hom E.hom)
      infer_instance
    haveI : IsClosedImmersion ((lift (1 : E ⟶ E) (𝟙 E)).left ≫ (snd E E).left) := by
      change IsClosedImmersion ((lift (1 : E ⟶ E) (𝟙 E) ≫ snd E E).left)
      rw [lift_snd]
      infer_instance
    exact IsClosedImmersion.of_comp _ (snd E E).left

abbrev factorQuotient : Projection firstFactor :=
  ⟨elliptic, ⟨snd E E, inferInstance⟩⟩

private theorem factor_addition : additionMap firstFactor secondFactor = 𝟙 square.X := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [additionMap, firstFactor, secondFactor, MonObj.mul_comp,
      Category.assoc, lift_fst, Category.comp_id, MonObj.comp_one, mul_one, Category.id_comp]
  · simp only [additionMap, firstFactor, secondFactor, MonObj.mul_comp,
      Category.assoc, lift_snd, Category.comp_id, MonObj.comp_one, one_mul, Category.id_comp]

private theorem factor_complement_check :
    ccm2_IsogenyOnPoints (additionMap firstFactor secondFactor) := by
  rw [factor_addition]
  constructor
  · simpa only [Point.map, Category.comp_id, Set.ofPred_eq_eq_singleton] using
      Set.finite_singleton (1 : ComplexPoint square.X)
  · intro p
    exact ⟨p, Category.comp_id p⟩

private theorem factor_quotient_h1_check :
    Function.Injective (homPullback factorQuotient.map.hom 1) ∧
      LinearMap.range (homPullback factorQuotient.map.hom 1) =
        LinearMap.ker (homPullback firstFactor.inclusion.hom 1) := by
  have hsecond : secondFactor.inclusion.hom ≫ factorQuotient.map.hom = 𝟙 E :=
    lift_snd _ _
  have hfirst : firstFactor.inclusion.hom ≫ factorQuotient.map.hom = (1 : E ⟶ E) :=
    lift_snd _ _
  have hdecomp :
      (fst E E ≫ firstFactor.inclusion.hom) *
        (snd E E ≫ secondFactor.inclusion.hom) = 𝟙 square.X := factor_addition
  constructor
  · intro x y h
    have hh := congrArg (fun z => homPullback secondFactor.inclusion.hom 1 z) h
    simpa only [← LinearMap.comp_apply, ← spec_homPullback_comp, hsecond,
      spec_homPullback_id, LinearMap.id_apply] using hh
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      change homPullback firstFactor.inclusion.hom 1
        (homPullback factorQuotient.map.hom 1 y) = 0
      rw [← LinearMap.comp_apply, ← spec_homPullback_comp, hfirst, spec_homPullback_one]
      rfl
    · intro hx
      refine ⟨homPullback secondFactor.inclusion.hom 1 x, ?_⟩
      have hd := congrArg (fun f : square.X ⟶ square.X => homPullback f 1 x) hdecomp
      rw [spec_homPullback_mul, spec_homPullback_id] at hd
      change homPullback firstFactor.inclusion.hom 1 x = 0 at hx
      simp only [LinearMap.add_apply, spec_homPullback_comp, LinearMap.comp_apply, hx,
        map_zero, zero_add, LinearMap.id_apply] at hd
      exact hd

private theorem factor_nonzero_check :
    (∃ x : HQ secondFactor.B.X 1, x ≠ 0) ∧
      (∃ x : HQ factorQuotient.Q.X 1, homPullback factorQuotient.map.hom 1 x ≠ 0) := by
  refine ⟨nonzero_class, ?_⟩
  obtain ⟨x, hx⟩ := nonzero_class
  refine ⟨x, fun h => hx (factor_quotient_h1_check.1 ?_)⟩
  simpa only [map_zero] using h

#print axioms factor_addition
#print axioms factor_complement_check
#print axioms factor_quotient_h1_check
#print axioms factor_nonzero_check

private theorem factor_quotient_geometry_check :
    Function.Surjective (Point.map factorQuotient.map.hom) ∧
      {a : ComplexPoint square.X | Point.map factorQuotient.map.hom a = 1} =
        Set.range (Point.map firstFactor.inclusion.hom) := by
  constructor
  · intro p
    exact ⟨lift (1 : ComplexPoint E) p, lift_snd _ _⟩
  · ext a
    change a ≫ snd E E = 1 ↔ ∃ b, b ≫ lift (𝟙 E) (1 : E ⟶ E) = a
    constructor
    · intro h
      refine ⟨a ≫ fst E E, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, Category.comp_id]
      · simp only [Category.assoc, lift_snd, MonObj.comp_one, h]
    · rintro ⟨b, rfl⟩
      rw [Category.assoc, lift_snd, MonObj.comp_one]

#print axioms factor_quotient_geometry_check

instance : IsIso (imageFactor firstFactor.inclusion) := by
  letI : IsClosedImmersion firstFactor.inclusion.hom.left := firstFactor.embedding
  letI : IsIso ((Over.forget (Spec ↧ℂ)).map (imageFactor firstFactor.inclusion)) := by
    change IsIso firstFactor.inclusion.hom.left.toImage
    infer_instance
  exact isIso_of_reflects_iso _ (Over.forget _)

private theorem factor_image_equation :
    imageFactor firstFactor.inclusion ≫ imageInclusion firstFactor.inclusion =
      firstFactor.inclusion.hom := by
  apply Over.OverMorphism.ext
  exact Scheme.Hom.toImage_imageι _

private theorem factor_connected_image_check :
    ∃ G : GrpObj (imageModel firstFactor.inclusion),
      letI := G
      IsCommMonObj (imageModel firstFactor.inclusion) ∧
      IsIntegral (imageModel firstFactor.inclusion).left ∧
      Smooth (imageModel firstFactor.inclusion).hom ∧
      IsProjective (imageModel firstFactor.inclusion).hom ∧
      IsMonHom (imageFactor firstFactor.inclusion) ∧
      IsMonHom (imageInclusion firstFactor.inclusion) ∧
      Function.Surjective (Point.map (imageFactor firstFactor.inclusion)) := by
  let e := asIso (imageFactor firstFactor.inclusion)
  letI : IsIso (imageFactor firstFactor.inclusion).left := by
    change IsIso ((Over.forget (Spec ↧ℂ)).map (imageFactor firstFactor.inclusion))
    infer_instance
  letI : GrpObj (imageModel firstFactor.inclusion) := GrpObj.ofIso e
  haveI : IsMonHom (imageFactor firstFactor.inclusion) := CategoryTheory.isMonHom_ofIso e
  haveI : IsIntegral (imageModel firstFactor.inclusion).left :=
    IsIntegral.of_isIso (imageFactor firstFactor.inclusion).left
  haveI : Smooth (imageModel firstFactor.inclusion).hom := by
    rw [← Over.w e.inv]
    infer_instance
  haveI : IsProjective (imageModel firstFactor.inclusion).hom := by
    let P := Classical.choice (IsProjective.nonempty_presentation (f := E.hom))
    letI : IsClosedImmersion P.immersion := P.isClosedImmersion
    refine ⟨⟨{ ambientDimension := P.ambientDimension,
                immersion := e.inv.left ≫ P.immersion,
                immersion_toBase := ?_ }⟩⟩
    rw [Category.assoc, P.immersion_toBase]
    exact Over.w e.inv
  haveI : IsCommMonObj (imageModel firstFactor.inclusion) :=
    isCommMonObj_of_complexSelfProductIntegral _
      (complexSelfProductIntegral_of_isIntegral _)
  have hi : imageInclusion firstFactor.inclusion = e.inv ≫ firstFactor.inclusion.hom := by
    rw [← factor_image_equation]
    exact (e.inv_hom_id_assoc _).symm
  haveI : IsMonHom (imageInclusion firstFactor.inclusion) := by
    rw [hi]
    infer_instance
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  intro y
  refine ⟨y ≫ e.inv, ?_⟩
  change (y ≫ e.inv) ≫ e.hom = y
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem nonidentity_point : ∃ p : ComplexPoint E, p ≠ 1 := by
  by_contra! h
  have hm : (𝟙 E) = (1 : E ⟶ E) := by
    apply complexPoint_hom_ext
    intro p
    rw [Category.comp_id, MonObj.comp_one, h p]
  obtain ⟨x, hx⟩ := nonzero_class
  have he := congrArg (fun f : E ⟶ E => homPullback f 1 x) hm
  rw [spec_homPullback_id, spec_homPullback_one] at he
  exact hx he

private theorem connected_image_geometric_falsification :
    Set.range (Point.map (imageInclusion firstFactor.inclusion)) ≠
      (Set.univ : Set (ComplexPoint square.X)) := by
  obtain ⟨p, hp⟩ := nonidentity_point
  intro h
  have hm : lift (1 : ComplexPoint E) p ∈
      Set.range (Point.map (imageInclusion firstFactor.inclusion)) := by
    rw [h]
    trivial
  obtain ⟨y, hy⟩ := hm
  have he : imageInclusion firstFactor.inclusion =
      inv (imageFactor firstFactor.inclusion) ≫ firstFactor.inclusion.hom := by
    rw [← factor_image_equation]
    simp only [IsIso.inv_hom_id_assoc]
  change y ≫ imageInclusion firstFactor.inclusion = lift (1 : ComplexPoint E) p at hy
  have hs := congrArg (fun z => z ≫ snd E E) hy
  rw [he, Category.assoc, Category.assoc, lift_snd, MonObj.comp_one, lift_snd] at hs
  rw [MonObj.comp_one] at hs
  exact hp hs.symm

#print axioms factor_image_equation
#print axioms nonidentity_point
#print axioms factor_connected_image_check
#print axioms connected_image_geometric_falsification

-- Examples for the seven public statements and their matching auxiliaries.
example : Function.Surjective (Point.map (imageFactor negative)) := connected_image_check
example : ∃! g : Hom negativeProjection.Q elliptic,
    negativeProjection.map.hom ≫ g.hom = negative.hom := quotient_exists_check elliptic negative
example : Function.Injective (homPullback negativeProjection.map.hom 1) ∧
    LinearMap.range (homPullback negativeProjection.map.hom 1) =
      LinearMap.ker (homPullback zeroSub.inclusion.hom 1) := quotient_h1_check
example : ccm2_IsogenyOnPoints (additionMap zeroSub full) := complement_exists_check
example : rationalPullback doubledFraction = LinearMap.id := doubled_fraction_action
example : (homPullback (multiplication elliptic 2).hom 1).comp
    (homPullback (multiplication elliptic 1).hom 1) =
      (2 : ℚ) • (LinearMap.id : HQ E 1 →ₗ[ℚ] HQ E 1) := denominator_clearing_check.2.2
example : ¬ ccm2_IsogenyOnPoints (multiplication elliptic 0).hom :=
  fun h => surjective_of_injective_h1_falsification h.2
example : ∃ x : HQ E 1, rationalPullback negativeFraction x ≠ x := by
  obtain ⟨x, hx⟩ := nonzero_class
  refine ⟨x, ?_⟩
  change ((1 : ℚ)⁻¹ • homPullback negative.hom 1) x ≠ x
  rw [inv_one, one_smul]
  exact negative_not_identity_on_class hx

#print axioms connected_image_check
#print axioms quotient_exists_check
#print axioms quotient_kernel
#print axioms quotient_exists_falsification
#print axioms quotient_h1_check
#print axioms quotient_h1_falsification
#print axioms surjective_of_injective_h1_falsification
#print axioms complement_exists_check
#print axioms complement_exists_falsification
#print axioms rational_inverse_check
#print axioms rational_inverse_falsification
#print axioms denominator_clearing_check
#print axioms denominator_clearing_falsification

end HodgeLean.Foundations.AbelianQuotient
