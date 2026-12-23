module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs
public import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
public import HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentationDefs
public import HodgeLean.Foundations.Library.Algebra.FieldDimension
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexPointExt
public import HodgeLean.Adapters.ExpHolomorphic
public import HodgeLean.Adapters.AbelianEndomorphisms

/-! # Field steps for the analytic generator of a Weil structure

The fields of `WeilAnalyticGenerator.AnalyticGenerator` that follow in one step from main's
library, stated for any group endomorphism of a complex FLT polarised abelian scheme
(`ComplexLatticeRepresentation.IsGroupEnd`) and specialized to the generator of a Weil structure
where the field needs it:
* the map of complex points of any endomorphism over the base is holomorphic
  (`holomorphic_pointMap`, from `HodgeLean.Adapters.spec_contMDiff_pointMap`);
* a group endomorphism respects the group law on complex points (`map_mul_of_isGroupEnd`) and is a
  morphism of group objects for `RelativeGroupLaw.grpObjOverMk` (`isMonHom_of_isGroupEnd`), so it has
  a complex-linear Lie action intertwining the exponential (`exists_lieAction_of_isGroupEnd`, from
  `HodgeLean.Adapters.spec_abelianEnd_analyticRepresentation`);
* the order acts additively in the group of endomorphisms, so `act (-x)` is `act x` followed by
  the group inverse (`act_neg_eq`), and the signed generator is the action of `±√-3`
  (`signedGenerator_generator`);
* the signed Rosati lines of a Weil structure are isomorphic (`rosatiLines_iso`), from the Rosati
  field of the structure and FLT's `locIsoOnBase_iff_nonempty_iso_of_field`.

Not claimed: the comparison of the algebraic tangent space with the analytic Lie algebra, and the
analytification of the Rosati line isomorphism (both in `WeilAnalyticGeneratorFieldInputs`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian TopologicalSpace
open CerednikDrinfeld.QM
open HodgeLean.Foundations
open CategoryTheory.MonoidalCategory
open scoped ContDiff Manifold CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps

open WeilModuli WeilAnalyticGenerator
open HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentation (IsGroupEnd)

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- The map of complex points of an endomorphism over the base pushes the point forward.
Source: FLT at 6e837e75, `CerednikDrinfeld.QM.pushPt` (checked against source). -/
theorem overHomToSchemeHomOver_pointMap {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f) (p : ComplexPoint (Over.mk X.f)) :
    overHomToSchemeHomOver (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) p) =
      pushPt e he (overHomToSchemeHomOver p) :=
  Subtype.ext rfl

/-- The map of complex points of an endomorphism of a complex polarised abelian scheme is
holomorphic.
Source: upstream HodgeConjecture at `2ead713`, `analyticAt_localChart_symm_map`, through
`HodgeLean.Adapters.spec_contMDiff_pointMap`. -/
theorem holomorphic_pointMap {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) :
    ContMDiff 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ)
      𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) ω (Point.map a) :=
  HodgeLean.Adapters.spec_contMDiff_pointMap _ _ _ _ a

/-- The actions of a Weil structure are group endomorphisms.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
the field `act_hom` of `WeilStructure`. -/
theorem isGroupEnd_act {g d n sig : ℕ} {S : Type} [CommRing S] {X : PolarisedAbelianScheme g d n S}
    (w : WeilStructure O star sig X) (x : O) : IsGroupEnd X (w.act x) :=
  ⟨w.act_over x, fun t P Q ↦ w.act_hom x t P Q⟩

/-- A group endomorphism respects the group law on complex points.
Source: FLT at 6e837e75, the field `act_hom` of `CerednikDrinfeld.QM.LatticeAction`
(checked against source). -/
theorem map_mul_of_isGroupEnd {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f) (h : IsGroupEnd X e) (p q : ComplexPoint (Over.mk X.f)) :
    overHomToSchemeHomOver (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
        (schemeHomOverToOverHom
          (X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver p) (overHomToSchemeHomOver q)))) =
      X.L.mul (𝟙 CSpec)
        (overHomToSchemeHomOver (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) p))
        (overHomToSchemeHomOver (Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) q)) := by
  obtain ⟨_, hmul⟩ := h
  simp only [overHomToSchemeHomOver_pointMap, overHomToSchemeHomOver_schemeHomOverToOverHom]
  exact hmul (𝟙 CSpec) _ _

/-- A group endomorphism multiplies points of the group object `grpObjOverMk`.
Source: FLT at 6e837e75, `RelativeGroupLaw.overHomEquivSchemeHomOver_mul` (checked against
source). -/
theorem comp_mul_of_isGroupEnd {g d n : ℕ} {S : Type} [CommRing S]
    (X : PolarisedAbelianScheme g d n S) (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
    (h : IsGroupEnd X e) (T : Over (Spec (CommRingCat.of S))) (x y : T ⟶ Over.mk X.f) :
    letI := X.L.grpObjOverMk
    (x * y) ≫ (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) =
      (x ≫ (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) *
        (y ≫ (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) := by
  letI := X.L.grpObjOverMk
  obtain ⟨_, hmul⟩ := h
  have hpush : ∀ z : T ⟶ Over.mk X.f,
      overHomEquivSchemeHomOver T X.f (z ≫ (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)) =
        pushPt e he (overHomEquivSchemeHomOver T X.f z) := fun _ ↦ Subtype.ext rfl
  apply (overHomEquivSchemeHomOver T X.f).injective
  rw [X.L.overHomEquivSchemeHomOver_mul T, hpush, hpush, hpush,
    X.L.overHomEquivSchemeHomOver_mul T]
  exact hmul T.hom _ _

/-- A group endomorphism is a morphism of the group object `grpObjOverMk`.
Source: Mathlib `IsMonHom`; FLT at 6e837e75, `RelativeGroupLaw.grpObjOverMk` (checked against
source). -/
theorem isMonHom_of_isGroupEnd {g d n : ℕ} {S : Type} [CommRing S]
    (X : PolarisedAbelianScheme g d n S) (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
    (h : IsGroupEnd X e) :
    letI := X.L.grpObjOverMk
    IsMonHom (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) := by
  letI := X.L.grpObjOverMk
  have hc := comp_mul_of_isGroupEnd X e he h
  constructor
  · rw [MonObj.one_eq_one]
    have h1 := hc _ (1 : 𝟙_ (Over (Spec (CommRingCat.of S))) ⟶ Over.mk X.f) 1
    rw [one_mul] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
  · rw [MonObj.mul_eq_mul, hc, MonObj.comp_mul, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.tensorHom_snd]

/-- A group endomorphism of a complex polarised abelian scheme has a complex-linear Lie action
intertwining the exponential. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
§1.2 (analytic representation; citation not checked against the text), through
`HodgeLean.Adapters.spec_abelianEnd_analyticRepresentation`. -/
theorem exists_lieAction_of_isGroupEnd {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f) (h : IsGroupEnd X e) :
    ∃ A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ),
      letI := X.L.grpObjOverMk
      ∀ v, Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
          (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
        (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul := by
  letI := X.L.grpObjOverMk
  haveI : IsMonHom (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f) := isMonHom_of_isGroupEnd X e he h
  obtain ⟨A, hA⟩ := HodgeLean.Adapters.spec_abelianEnd_analyticRepresentation (Over.mk X.f)
    ⟨Over.homMk e he, inferInstance⟩
  exact ⟨A, fun v ↦ (hA v).symm⟩

/-- The order acts additively in the group of endomorphisms of `grpObjOverMk`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
the field `act_add` of `WeilStructure`. -/
theorem homMk_act_add {g d n sig : ℕ} {S : Type} [CommRing S] {X : PolarisedAbelianScheme g d n S}
    (w : WeilStructure O star sig X) (x y : O) :
    letI := X.L.grpObjOverMk
    (Over.homMk (w.act (x + y)) (w.act_over (x + y)) : Over.mk X.f ⟶ Over.mk X.f) =
      Over.homMk (w.act x) (w.act_over x) * Over.homMk (w.act y) (w.act_over y) := by
  letI := X.L.grpObjOverMk
  have hpt : ∀ z : O, overHomEquivSchemeHomOver (Over.mk X.f) X.f
      (Over.homMk (w.act z) (w.act_over z) : Over.mk X.f ⟶ Over.mk X.f) =
        pushPt (w.act z) (w.act_over z) (overHomEquivSchemeHomOver (Over.mk X.f) X.f (𝟙 _)) :=
    fun z ↦ Subtype.ext (Category.id_comp (w.act z)).symm
  apply (overHomEquivSchemeHomOver (Over.mk X.f) X.f).injective
  rw [X.L.overHomEquivSchemeHomOver_mul (Over.mk X.f), hpt, hpt, hpt]
  exact w.act_add x y X.f _

/-- The action of `-x` is the action of `x` followed by the group inverse.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
FLT at 6e837e75, `Polarisation.negMor` (checked against source). -/
theorem act_neg_eq {g d n sig : ℕ} {S : Type} [CommRing S] {X : PolarisedAbelianScheme g d n S}
    (w : WeilStructure O star sig X) (x : O) :
    w.act (-x) = w.act x ≫ Polarisation.negMor X.f X.L := by
  letI := X.L.grpObjOverMk
  let α : O → (Over.mk X.f ⟶ Over.mk X.f) := fun z ↦ Over.homMk (w.act z) (w.act_over z)
  have hadd : ∀ z z' : O, α (z + z') = α z * α z' := homMk_act_add w
  have hzero : α 0 = 1 := by
    have h0 := hadd 0 0
    rw [add_zero] at h0
    exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
  have hneg : α (-x) = (α x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hadd, add_neg_cancel, hzero]
  have hι : (ι[Over.mk X.f]).left = Polarisation.negMor X.f X.L := by
    have h := X.L.grpObjOverMk_inv_eq
    exact congrArg Subtype.val h
  have h := congrArg CommaMorphism.left hneg
  rw [CategoryTheory.Hom.inv_def] at h
  rw [← hι]
  exact h

/-- The signed generator of a Weil structure is the action of `√-3` or of `-√-3`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
theorem signedGenerator_generator {g d n sig : ℕ} {X : PolarisedAbelianScheme g d n ℂ}
    (w : WeilStructure O star sig X) (positive : Bool) :
    signedGenerator X (generator w) positive =
      Over.homMk (w.act (if positive then ⟨0, 1⟩ else -⟨0, 1⟩))
        (w.act_over (if positive then ⟨0, 1⟩ else -⟨0, 1⟩)) := by
  cases positive
  · apply Over.OverMorphism.ext
    change w.act ⟨0, 1⟩ ≫ Polarisation.negMor X.f X.L = w.act (-⟨0, 1⟩)
    rw [act_neg_eq]
  · rfl

/-- The conjugate of `±√-3` is `∓√-3`.
Source: Mathlib `QuadraticAlgebra.star` (checked against Mathlib source). -/
theorem star_signedRoot (positive : Bool) :
    star (if positive then (⟨0, 1⟩ : O) else -⟨0, 1⟩) = if !positive then ⟨0, 1⟩ else -⟨0, 1⟩ := by
  cases positive <;> ext <;> simp

/-- The Rosati lines of the action of `y` and of its conjugate are isomorphic.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
FLT at 6e837e75, `Polarisation.locIsoOnBase_iff_nonempty_iso_of_field` (checked against source). -/
theorem rosatiLines_iso_act {g d n sig : ℕ} {X : PolarisedAbelianScheme g d n ℂ}
    (w : WeilStructure O star sig X) (y : O) :
    Nonempty (rosatiSecondLine X (Over.homMk (w.act y) (w.act_over y)) ≅
      rosatiFirstLine X (Over.homMk (w.act (star y)) (w.act_over (star y)))) :=
  (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).mp (w.rosati y)

/-- The signed Rosati lines of the generator of a Weil structure are isomorphic, for every
endomorphism with the same complex points.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
FLT at 6e837e75, `Polarisation.locIsoOnBase_iff_nonempty_iso_of_field` (checked against source). -/
theorem rosatiLines_iso {g d n sig : ℕ} {X : PolarisedAbelianScheme g d n ℂ}
    (w : WeilStructure O star sig X) (a : Over.mk X.f ⟶ Over.mk X.f)
    (ha : Point.map a = Point.map (generator w)) (positive : Bool) :
    Nonempty (rosatiSecondLine X (signedGenerator X a positive) ≅
      rosatiFirstLine X (signedGenerator X a (!positive))) := by
  obtain rfl : a = generator w := Over.hom_ext_of_point_map ha
  rw [signedGenerator_generator, signedGenerator_generator, ← star_signedRoot]
  exact rosatiLines_iso_act w _

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps

#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.overHomToSchemeHomOver_pointMap
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.holomorphic_pointMap
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.isGroupEnd_act
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.map_mul_of_isGroupEnd
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.comp_mul_of_isGroupEnd
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.isMonHom_of_isGroupEnd
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.exists_lieAction_of_isGroupEnd
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.homMk_act_add
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.act_neg_eq
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.signedGenerator_generator
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.star_signedRoot
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.rosatiLines_iso_act
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps.rosatiLines_iso
