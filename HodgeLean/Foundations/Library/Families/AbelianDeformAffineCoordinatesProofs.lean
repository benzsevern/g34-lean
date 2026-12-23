module

public import HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Translation of affine-chart derivations to the unit -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs

open AbelianDeformGluing AbelianDeformMorphism

universe u v

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "dbl[" X "]" => CategoryTheory.CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) ≫ μ[X]
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

section SquareZeroLift

variable {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
  [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
  [Module k M] [Module B M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k B M] [IsScalarTower B A M]

private def derivationToSquareZero (d : Derivation k B M) : B →ₐ[k] TrivSqZeroExt A M where
  toFun b := (algebraMap B A b, d b)
  map_one' := TrivSqZeroExt.ext (map_one (algebraMap B A)) d.map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext (map_zero (algebraMap B A)) (map_zero d)
  map_add' a b := TrivSqZeroExt.ext (map_add (algebraMap B A) a b) (map_add d a b)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul (algebraMap B A) a b) ?_
    change d (a * b) = algebraMap B A a • d b + MulOpposite.op (algebraMap B A b) • d a
    simp only [d.leibniz, IsCentralScalar.op_smul_eq_smul, IsScalarTower.algebraMap_smul]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact (IsScalarTower.algebraMap_apply k B A r).symm
    · exact d.map_algebraMap r

private def squareZeroLiftDerivationEquiv :
    Derivation k B M ≃ {f : B →ₐ[k] TrivSqZeroExt A M //
      (TrivSqZeroExt.fstHom k A M).comp f = IsScalarTower.toAlgHom k B A} where
  toFun d := ⟨derivationToSquareZero d, AlgHom.ext fun _ => rfl⟩
  invFun f := by
    let d := ((TrivSqZeroExt.sndHom A M).restrictScalars k).comp f.val.toLinearMap
    refine Derivation.mk' d fun a b => ?_
    have hf (x : B) : (f.val x).fst = algebraMap B A x := DFunLike.congr_fun f.property x
    change (f.val (a * b)).snd = a • (f.val b).snd + b • (f.val a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul]
    change (f.val a).fst • (f.val b).snd + MulOpposite.op (f.val b).fst • (f.val a).snd = _
    simp only [hf, IsCentralScalar.op_smul_eq_smul, IsScalarTower.algebraMap_smul]
  left_inv d := Derivation.ext fun _ => rfl
  right_inv f := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    exact TrivSqZeroExt.ext (DFunLike.congr_fun f.property a).symm rfl

end SquareZeroLift

open CartesianMonoidalCategory (lift toUnit)

/-- The commutative group of points of a commutative group object. -/
@[expose] noncomputable def commGroupOfPoints {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (T : C) (G : CommGrp C) :
    CommGroup (T ⟶ G.X) where
  mul a b := lift a b ≫ μ[G.X]
  one := toUnit T ≫ η[G.X]
  inv a := a ≫ ι[G.X]
  mul_assoc a b c := by
    change lift (lift a b ≫ μ[G.X]) c ≫ μ[G.X] = lift a (lift b c ≫ μ[G.X]) ≫ μ[G.X]
    rw [← CartesianMonoidalCategory.lift_whiskerRight_assoc, MonObj.mul_assoc,
      CartesianMonoidalCategory.lift_lift_associator_hom_assoc, CartesianMonoidalCategory.lift_whiskerLeft_assoc]
  one_mul a := by
    change lift (toUnit T ≫ η[G.X]) a ≫ μ[G.X] = a
    rw [← CartesianMonoidalCategory.lift_whiskerRight_assoc, MonObj.one_mul,
      CartesianMonoidalCategory.lift_leftUnitor_hom]
  mul_one a := by
    change lift a (toUnit T ≫ η[G.X]) ≫ μ[G.X] = a
    rw [← CartesianMonoidalCategory.lift_whiskerLeft_assoc, MonObj.mul_one,
      CartesianMonoidalCategory.lift_rightUnitor_hom]
  inv_mul_cancel a := by
    change lift (a ≫ ι[G.X]) a ≫ μ[G.X] = toUnit T ≫ η[G.X]
    have ha : a ≫ lift ι[G.X] (𝟙 G.X) = lift (a ≫ ι[G.X]) a := by
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id]
    rw [← ha, Category.assoc, GrpObj.left_inv, ← Category.assoc,
      SemiCartesianMonoidalCategory.toUnit_unique (a ≫ toUnit G.X) (toUnit T)]
  mul_comm a b := by
    change lift a b ≫ μ[G.X] = lift b a ≫ μ[G.X]
    rw [← CartesianMonoidalCategory.lift_braiding_hom a b, Category.assoc, IsCommMonObj.mul_comm]

private theorem commGroupOfPoints_mul {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (T : C) (G : CommGrp C)
    (a b : T ⟶ G.X) :
    letI := commGroupOfPoints T G
    a * b = lift a b ≫ μ[G.X] := rfl

private noncomputable def precomposePoints {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (G : CommGrp C) {T U : C} (f : T ⟶ U) :
    letI := commGroupOfPoints T G
    letI := commGroupOfPoints U G
    (U ⟶ G.X) →* (T ⟶ G.X) := by
  letI := commGroupOfPoints T G
  letI := commGroupOfPoints U G
  refine MonoidHom.mk' (fun a => f ≫ a) fun a b => ?_
  change f ≫ (lift a b ≫ μ[G.X]) = lift (f ≫ a) (f ≫ b) ≫ μ[G.X]
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]

private def translateGroupFibre {G H : Type*} [CommGroup G] [CommGroup H]
    (p : G →* H) (s : H →* G) (hs : ∀ b, p (s b) = b) (b : H) :
    {a : G // p a = b} ≃ {a : G // p a = 1} where
  toFun a := ⟨(s b)⁻¹ * a.val, by rw [map_mul, map_inv, hs, a.property, inv_mul_cancel]⟩
  invFun a := ⟨s b * a.val, by rw [map_mul, hs, a.property, mul_one]⟩
  left_inv a := by
    apply Subtype.ext
    change s b * ((s b)⁻¹ * a.val) = a.val
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  right_inv a := by
    apply Subtype.ext
    change (s b)⁻¹ * (s b * a.val) = a.val
    rw [← mul_assoc, inv_mul_cancel, one_mul]

private theorem translateGroupFibre_doubling {G H : Type*} [CommGroup G] [CommGroup H]
    (p : G →* H) (s : H →* G) (hs : ∀ b, p (s b) = b) (b : H) (a : {a : G // p a = b}) :
    (translateGroupFibre p s hs (b * b) ⟨a.val * a.val, by rw [map_mul, a.property]⟩).val =
      (translateGroupFibre p s hs b a).val * (translateGroupFibre p s hs b a).val := by
  change (s (b * b))⁻¹ * (a.val * a.val) = ((s b)⁻¹ * a.val) * ((s b)⁻¹ * a.val)
  rw [map_mul, mul_inv_rev]
  ac_rfl

/-- Translation by the retraction of a base point identifies the lifts of a
point with the lifts of the unit: `a ↦ (r ≫ b)⁻¹ * a`. -/
noncomputable def translatePointLift {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (G : CommGrp C)
    {T U : C} (i : T ⟶ U) (r : U ⟶ T) (hir : i ≫ r = 𝟙 T) (b : T ⟶ G.X) :
    letI := commGroupOfPoints T G
    {a : U ⟶ G.X // i ≫ a = b} ≃ {a : U ⟶ G.X // i ≫ a = 1} := by
  letI := commGroupOfPoints T G
  letI := commGroupOfPoints U G
  let p := precomposePoints G i
  let s := precomposePoints G r
  have hs (x : T ⟶ G.X) : p (s x) = x := by
    change i ≫ r ≫ x = x
    rw [← Category.assoc, hir, Category.id_comp]
  change {a // p a = b} ≃ {a // p a = (1 : T ⟶ G.X)}
  exact @translateGroupFibre (U ⟶ G.X) (T ⟶ G.X) (commGroupOfPoints U G) (commGroupOfPoints T G) p s hs b

private theorem commGroupOfPoints_square {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (T : C) (G : CommGrp C)
    (a : T ⟶ G.X) :
    letI := commGroupOfPoints T G
    a * a = a ≫ dbl[G.X] := by
  rw [commGroupOfPoints_mul T G, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, Category.comp_id]

/-- Translation to the unit commutes with doubling on lifts of points. -/
theorem translatePointLift_doubling {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (G : CommGrp C)
    {T U : C} (i : T ⟶ U) (r : U ⟶ T) (hir : i ≫ r = 𝟙 T)
    (b : T ⟶ G.X) (a : {a : U ⟶ G.X // i ≫ a = b}) :
    (translatePointLift G i r hir (b ≫ dbl[G.X])
      ⟨a.val ≫ dbl[G.X], by rw [← Category.assoc, a.property]⟩).val =
        (translatePointLift G i r hir b a).val ≫ dbl[G.X] := by
  letI := commGroupOfPoints T G
  letI := commGroupOfPoints U G
  have hs (x : T ⟶ G.X) : precomposePoints G i (precomposePoints G r x) = x := by
    change i ≫ r ≫ x = x
    rw [← Category.assoc, hir, Category.id_comp]
  have h := @translateGroupFibre_doubling (U ⟶ G.X) (T ⟶ G.X)
    (commGroupOfPoints U G) (commGroupOfPoints T G)
    (precomposePoints G i) (precomposePoints G r) hs b a
  change ((r ≫ (b * b))⁻¹ * (a.val * a.val) : U ⟶ G.X) =
    ((r ≫ b)⁻¹ * a.val) * ((r ≫ b)⁻¹ * a.val) at h
  change ((r ≫ (b ≫ dbl[G.X]))⁻¹ * (a.val ≫ dbl[G.X]) : U ⟶ G.X) =
    ((r ≫ b)⁻¹ * a.val) ≫ dbl[G.X]
  rw [commGroupOfPoints_square T G, commGroupOfPoints_square U G,
    commGroupOfPoints_square U G] at h
  exact h

theorem specMap_surjective_of_squareZero_kernel {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q)
    (hq₂ : RingHom.ker q * RingHom.ker q = ⊥) : Surjective σ[q] := by
  have hd : DenseRange (PrimeSpectrum.comap q) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical q).2 fun x hx => by
      refine mem_nilradical.mpr ⟨2, ?_⟩
      rw [pow_two]
      have hxx := Ideal.mul_mem_mul hx hx
      rw [hq₂] at hxx
      exact hxx
  have hc := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective B q hq).isClosed_range
  have hr := denseRange_iff_closure_range.mp hd
  rw [hc.closure_eq] at hr
  exact ⟨Set.range_eq_univ.mp hr⟩

private theorem specSquareZero_restriction_surjective
    (A M : Type u) [CommRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    Surjective σ[(TrivSqZeroExt.fstHom A A M).toRingHom] := by
  apply specMap_surjective_of_squareZero_kernel
  · exact TrivSqZeroExt.fst_surjective
  · exact (pow_two (TrivSqZeroExt.kerIdeal A M)) ▸ TrivSqZeroExt.kerIdeal_sq A M

private theorem specSquareZero_restriction_section
    (A M : Type u) [CommRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    σ[(TrivSqZeroExt.fstHom A A M).toRingHom] ≫
      σ[(TrivSqZeroExt.inlAlgHom A A M).toRingHom] = 𝟙 (Spec (CommRingCat.of A)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  rfl

private noncomputable def liftsThroughOpenImmersion
    {T U X V : Scheme.{u}} (i : T ⟶ U) [Surjective i] (j : V ⟶ X) [IsOpenImmersion j]
    (b : T ⟶ V) :
    {a : U ⟶ V // i ≫ a = b} ≃ {a : U ⟶ X // i ≫ a = b ≫ j} where
  toFun a := ⟨a.val ≫ j, by rw [← Category.assoc, a.property]⟩
  invFun a := by
    have hr : Set.range a.val ⊆ Set.range j := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := i.surjective u
      refine ⟨b t, ?_⟩
      exact (congrArg (fun m : T ⟶ X => m t) a.property).symm
    refine ⟨IsOpenImmersion.lift j a.val hr, (cancel_mono j).mp ?_⟩
    rw [Category.assoc, IsOpenImmersion.lift_fac, a.property]
  left_inv a := by
    apply Subtype.ext
    apply (cancel_mono j).mp
    exact IsOpenImmersion.lift_fac j _ _
  right_inv a := Subtype.ext (IsOpenImmersion.lift_fac j _ _)

/-- The affine scheme of a base algebra as an object over the base spectrum. -/
noncomputable abbrev affineOver (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk σ[algebraMap k A]

/-- The map of affine schemes over the base induced by an algebra homomorphism. -/
noncomputable def affineOverMap {k A B : Type u}
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) : affineOver k B ⟶ affineOver k A :=
  Over.homMk σ[f.toRingHom] (by
    change σ[f.toRingHom] ≫ σ[algebraMap k A] = σ[algebraMap k B]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext f.commutes))

private theorem affineOverMap_comp {k A B C : Type u}
    [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    affineOverMap (g.comp f) = affineOverMap g ≫ affineOverMap f :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom))

private noncomputable def affineOverPointsEquiv {k A B : Type u}
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] :
    (B →ₐ[k] A) ≃ (affineOver k A ⟶ affineOver k B) where
  toFun := affineOverMap
  invFun f := by
    let r := Spec.preimage f.left
    have hr : CommRingCat.ofHom (algebraMap k B) ≫ r = CommRingCat.ofHom (algebraMap k A) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      change Spec.map (Spec.preimage f.left) ≫ σ[algebraMap k B] = σ[algebraMap k A]
      rw [Spec.map_preimage]
      exact f.w
    exact ⟨r.hom, fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) x⟩
  left_inv f := by
    apply AlgHom.ext
    intro x
    change (Spec.preimage σ[f.toRingHom]).hom x = f x
    rw [Spec.preimage_map]
    rfl
  right_inv f := by
    apply Over.OverMorphism.ext
    change Spec.map (Spec.preimage f.left) = f.left
    exact Spec.map_preimage f.left

/-- The inclusion of an affine open chart over the base spectrum. -/
noncomputable def affineOpenOver {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) {U : X.left.Opens} (hU : IsAffineOpen U) :
    letI := sectionAlg X.hom U
    affineOver k Γ(X.left, U) ⟶ X := by
  letI := sectionAlg X.hom U
  refine Over.homMk hU.fromSpec ?_
  change hU.fromSpec ≫ X.hom = σ[algebraMap k Γ(X.left, U)]
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top (Spec (.of k))) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- The affine chart map over the base spectrum is an open immersion. -/
instance affineOpenOver_isOpenImmersion {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsOpenImmersion (affineOpenOver X hU).left :=
  inferInstanceAs (IsOpenImmersion hU.fromSpec)

theorem affineOpenOver_comp {k : Type u} [CommRing k]
    {X Y : Over (Spec (CommRingCat.of k))} (m : X ⟶ Y)
    {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ m.left ⁻¹ᵁ V) :
    letI := sectionAlg X.hom U
    letI := sectionAlg Y.hom V
    affineOpenOver X hU ≫ m = affineOverMap (pullSections m.left m.w h) ≫ affineOpenOver Y hV := by
  letI := sectionAlg X.hom U
  letI := sectionAlg Y.hom V
  apply Over.OverMorphism.ext
  exact (hV.SpecMap_appLE_fromSpec m.left hU h).symm

theorem affineOpenOver_restrict {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    letI := sectionAlg X.hom U
    letI := sectionAlg X.hom V
    affineOpenOver X hV =
      affineOverMap (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h) ≫ affineOpenOver X hU := by
  letI := sectionAlg X.hom U
  letI := sectionAlg X.hom V
  have h' : V ≤ (𝟙 X.left) ⁻¹ᵁ U := by
    rw [Scheme.Hom.id_preimage]
    exact h
  have hc := affineOpenOver_comp (𝟙 X) hV hU h'
  change affineOpenOver X hV ≫ 𝟙 X =
    affineOverMap (pullSections (𝟙 X.left) (Category.id_comp X.hom) h') ≫ affineOpenOver X hU at hc
  rw [Category.comp_id, AbelianDeformClosedFibreProofs.pullSections_identity X.hom h h'] at hc
  exact hc

#print axioms affineOpenOver_restrict

/-- Choose an affine chart containing the unit and the corresponding augmentation. -/
theorem exists_affineOpenOver_unit {k : Type u} [Field k]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) :
    ∃ (U : G.X.left.Opens) (hU : IsAffineOpen U),
      letI := sectionAlg G.X.hom U
      ∃ ε : Γ(G.X.left, U) →ₐ[k] k,
        ∀ (A : Type u) [CommRing A] [Algebra k A],
          letI := commGroupOfPoints (affineOver k A) G
          affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver G.X hU = 1 := by
  letI := commGroupOfPoints (affineOver k k) G
  let e : affineOver k k ⟶ G.X := 1
  let x : PrimeSpectrum k := default
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := e.left x) (Opens.mem_top _)
  letI := sectionAlg G.X.hom U
  let j := affineOpenOver G.X hU
  have hr : Set.range e.left ⊆ Set.range j.left := by
    change Set.range e.left ⊆ Set.range hU.fromSpec
    rw [hU.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum k) y x]
  let g := IsOpenImmersion.lift j.left e.left hr
  have hf : g ≫ j.left = e.left := IsOpenImmersion.lift_fac j.left e.left hr
  let f : affineOver k k ⟶ affineOver k Γ(G.X.left, U) := Over.homMk g (by
    rw [← j.w, ← Category.assoc, hf, e.w])
  let E := affineOverPointsEquiv (k := k) (A := k) (B := Γ(G.X.left, U))
  refine ⟨U, hU, E.symm f, fun A _ _ => ?_⟩
  have he : affineOverMap (E.symm f) ≫ j = e := by
    change E (E.symm f) ≫ j = e
    rw [E.apply_symm_apply]
    exact Over.OverMorphism.ext hf
  rw [affineOverMap_comp, Category.assoc, he]
  exact map_one (precomposePoints G (affineOverMap (Algebra.ofId k A)))

#print axioms affineOpenOver
#print axioms affineOpenOver_isOpenImmersion
#print axioms affineOpenOver_comp
#print axioms exists_affineOpenOver_unit

private noncomputable def affineDerivationLiftsEquiv
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
    [Module k M] [Module B M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k B M] [IsScalarTower B A M] :
    Derivation k B M ≃ {f : affineOver k (TrivSqZeroExt A M) ⟶ affineOver k B //
      affineOverMap (TrivSqZeroExt.fstHom k A M) ≫ f =
        affineOverMap (IsScalarTower.toAlgHom k B A)} := by
  let e := affineOverPointsEquiv (k := k) (A := TrivSqZeroExt A M) (B := B)
  refine (squareZeroLiftDerivationEquiv (A := A)).trans (Equiv.subtypeEquiv e fun f => ?_)
  change _ ↔ affineOverMap (TrivSqZeroExt.fstHom k A M) ≫ affineOverMap f =
    affineOverMap (IsScalarTower.toAlgHom k B A)
  rw [← affineOverMap_comp]
  let reduced := affineOverPointsEquiv (k := k) (A := A) (B := B)
  change (TrivSqZeroExt.fstHom k A M).comp f = IsScalarTower.toAlgHom k B A ↔
    reduced ((TrivSqZeroExt.fstHom k A M).comp f) = reduced (IsScalarTower.toAlgHom k B A)
  refine ⟨congrArg reduced, fun h => ?_⟩
  have h' := congrArg reduced.symm h
  simpa only [Equiv.symm_apply_apply] using h'

private noncomputable def liftsThroughOpenImmersionOver
    {S : Scheme.{u}} {T U X V : Over S} (i : T ⟶ U) [Surjective i.left]
    (j : V ⟶ X) [IsOpenImmersion j.left] (b : T ⟶ V) :
    {a : U ⟶ V // i ≫ a = b} ≃ {a : U ⟶ X // i ≫ a = b ≫ j} := by
  let e := liftsThroughOpenImmersion i.left j.left b.left
  let underlying (a : {a : U ⟶ X // i ≫ a = b ≫ j}) :
      {a : U.left ⟶ X.left // i.left ≫ a = b.left ≫ j.left} :=
    ⟨a.val.left, congrArg (fun f : T ⟶ X => f.left) a.property⟩
  let liftBack (a : {a : U ⟶ X // i ≫ a = b ≫ j}) := e.symm (underlying a)
  have fac (a : {a : U ⟶ X // i ≫ a = b ≫ j}) : (liftBack a).val ≫ j.left = a.val.left :=
    congrArg Subtype.val (e.apply_symm_apply (underlying a))
  let forward (a : {a : U ⟶ V // i ≫ a = b}) : {a : U ⟶ X // i ≫ a = b ≫ j} :=
    ⟨a.val ≫ j, by rw [← Category.assoc, a.property]⟩
  refine ⟨forward, fun a => ?_, ?_, ?_⟩
  · have hw : (liftBack a).val ≫ V.hom = U.hom := by
      rw [← j.w, ← Category.assoc, fac, a.val.w]
    exact ⟨Over.homMk (liftBack a).val hw, Over.OverMorphism.ext (liftBack a).property⟩
  · intro a
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply (cancel_mono j.left).mp
    exact fac (forward a)
  · intro a
    exact Subtype.ext (Over.OverMorphism.ext (fac a))

/-- Derivations on an affine chart through the unit correspond to the
square-zero lifts of the unit point. -/
noncomputable def unitDerivationLiftsEquiv
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
    [Module k M] [Module B M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k B M] [IsScalarTower B A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1) :
    letI := commGroupOfPoints (affineOver k A) G
    Derivation k B M ≃ {a : affineOver k (TrivSqZeroExt A M) ⟶ G.X //
      affineOverMap (TrivSqZeroExt.fstHom k A M) ≫ a = 1} := by
  letI := commGroupOfPoints (affineOver k A) G
  let i := affineOverMap (TrivSqZeroExt.fstHom k A M)
  letI : Surjective i.left := specSquareZero_restriction_surjective A M
  let intoChart := liftsThroughOpenImmersionOver i j (affineOverMap (IsScalarTower.toAlgHom k B A))
  let toUnitFibre : {a : affineOver k (TrivSqZeroExt A M) ⟶ G.X //
      i ≫ a = affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j} ≃
      {a : affineOver k (TrivSqZeroExt A M) ⟶ G.X // i ≫ a = 1} :=
    Equiv.subtypeEquivRight fun a => by rw [hj]
  exact affineDerivationLiftsEquiv.trans (intoChart.trans toUnitFibre)

private noncomputable def affineChartDerivationLift
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
    [Module k M] [Module B M] [Module A M]
    [IsScalarTower k A M] [IsScalarTower k B M] [IsScalarTower B A M]
    {X : Over (Spec (CommRingCat.of k))} (j : affineOver k B ⟶ X) (d : Derivation k B M) :
    letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
    letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
    letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
      change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
      exact smul_assoc r (MulOpposite.unop a) x⟩
    {a : affineOver k (TrivSqZeroExt A M) ⟶ X //
      affineOverMap (TrivSqZeroExt.fstHom k A M) ≫ a =
        affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j} := by
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  exact ⟨affineOverMap (derivationToSquareZero d) ≫ j,
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (affineDerivationLiftsEquiv d).property)⟩

#print axioms affineChartDerivationLift

private noncomputable def translatedDerivationLiftsEquiv
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
    [Module k M] [Module B M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k B M] [IsScalarTower B A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (b : affineOver k A ⟶ G.X)
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1) :
    Derivation k B M ≃ {a : affineOver k (TrivSqZeroExt A M) ⟶ G.X //
      affineOverMap (TrivSqZeroExt.fstHom k A M) ≫ a = b} := by
  let i := affineOverMap (TrivSqZeroExt.fstHom k A M)
  let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
  have hir : i ≫ r = 𝟙 _ := Over.OverMorphism.ext (specSquareZero_restriction_section A M)
  exact (unitDerivationLiftsEquiv G j hj).trans (translatePointLift G i r hir b).symm

section UnitDerivationLifts

variable {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
  [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
  [Module k M] [Module B M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k B M] [IsScalarTower B A M]

private theorem unitDerivationLiftsEquiv_zero
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1) :
    letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
    (unitDerivationLiftsEquiv G j hj (0 : Derivation k B M)).val = 1 := by
  letI := commGroupOfPoints (affineOver k A) G
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  let r := TrivSqZeroExt.inlAlgHom k A M
  have h : derivationToSquareZero (A := A) (0 : Derivation k B M) =
      r.comp (IsScalarTower.toAlgHom k B A) := AlgHom.ext fun _ => rfl
  change affineOverMap (derivationToSquareZero (A := A) (0 : Derivation k B M)) ≫ j = 1
  rw [h, affineOverMap_comp, Category.assoc, hj]
  exact map_one (precomposePoints G (affineOverMap r))

private theorem unitDerivationLiftsEquiv_natural
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1)
    {N : Type u} [AddCommGroup N] [Module k N] [Module B N] [Module A N] [Module Aᵐᵒᵖ N]
    [IsCentralScalar A N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
    [IsScalarTower k B N] [IsScalarTower B A N]
    (l : M →ₗ[A] N) (d : Derivation k B M) (e : Derivation k B N) (he : ∀ x, e x = l (d x)) :
    affineOverMap ((TrivSqZeroExt.map l).restrictScalars k) ≫ (unitDerivationLiftsEquiv G j hj d).val =
      (unitDerivationLiftsEquiv G j hj e).val := by
  let f := (TrivSqZeroExt.map l).restrictScalars k
  have h : f.comp (derivationToSquareZero (A := A) d) =
      derivationToSquareZero (A := A) e := by
    apply AlgHom.ext
    intro x
    let a : TrivSqZeroExt A M := (algebraMap B A x, d x)
    let b : TrivSqZeroExt A N := (algebraMap B A x, e x)
    change TrivSqZeroExt.map l a = b
    have ha : a = TrivSqZeroExt.inl (algebraMap B A x) + TrivSqZeroExt.inr (d x) :=
      (TrivSqZeroExt.inl_fst_add_inr_snd_eq a).symm
    have hb : b = TrivSqZeroExt.inl (algebraMap B A x) + TrivSqZeroExt.inr (e x) :=
      (TrivSqZeroExt.inl_fst_add_inr_snd_eq b).symm
    rw [ha, map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, hb, he]
  change affineOverMap f ≫ (affineOverMap (derivationToSquareZero d) ≫ j) =
    affineOverMap (derivationToSquareZero e) ≫ j
  rw [← Category.assoc, ← affineOverMap_comp, h]

private def pairDerivations (d e : Derivation k B M) : Derivation k B (M × M) :=
  Derivation.mk' (d.toLinearMap.prod e.toLinearMap) fun x y => Prod.ext (d.leibniz x y) (e.leibniz x y)

/-- The unit-point lift of a sum of derivations is the product of the lifts. -/
theorem unitDerivationLiftsEquiv_add
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1)
    (d e : Derivation k B M) :
    letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
    (unitDerivationLiftsEquiv G j hj (d + e)).val =
      (unitDerivationLiftsEquiv G j hj d).val * (unitDerivationLiftsEquiv G j hj e).val := by
  letI := commGroupOfPoints (affineOver k A) G
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A (M × M))) G
  let point := unitDerivationLiftsEquiv (M := M) G j hj
  let pairedPoint := unitDerivationLiftsEquiv (M := M × M) G j hj
  let p := LinearMap.fst A M M
  let q := LinearMap.snd A M M
  let first := affineOverMap ((TrivSqZeroExt.map p).restrictScalars k)
  let second := affineOverMap ((TrivSqZeroExt.map q).restrictScalars k)
  let add := affineOverMap ((TrivSqZeroExt.map (p + q)).restrictScalars k)
  have first_pair (x y : Derivation k B M) :
      first ≫ (pairedPoint (pairDerivations x y)).val = (point x).val :=
    unitDerivationLiftsEquiv_natural G j hj p (pairDerivations x y) x fun _ => rfl
  have second_pair (x y : Derivation k B M) :
      second ≫ (pairedPoint (pairDerivations x y)).val = (point y).val :=
    unitDerivationLiftsEquiv_natural G j hj q (pairDerivations x y) y fun _ => rfl
  have add_pair (x y : Derivation k B M) :
      add ≫ (pairedPoint (pairDerivations x y)).val = (point (x + y)).val :=
    unitDerivationLiftsEquiv_natural G j hj (p + q) (pairDerivations x y) (x + y) fun _ => rfl
  have zero_point : (point (0 : Derivation k B M)).val = 1 :=
    unitDerivationLiftsEquiv_zero (M := M) G j hj
  let x := pairedPoint (pairDerivations d 0)
  let y := pairedPoint (pairDerivations 0 e)
  let i := affineOverMap (TrivSqZeroExt.fstHom k A (M × M))
  have hxy : i ≫ (x.val * y.val) = 1 := by
    change precomposePoints G i (x.val * y.val) = 1
    rw [map_mul]
    change (i ≫ x.val) * (i ≫ y.val) = 1
    rw [x.property, y.property]
    exact (commGroupOfPoints (affineOver k A) G).mul_one _
  let z := pairedPoint.symm ⟨x.val * y.val, hxy⟩
  have hz : (pairedPoint z).val = x.val * y.val :=
    congrArg Subtype.val (pairedPoint.apply_symm_apply ⟨x.val * y.val, hxy⟩)
  let z₁ := (p.restrictScalars B).compDer z
  let z₂ := (q.restrictScalars B).compDer z
  have hz₁ : z₁ = d := by
    apply point.injective
    apply Subtype.ext
    have h := unitDerivationLiftsEquiv_natural G j hj p z z₁ (fun _ => rfl)
    change first ≫ (pairedPoint z).val = (point z₁).val at h
    rw [← h, hz]
    change precomposePoints G first (x.val * y.val) = (point d).val
    rw [map_mul]
    change (first ≫ (pairedPoint (pairDerivations d 0)).val) *
      (first ≫ (pairedPoint (pairDerivations 0 e)).val) = (point d).val
    rw [first_pair, first_pair, zero_point]
    exact (commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G).mul_one _
  have hz₂ : z₂ = e := by
    apply point.injective
    apply Subtype.ext
    have h := unitDerivationLiftsEquiv_natural G j hj q z z₂ (fun _ => rfl)
    change second ≫ (pairedPoint z).val = (point z₂).val at h
    rw [← h, hz]
    change precomposePoints G second (x.val * y.val) = (point e).val
    rw [map_mul]
    change (second ≫ (pairedPoint (pairDerivations d 0)).val) *
      (second ≫ (pairedPoint (pairDerivations 0 e)).val) = (point e).val
    rw [second_pair, second_pair, zero_point]
    exact (commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G).one_mul _
  have hp : z = pairDerivations d e := Derivation.ext fun t =>
    Prod.ext (DFunLike.congr_fun hz₁ t) (DFunLike.congr_fun hz₂ t)
  change (point (d + e)).val = (point d).val * (point e).val
  rw [← add_pair d e, ← hp, hz]
  change precomposePoints G add (x.val * y.val) = (point d).val * (point e).val
  rw [map_mul]
  change (add ≫ (pairedPoint (pairDerivations d 0)).val) *
    (add ≫ (pairedPoint (pairDerivations 0 e)).val) = (point d).val * (point e).val
  rw [add_pair, add_pair, add_zero, zero_add]

private theorem translatedDerivationLiftsEquiv_doubling
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (b : affineOver k A ⟶ G.X)
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1)
    (d : Derivation k B M) :
    (translatedDerivationLiftsEquiv G (b ≫ dbl[G.X]) j hj (d + d)).val =
      (translatedDerivationLiftsEquiv G b j hj d).val ≫ dbl[G.X] := by
  let i := affineOverMap (TrivSqZeroExt.fstHom k A M)
  let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
  have hir : i ≫ r = 𝟙 _ := Over.OverMorphism.ext (specSquareZero_restriction_section A M)
  let a := translatedDerivationLiftsEquiv G b j hj d
  let doubleLift := translatedDerivationLiftsEquiv G (b ≫ dbl[G.X]) j hj (d + d)
  let doubled : {f : affineOver k (TrivSqZeroExt A M) ⟶ G.X // i ≫ f = b ≫ dbl[G.X]} :=
    ⟨a.val ≫ dbl[G.X], by rw [← Category.assoc, a.property]⟩
  let translate := translatePointLift G i r hir (b ≫ dbl[G.X])
  have ha : translatePointLift G i r hir b a = unitDerivationLiftsEquiv G j hj d :=
    (translatePointLift G i r hir b).apply_symm_apply _
  have hn : translate doubleLift = unitDerivationLiftsEquiv G j hj (d + d) :=
    translate.apply_symm_apply _
  have h := translatePointLift_doubling G i r hir b a
  change (translate doubled).val = (translatePointLift G i r hir b a).val ≫ dbl[G.X] at h
  have he : translate doubleLift = translate doubled := by
    apply Subtype.ext
    rw [hn, h, ha, unitDerivationLiftsEquiv_add, commGroupOfPoints_square]
  exact congrArg Subtype.val (translate.injective he)

private theorem translatedDerivationLiftsEquiv_doubling_on_charts
    {C E : Type u} [CommRing C] [CommRing E] [Algebra k C] [Algebra k E]
    [Algebra C A] [Algebra E A] [IsScalarTower k C A] [IsScalarTower k E A]
    [Module C M] [Module E M] [IsScalarTower k C M] [IsScalarTower k E M]
    [IsScalarTower C A M] [IsScalarTower E A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (b : affineOver k A ⟶ G.X)
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap (IsScalarTower.toAlgHom k B A) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) (tgt : affineOver k E ⟶ G.X)
    (f : E →ₐ[k] C) (hcharts : src ≫ dbl[G.X] = affineOverMap f ≫ tgt)
    (d : Derivation k B M) (v : Derivation k C M) (w : Derivation k E M)
    (hsource : (translatedDerivationLiftsEquiv G b j hj d).val =
      affineOverMap (derivationToSquareZero (A := A) v) ≫ src)
    (hbase : ∀ x, algebraMap C A (f x) = algebraMap E A x) (hderiv : ∀ x, v (f x) = w x) :
    (translatedDerivationLiftsEquiv G (b ≫ dbl[G.X]) j hj (d + d)).val =
      affineOverMap (derivationToSquareZero (A := A) w) ≫ tgt := by
  have hcomp : (derivationToSquareZero (A := A) v).comp f = derivationToSquareZero (A := A) w :=
    AlgHom.ext fun x => TrivSqZeroExt.ext (hbase x) (hderiv x)
  rw [translatedDerivationLiftsEquiv_doubling, hsource, Category.assoc, hcharts, ← Category.assoc,
    ← affineOverMap_comp, hcomp]

/-- Translate an affine-chart derivation to the identity chart of the group scheme. -/
noncomputable def translatedAffineChartCoordinates
    {k A B C M : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra C A] [IsScalarTower k C A]
    [Module k M] [Module A M] [Module C M] [IsScalarTower k A M]
    [IsScalarTower k C M] [IsScalarTower C A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) (d : Derivation k C M) :
    letI : Module B M := Module.compHom M ((Algebra.ofId k A).comp ε).toRingHom
    Derivation k B M := by
  let e := (Algebra.ofId k A).comp ε
  letI : Algebra B A := e.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom e
  letI : Module B M := Module.compHom M e.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
  exact (translatedDerivationLiftsEquiv G (M := M) b j hj).symm (affineChartDerivationLift src d)

/-- Translation to the unit identifies derivations on an open chart with
derivations at the unit with the same source coefficients. -/
theorem translatedAffineChartCoordinates_bijective
    {k A B C M : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra C A] [IsScalarTower k C A]
    [Module k M] [Module A M] [Module C M] [IsScalarTower k A M]
    [IsScalarTower k C M] [IsScalarTower C A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) [IsOpenImmersion src.left] :
    Function.Bijective (translatedAffineChartCoordinates (M := M) G j ε hj src) := by
  let e := (Algebra.ofId k A).comp ε
  letI : Algebra B A := e.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom e
  letI : Module B M := Module.compHom M e.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let i := affineOverMap (TrivSqZeroExt.fstHom k A M)
  letI : Surjective i.left := specSquareZero_restriction_surjective A M
  let point := affineOverMap (IsScalarTower.toAlgHom k C A)
  let intoGroup := liftsThroughOpenImmersionOver i src point
  let liftDerivation := affineDerivationLiftsEquiv (k := k) (A := A) (B := C) (M := M)
  let toUnit := (translatedDerivationLiftsEquiv G (M := M) (point ≫ src) j hj).symm
  let coordinates := (liftDerivation.trans intoGroup).trans toUnit
  have hcoordinates : translatedAffineChartCoordinates (M := M) G j ε hj src = coordinates := by
    funext d
    change toUnit (affineChartDerivationLift src d) = toUnit (intoGroup (liftDerivation d))
    apply congrArg toUnit
    exact Subtype.ext rfl
  rw [hcoordinates]
  exact coordinates.bijective

#print axioms translatedAffineChartCoordinates_bijective

theorem translatedAffineChartCoordinates_doubling
    {k A B C E M : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k E] [Algebra C A] [Algebra E A]
    [IsScalarTower k C A] [IsScalarTower k E A]
    [Module k M] [Module A M] [Module C M] [Module E M]
    [IsScalarTower k A M] [IsScalarTower k C M] [IsScalarTower k E M]
    [IsScalarTower C A M] [IsScalarTower E A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) (tgt : affineOver k E ⟶ G.X)
    (f : E →ₐ[k] C) (hcharts : src ≫ dbl[G.X] = affineOverMap f ≫ tgt)
    (v : Derivation k C M) (w : Derivation k E M)
    (hbase : ∀ x, algebraMap C A (f x) = algebraMap E A x) (hderiv : ∀ x, v (f x) = w x) :
    translatedAffineChartCoordinates G j ε hj tgt w =
      translatedAffineChartCoordinates G j ε hj src v + translatedAffineChartCoordinates G j ε hj src v := by
  let e := (Algebra.ofId k A).comp ε
  letI : Algebra B A := e.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom e
  letI : Module B M := Module.compHom M e.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
  let b' := affineOverMap (IsScalarTower.toAlgHom k E A) ≫ tgt
  have hpoint : b ≫ dbl[G.X] = b' := by
    have hcomp : (IsScalarTower.toAlgHom k C A).comp f = IsScalarTower.toAlgHom k E A :=
      AlgHom.ext hbase
    change (affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src) ≫ dbl[G.X] = b'
    rw [Category.assoc, hcharts, ← Category.assoc, ← affineOverMap_comp, hcomp]
  let s := translatedDerivationLiftsEquiv G (M := M) b j hj
  let t := translatedDerivationLiftsEquiv G (M := M) b' j hj
  let d := s.symm (affineChartDerivationLift src v)
  have hs : (s d).val = affineOverMap (derivationToSquareZero (A := A) v) ≫ src :=
    congrArg Subtype.val (s.apply_symm_apply (affineChartDerivationLift src v))
  have hd := translatedDerivationLiftsEquiv_doubling_on_charts G b j hj src tgt f hcharts d v w hs hbase hderiv
  change t.symm (affineChartDerivationLift tgt w) = d + d
  apply t.injective
  rw [t.apply_symm_apply]
  apply Subtype.ext
  change affineOverMap (derivationToSquareZero (A := A) w) ≫ tgt =
    (translatedDerivationLiftsEquiv G (M := M) b' j hj (d + d)).val
  rw [← hpoint]
  exact hd.symm

private theorem translatedAffineChartCoordinates_of_comp
    {k A B C E M : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k E] [Algebra C A] [Algebra E A]
    [IsScalarTower k C A] [IsScalarTower k E A]
    [Module k M] [Module A M] [Module C M] [Module E M]
    [IsScalarTower k A M] [IsScalarTower k C M] [IsScalarTower k E M]
    [IsScalarTower C A M] [IsScalarTower E A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) (tgt : affineOver k E ⟶ G.X)
    (f : E →ₐ[k] C) (hcharts : src = affineOverMap f ≫ tgt)
    (v : Derivation k C M) (w : Derivation k E M)
    (hbase : ∀ x, algebraMap C A (f x) = algebraMap E A x) (hderiv : ∀ x, v (f x) = w x) :
    translatedAffineChartCoordinates G j ε hj src v =
      translatedAffineChartCoordinates G j ε hj tgt w := by
  let e := (Algebra.ofId k A).comp ε
  letI : Algebra B A := e.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom e
  letI : Module B M := Module.compHom M e.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
  let b' := affineOverMap (IsScalarTower.toAlgHom k E A) ≫ tgt
  have hb : b = b' := by
    have hc : (IsScalarTower.toAlgHom k C A).comp f = IsScalarTower.toAlgHom k E A := AlgHom.ext hbase
    change affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src = b'
    rw [hcharts, ← Category.assoc, ← affineOverMap_comp, hc]
  have hlift : (affineChartDerivationLift (A := A) src v).val =
      (affineChartDerivationLift (A := A) tgt w).val := by
    have hc : (derivationToSquareZero (A := A) v).comp f = derivationToSquareZero (A := A) w :=
      AlgHom.ext fun x => TrivSqZeroExt.ext (hbase x) (hderiv x)
    change affineOverMap (derivationToSquareZero (A := A) v) ≫ src =
      affineOverMap (derivationToSquareZero (A := A) w) ≫ tgt
    rw [hcharts, ← Category.assoc, ← affineOverMap_comp, hc]
  let d := translatedAffineChartCoordinates G j ε hj src v
  let d' := translatedAffineChartCoordinates G j ε hj tgt w
  have hd : (translatedDerivationLiftsEquiv G b j hj d).val = (affineChartDerivationLift src v).val :=
    congrArg Subtype.val ((translatedDerivationLiftsEquiv G b j hj).apply_symm_apply _)
  have hd' : (translatedDerivationLiftsEquiv G b' j hj d').val = (affineChartDerivationLift tgt w).val :=
    congrArg Subtype.val ((translatedDerivationLiftsEquiv G b' j hj).apply_symm_apply _)
  change d = d'
  apply (translatedDerivationLiftsEquiv G b j hj).injective
  apply Subtype.ext
  rw [hd, hlift, hb, hd']

private def splitSquareZeroMap
    {k A A' M N : Type u} [CommRing k] [CommRing A] [CommRing A']
    [AddCommGroup M] [AddCommGroup N] [Algebra k A] [Algebra k A']
    [Module k M] [Module k N] [Module A M] [Module A' N]
    [Module Aᵐᵒᵖ M] [Module A'ᵐᵒᵖ N] [IsCentralScalar A M] [IsCentralScalar A' N]
    [IsScalarTower k A M] [IsScalarTower k A' N]
    [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k A'ᵐᵒᵖ N]
    (f : A →ₐ[k] A') (l : M →ₗ[k] N) (hl : ∀ a m, l (a • m) = f a • l m) :
    TrivSqZeroExt A M →ₐ[k] TrivSqZeroExt A' N where
  toFun x := (f x.fst, l x.snd)
  map_one' := TrivSqZeroExt.ext f.map_one l.map_zero
  map_zero' := TrivSqZeroExt.ext f.map_zero l.map_zero
  map_add' x y := TrivSqZeroExt.ext (f.map_add x.fst y.fst) (l.map_add x.snd y.snd)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (f.map_mul x.fst y.fst) ?_
    change l (x.fst • y.snd + MulOpposite.op y.fst • x.snd) =
      f x.fst • l y.snd + MulOpposite.op (f y.fst) • l x.snd
    simp only [IsCentralScalar.op_smul_eq_smul, l.map_add, hl]
  commutes' r := TrivSqZeroExt.ext (f.commutes r) l.map_zero

theorem tensorMap_smul_base
    {k A A' I : Type u} [CommRing k] [CommRing A] [CommRing A'] [AddCommGroup I]
    [Algebra k A] [Algebra k A'] [Module k I] (f : A →ₐ[k] A') (a : A) (m : A ⊗[k] I) :
    TensorProduct.map f.toLinearMap LinearMap.id (a • m) =
      f a • TensorProduct.map f.toLinearMap LinearMap.id m := by
  let l := TensorProduct.map f.toLinearMap (LinearMap.id : I →ₗ[k] I)
  change l (a • m) = f a • l m
  induction m using TensorProduct.induction_on with
  | zero => rw [smul_zero, l.map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, l.map_add, hx, hy, l.map_add, smul_add]
  | tmul b i =>
    simp only [l, TensorProduct.smul_tmul', TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, smul_eq_mul, map_mul]

theorem translatedAffineChartCoordinates_natural
    {k A A' B C M N : Type u}
    [CommRing k] [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
    [AddCommGroup M] [AddCommGroup N]
    [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k C] [Algebra C A] [Algebra C A']
    [IsScalarTower k C A] [IsScalarTower k C A']
    [Module k M] [Module k N] [Module A M] [Module A' N] [Module C M] [Module C N]
    [IsScalarTower k A M] [IsScalarTower k A' N] [IsScalarTower k C M] [IsScalarTower k C N]
    [IsScalarTower C A M] [IsScalarTower C A' N]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left] (ε : B →ₐ[k] k)
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (hj' : letI := commGroupOfPoints (affineOver k A') G
      affineOverMap ((Algebra.ofId k A').comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) (d : Derivation k C M) (e : Derivation k C N)
    (f : A →ₐ[k] A') (l : M →ₗ[k] N) (hl : ∀ a m, l (a • m) = f a • l m)
    (hbase : ∀ x, f (algebraMap C A x) = algebraMap C A' x) (hderiv : ∀ x, l (d x) = e x)
    (x : B) :
    l (translatedAffineChartCoordinates G j ε hj src d x) =
      translatedAffineChartCoordinates G j ε hj' src e x := by
  let a := (Algebra.ofId k A).comp ε
  let a' := (Algebra.ofId k A').comp ε
  letI : Algebra B A := a.toRingHom.toAlgebra
  letI : Algebra B A' := a'.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom a
  letI : IsScalarTower k B A' := IsScalarTower.of_algHom a'
  letI : Module B M := Module.compHom M a.toRingHom
  letI : Module B N := Module.compHom N a'.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B A' N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : IsScalarTower k B N := IsScalarTower.to₁₂₄ k B A' N
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : Module A'ᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite A').symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsCentralScalar A' N := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  letI : IsScalarTower k A'ᵐᵒᵖ N := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
  let b' := affineOverMap (IsScalarTower.toAlgHom k C A') ≫ src
  let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
  let r' := affineOverMap (TrivSqZeroExt.inlAlgHom k A' N)
  let ψ := splitSquareZeroMap f l hl
  let g := affineOverMap ψ
  let v := translatedAffineChartCoordinates G j ε hj src d
  let w := translatedAffineChartCoordinates G j ε hj' src e
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A' N)) G
  have hb : affineOverMap f ≫ b = b' := by
    have h : f.comp (IsScalarTower.toAlgHom k C A) = IsScalarTower.toAlgHom k C A' :=
      AlgHom.ext hbase
    change affineOverMap f ≫ affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src = b'
    rw [← Category.assoc, ← affineOverMap_comp, h]
  have hr : g ≫ r = r' ≫ affineOverMap f := by
    have h : ψ.comp (TrivSqZeroExt.inlAlgHom k A M) =
        (TrivSqZeroExt.inlAlgHom k A' N).comp f :=
      AlgHom.ext fun _ => TrivSqZeroExt.ext rfl l.map_zero
    change affineOverMap ψ ≫ affineOverMap (TrivSqZeroExt.inlAlgHom k A M) =
      affineOverMap (TrivSqZeroExt.inlAlgHom k A' N) ≫ affineOverMap f
    rw [← affineOverMap_comp, ← affineOverMap_comp, h]
  have hd : (r ≫ b) * (affineOverMap (derivationToSquareZero (A := A) v) ≫ j) =
      affineOverMap (derivationToSquareZero (A := A) d) ≫ src :=
    congrArg Subtype.val ((translatedDerivationLiftsEquiv G b j hj).apply_symm_apply
      (affineChartDerivationLift src d))
  have he : (r' ≫ b') * (affineOverMap (derivationToSquareZero (A := A') w) ≫ j) =
      affineOverMap (derivationToSquareZero (A := A') e) ≫ src :=
    congrArg Subtype.val ((translatedDerivationLiftsEquiv G b' j hj').apply_symm_apply
      (affineChartDerivationLift src e))
  have hchart : g ≫ (affineOverMap (derivationToSquareZero (A := A) d) ≫ src) =
      affineOverMap (derivationToSquareZero (A := A') e) ≫ src := by
    have h : ψ.comp (derivationToSquareZero (A := A) d) = derivationToSquareZero (A := A') e :=
      AlgHom.ext fun x => TrivSqZeroExt.ext (hbase x) (hderiv x)
    change affineOverMap ψ ≫ (affineOverMap (derivationToSquareZero (A := A) d) ≫ src) = _
    rw [← Category.assoc, ← affineOverMap_comp, h]
  have hunit : g ≫ (affineOverMap (derivationToSquareZero (A := A) v) ≫ j) =
      affineOverMap (derivationToSquareZero (A := A') w) ≫ j := by
    have hg := congrArg (precomposePoints G g) hd
    rw [map_mul] at hg
    change (g ≫ (r ≫ b)) * (g ≫ (affineOverMap (derivationToSquareZero (A := A) v) ≫ j)) =
      g ≫ (affineOverMap (derivationToSquareZero (A := A) d) ≫ src) at hg
    rw [← Category.assoc g r b, hr, Category.assoc r' (affineOverMap f) b, hb, hchart] at hg
    let P := affineOver k (TrivSqZeroExt A' N) ⟶ G.X
    letI group : Group P := (commGroupOfPoints (affineOver k (TrivSqZeroExt A' N)) G).toGroup
    let a : P := r' ≫ b'
    let x : P := g ≫ (affineOverMap (derivationToSquareZero (A := A) v) ≫ j)
    let y : P := affineOverMap (derivationToSquareZero (A := A') w) ≫ j
    have h : a * x = a * y := hg.trans he.symm
    calc
      x = a⁻¹ * (a * x) := (@inv_mul_cancel_left P group a x).symm
      _ = a⁻¹ * (a * y) := congrArg (fun z : P => a⁻¹ * z) h
      _ = y := @inv_mul_cancel_left P group a y
  have hring : ψ.comp (derivationToSquareZero (A := A) v) = derivationToSquareZero (A := A') w := by
    apply (affineOverPointsEquiv (k := k) (A := TrivSqZeroExt A' N) (B := B)).injective
    change affineOverMap (ψ.comp (derivationToSquareZero (A := A) v)) =
      affineOverMap (derivationToSquareZero (A := A') w)
    apply Over.OverMorphism.ext
    apply (cancel_mono j.left).mp
    rw [affineOverMap_comp]
    exact congrArg (fun m => m.left) (Category.assoc g _ j |>.trans hunit)
  exact congrArg (fun a : TrivSqZeroExt A' N => a.snd) (DFunLike.congr_fun hring x)

/-- Restrict translated derivation coordinates through compatible maps on the
coefficient algebra and the target chart. -/
theorem translatedAffineChartCoordinates_restrict
    {k A A' B C E I : Type u} [CommRing k] [CommRing A] [CommRing A'] [CommRing B]
    [CommRing C] [CommRing E] [AddCommGroup I] [Module k I]
    [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k C] [Algebra k E]
    [Algebra C A] [Algebra E A'] [IsScalarTower k C A] [IsScalarTower k E A']
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left] (ε : B →ₐ[k] k)
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (hj' : letI := commGroupOfPoints (affineOver k A') G
      affineOverMap ((Algebra.ofId k A').comp ε) ≫ j = 1)
    (tgt : affineOver k C ⟶ G.X) (src : affineOver k E ⟶ G.X)
    (d : Derivation k C (A ⊗[k] I)) (e : Derivation k E (A' ⊗[k] I))
    (f : A →ₐ[k] A') (g : C →ₐ[k] E) (hcharts : src = affineOverMap g ≫ tgt)
    (hbase : ∀ x, f (algebraMap C A x) = algebraMap E A' (g x))
    (hderiv : ∀ x, TensorProduct.map f.toLinearMap LinearMap.id (d x) = e (g x)) (x : B) :
    TensorProduct.map f.toLinearMap LinearMap.id (translatedAffineChartCoordinates G j ε hj tgt d x) =
      translatedAffineChartCoordinates G j ε hj' src e x := by
  letI : Algebra C E := g.toRingHom.toAlgebra
  letI : IsScalarTower k C E := IsScalarTower.of_algHom g
  let g' := (IsScalarTower.toAlgHom k E A').comp g
  letI : Algebra C A' := g'.toRingHom.toAlgebra
  letI : IsScalarTower k C A' := IsScalarTower.of_algHom g'
  letI : IsScalarTower C E A' := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower C E (A' ⊗[k] I) := IsScalarTower.to₁₂₄ C E A' (A' ⊗[k] I)
  let w := e.compAlgebraMap (A := C)
  let l := TensorProduct.map f.toLinearMap (LinearMap.id : I →ₗ[k] I)
  have hc := translatedAffineChartCoordinates_of_comp (A := A') G j ε hj' src tgt g hcharts
    e w (fun _ => rfl) (fun _ => rfl)
  exact (translatedAffineChartCoordinates_natural (A := A) (A' := A') G j ε hj hj'
    tgt d w f l (tensorMap_smul_base f) hbase hderiv x).trans (DFunLike.congr_fun hc.symm x)

/-- Restrict translated derivation coordinates along the source and target
inclusions of affine pairs on the closed fibre. -/
theorem translatedAffinePairCoordinates_restrict
    {k I : Type u} [CommRing k] [AddCommGroup I] [Module k I]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (m : G.X ⟶ G.X)
    {U W W' V V' : G.X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (s : W' ≤ W) (t : V' ≤ V) (h : W ≤ m.left ⁻¹ᵁ V) (h' : W' ≤ m.left ⁻¹ᵁ V') :
    letI := sectionAlg G.X.hom U
    letI := sectionAlg G.X.hom W
    letI := sectionAlg G.X.hom W'
    letI := sectionAlg G.X.hom V
    letI := sectionAlg G.X.hom V'
    let q := pullSections m.left m.w h
    let q' := pullSections m.left m.w h'
    letI : Algebra Γ(G.X.left, V) Γ(G.X.left, W) := q.toRingHom.toAlgebra
    letI : Algebra Γ(G.X.left, V') Γ(G.X.left, W') := q'.toRingHom.toAlgebra
    letI : IsScalarTower k Γ(G.X.left, V) Γ(G.X.left, W) := IsScalarTower.of_algHom q
    letI : IsScalarTower k Γ(G.X.left, V') Γ(G.X.left, W') := IsScalarTower.of_algHom q'
    let f := Scheme.TwoAffineOpenCover.restrictAlgHom G.X.hom s
    let g := Scheme.TwoAffineOpenCover.restrictAlgHom G.X.hom t
    ∀ (ε : Γ(G.X.left, U) →ₐ[k] k)
      (hj : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver G.X hU = 1)
      (d : Derivation k Γ(G.X.left, V) (Γ(G.X.left, W) ⊗[k] I))
      (e : Derivation k Γ(G.X.left, V') (Γ(G.X.left, W') ⊗[k] I)),
      (∀ a, TensorProduct.map f.toLinearMap LinearMap.id (d a) = e (g a)) →
      ∀ x, TensorProduct.map f.toLinearMap LinearMap.id
          (translatedAffineChartCoordinates G (affineOpenOver G.X hU) ε (hj Γ(G.X.left, W))
            (affineOpenOver G.X hV) d x) =
        translatedAffineChartCoordinates G (affineOpenOver G.X hU) ε (hj Γ(G.X.left, W'))
          (affineOpenOver G.X hV') e x := by
  dsimp only
  letI := sectionAlg G.X.hom U
  letI := sectionAlg G.X.hom W
  letI := sectionAlg G.X.hom W'
  letI := sectionAlg G.X.hom V
  letI := sectionAlg G.X.hom V'
  let q := pullSections m.left m.w h
  let q' := pullSections m.left m.w h'
  letI : Algebra Γ(G.X.left, V) Γ(G.X.left, W) := q.toRingHom.toAlgebra
  letI : Algebra Γ(G.X.left, V') Γ(G.X.left, W') := q'.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(G.X.left, V) Γ(G.X.left, W) := IsScalarTower.of_algHom q
  letI : IsScalarTower k Γ(G.X.left, V') Γ(G.X.left, W') := IsScalarTower.of_algHom q'
  intro ε hj d e hd x
  let f := Scheme.TwoAffineOpenCover.restrictAlgHom G.X.hom s
  let g := Scheme.TwoAffineOpenCover.restrictAlgHom G.X.hom t
  have hbase (a : Γ(G.X.left, V)) : f (q a) = q' (g a) :=
    congrArg (fun z => z.hom a) (AbelianDeformClosedFibreProofs.appLE_restrict m.left s t h h')
  exact translatedAffineChartCoordinates_restrict (A := Γ(G.X.left, W)) (A' := Γ(G.X.left, W'))
    G (affineOpenOver G.X hU) ε (hj Γ(G.X.left, W)) (hj Γ(G.X.left, W'))
    (affineOpenOver G.X hV) (affineOpenOver G.X hV') d e f g
    (affineOpenOver_restrict G.X hV hV' t) hbase hd x

theorem translatedAffineChartCoordinates_add
    {k A B C M : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra C A] [IsScalarTower k C A]
    [Module k M] [Module A M] [Module C M] [IsScalarTower k A M]
    [IsScalarTower k C M] [IsScalarTower C A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left] (ε : B →ₐ[k] k)
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) (d e : Derivation k C M) (x : B) :
    translatedAffineChartCoordinates (A := A) G j ε hj src (d + e) x =
      translatedAffineChartCoordinates (A := A) G j ε hj src d x +
        translatedAffineChartCoordinates (A := A) G j ε hj src e x := by
  let p := LinearMap.fst A M M
  let q := LinearMap.snd A M M
  let t := pairDerivations d e
  let v := translatedAffineChartCoordinates (A := A) G j ε hj src t x
  have hprojection (l : M × M →ₗ[A] M) (w : Derivation k C M) (hw : ∀ y, l (t y) = w y) :
      l v = translatedAffineChartCoordinates (A := A) G j ε hj src w x :=
    translatedAffineChartCoordinates_natural (A := A) (A' := A) G j ε hj hj src t w
      (AlgHom.id k A) (l.restrictScalars k) (fun a m => l.map_smul a m) (fun _ => rfl) hw x
  calc
    translatedAffineChartCoordinates (A := A) G j ε hj src (d + e) x = (p + q) v :=
      (hprojection (p + q) (d + e) (fun _ => rfl)).symm
    _ = p v + q v := rfl
    _ = _ := congrArg₂ (· + ·) (hprojection p d (fun _ => rfl)) (hprojection q e (fun _ => rfl))

#print axioms unitDerivationLiftsEquiv_zero
#print axioms unitDerivationLiftsEquiv_natural
#print axioms pairDerivations
#print axioms unitDerivationLiftsEquiv_add
#print axioms translatedDerivationLiftsEquiv_doubling
#print axioms translatedDerivationLiftsEquiv_doubling_on_charts
#print axioms translatedAffineChartCoordinates
#print axioms translatedAffineChartCoordinates_doubling
#print axioms translatedAffineChartCoordinates_of_comp
#print axioms splitSquareZeroMap
#print axioms tensorMap_smul_base
#print axioms translatedAffineChartCoordinates_natural
#print axioms translatedAffineChartCoordinates_restrict
#print axioms translatedAffinePairCoordinates_restrict
#print axioms translatedAffineChartCoordinates_add

end UnitDerivationLifts

#print axioms commGroupOfPoints
#print axioms commGroupOfPoints_mul
#print axioms commGroupOfPoints_square
#print axioms precomposePoints
#print axioms translateGroupFibre
#print axioms translateGroupFibre_doubling
#print axioms translatePointLift
#print axioms translatePointLift_doubling
#print axioms specMap_surjective_of_squareZero_kernel
#print axioms specSquareZero_restriction_surjective
#print axioms specSquareZero_restriction_section
#print axioms liftsThroughOpenImmersion
#print axioms affineOver
#print axioms affineOverMap
#print axioms affineOverMap_comp
#print axioms affineOverPointsEquiv
#print axioms affineDerivationLiftsEquiv
#print axioms liftsThroughOpenImmersionOver
#print axioms unitDerivationLiftsEquiv
#print axioms translatedDerivationLiftsEquiv
#print axioms derivationToSquareZero
#print axioms squareZeroLiftDerivationEquiv

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs
