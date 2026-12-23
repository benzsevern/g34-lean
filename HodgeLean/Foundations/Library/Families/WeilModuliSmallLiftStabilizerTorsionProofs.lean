module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import all HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftDeligneTorsion
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
meta import Batteries.Tactic.OpenPrivate

/-! # Proof targets for relative stabilizer torsion -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CerednikDrinfeld.QM GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsion

open private pullbackIsoOfComp locallyIsoOver_transport
  from HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank

section Translation

variable {B : Type} [CommRing B] {A T : Scheme.{0}}
  {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
  (t : T ⟶ Spec (CommRingCat.of B))

private noncomputable def translation (x : SchemeHomOver t f) :
    pullback f t ⟶ pullback f t :=
  pullback.lift (L.mulRight t x) (pullback.snd f t) (L.mulRight_over t x)

private theorem translation_snd (x : SchemeHomOver t f) :
    translation L t x ≫ pullback.snd f t = pullback.snd f t :=
  pullback.lift_snd _ _ _

private theorem translation_mulRight (x y : SchemeHomOver t f) :
    translation L t x ≫ L.mulRight t y = L.mulRight t (L.mul t x y) := by
  let q := pullback.snd f t
  let a := translation L t x
  have hq : a ≫ q = q := translation_snd L t x
  have ht : a ≫ q ≫ t = q ≫ t := by rw [← Category.assoc, hq]
  have hfst : schemeHomOverComp a ht (L.fstPoint t) =
      L.mul (q ≫ t) (L.fstPoint t) (L.sndPoint t x) :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hsnd : schemeHomOverComp a ht (L.sndPoint t y) = L.sndPoint t y := by
    apply Subtype.ext
    change a ≫ q ≫ y.1 = q ≫ y.1
    rw [← Category.assoc, hq]
  have hmul : L.sndPoint t (L.mul t x y) =
      L.mul (q ≫ t) (L.sndPoint t x) (L.sndPoint t y) :=
    L.mul_natural t (q ≫ t) q rfl x y
  change (schemeHomOverComp a ht (L.mul (q ≫ t) (L.fstPoint t) (L.sndPoint t y))).1 =
    (L.mul (q ≫ t) (L.fstPoint t) (L.sndPoint t (L.mul t x y))).1
  rw [L.mul_natural, hfst, hsnd, hmul, L.mul_assoc]

private theorem translate_stabilizer (M : A.Modules) {x y : SchemeHomOver t f}
    (hy : L.IsInStabilizer M t y) :
    Scheme.Modules.LocallyIsoOver (pullback.snd f t)
      ((Scheme.Modules.pullback (L.mulRight t (L.mul t x y))).obj M)
      ((Scheme.Modules.pullback (L.mulRight t x)).obj M) :=
  locallyIsoOver_transport (translation L t x) (translation_snd L t x)
    (pullbackIsoOfComp _ _ _ (translation_mulRight L t x y) M)
    (pullbackIsoOfComp _ _ _ (pullback.lift_fst _ _ _) M) hy

end Translation

public theorem exists_relativeGroupLaw_of_polarisation_stabilizer_aux {g d n : ℕ} {B : Type}
    [CommRing B] (X : PolarisedAbelianScheme g d n B) {K : Scheme.{0}}
    (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    ∃ G : RelativeGroupLaw B (i ≫ X.f), G.IsCommutative ∧
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
        (x y : SchemeHomOver t (i ≫ X.f)),
        (G.mul t x y).1 ≫ i = (X.L.mul t
          ⟨x.1 ≫ i, (Category.assoc _ _ _).trans x.2⟩
          ⟨y.1 ≫ i, (Category.assoc _ _ _).trans y.2⟩).1) ∧
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)), (G.one t).1 ≫ i = (X.L.one t).1) := by
  classical
  letI : IsClosedImmersion i := hi
  let incl {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)}
      (x : SchemeHomOver t (i ≫ X.f)) : SchemeHomOver t X.f :=
    ⟨x.1 ≫ i, (Category.assoc _ _ _).trans x.2⟩
  have hinj {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)} :
      Function.Injective (incl (t := t)) := fun _ _ h =>
    Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h))
  have hmem {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)}
      (x : SchemeHomOver t (i ≫ X.f)) : X.L.IsInStabilizer X.pol t (incl x) :=
    (hrep t (incl x)).mp ⟨x.1, rfl⟩
  let lift {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)}
      (x : SchemeHomOver t X.f) (hx : X.L.IsInStabilizer X.pol t x) :
      SchemeHomOver t (i ≫ X.f) :=
    ⟨((hrep t x).mpr hx).choose, by
      rw [← Category.assoc, ((hrep t x).mpr hx).choose_spec, x.2]⟩
  have incl_lift {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)}
      (x : SchemeHomOver t X.f) (hx : X.L.IsInStabilizer X.pol t x) :
      incl (lift x hx) = x :=
    Subtype.ext ((hrep t x).mpr hx).choose_spec
  have hmul_mem {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x y : SchemeHomOver t (i ≫ X.f)) :
      X.L.IsInStabilizer X.pol t (X.L.mul t (incl x) (incl y)) :=
    (translate_stabilizer X.L t X.pol (hmem y)).trans (hmem x)
  have hinv_mem {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t (i ≫ X.f)) : X.L.IsInStabilizer X.pol t (X.L.inv t (incl x)) := by
    have h := translate_stabilizer X.L t X.pol (x := X.L.inv t (incl x)) (hmem x)
    rw [X.L.inv_mul_cancel, X.L.mulRight_one] at h
    exact h.symm
  let mul {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x y : SchemeHomOver t (i ≫ X.f)) : SchemeHomOver t (i ≫ X.f) :=
    lift (X.L.mul t (incl x) (incl y)) (hmul_mem t x y)
  let one {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) :
      SchemeHomOver t (i ≫ X.f) :=
    lift (X.L.one t) (X.L.isInStabilizer_one X.pol t)
  let inv {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t (i ≫ X.f)) : SchemeHomOver t (i ≫ X.f) :=
    lift (X.L.inv t (incl x)) (hinv_mem t x)
  have hmul {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x y : SchemeHomOver t (i ≫ X.f)) :
      incl (mul t x y) = X.L.mul t (incl x) (incl y) := incl_lift _ (hmul_mem t x y)
  have hone {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) :
      incl (one t) = X.L.one t := incl_lift _ (X.L.isInStabilizer_one X.pol t)
  have hinv {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t (i ≫ X.f)) : incl (inv t x) = X.L.inv t (incl x) :=
    incl_lift _ (hinv_mem t x)
  have hcomp {T T' : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of B)}
      {t' : T' ⟶ Spec (CommRingCat.of B)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
      (x : SchemeHomOver t (i ≫ X.f)) :
      incl (schemeHomOverComp ψ hψ x) = schemeHomOverComp ψ hψ (incl x) :=
    Subtype.ext (Category.assoc _ _ _)
  let G : RelativeGroupLaw B (i ≫ X.f) := {
    mul := mul
    one := one
    inv := inv
    mul_assoc := fun t x y z => hinj (by simp only [hmul, X.L.mul_assoc])
    one_mul := fun t x => hinj (by simp only [hmul, hone, X.L.one_mul])
    mul_one := fun t x => hinj (by simp only [hmul, hone, X.L.mul_one])
    inv_mul_cancel := fun t x => hinj (by simp only [hmul, hinv, hone, X.L.inv_mul_cancel])
    mul_natural := fun t t' ψ hψ x y => hinj (by
      simp only [hcomp, hmul, X.L.mul_natural t t' ψ hψ]) }
  refine ⟨G, fun t x y => hinj ?_, fun t x y => congrArg Subtype.val (hmul t x y),
    fun t => congrArg Subtype.val (hone t)⟩
  change incl (mul t x y) = incl (mul t y x)
  rw [hmul, hmul]
  exact X.comm t (incl x) (incl y)

#print axioms translation
#print axioms translation_snd
#print axioms translation_mulRight
#print axioms translate_stabilizer
#print axioms exists_relativeGroupLaw_of_polarisation_stabilizer_aux

public theorem nsmulPt_eq_one_of_finite_flat_rank_aux {B : Type u}
    [CommRing B] [IsNoetherianRing B] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)}
    (G : RelativeGroupLaw B f) (hcomm : G.IsCommutative) (hfinite : IsFinite f) (hflat : Flat f)
    (m : ℕ) (hrank : ∀ s, f.finrank s = m) (t : T ⟶ Spec (CommRingCat.of B))
    (x : SchemeHomOver t f) : nsmulPt G t m x = G.one t := by
  letI : IsFinite f := hfinite
  letI : Flat f := hflat
  refine WeilModuliSmallLiftDeligneTorsion.nsmulPt_eq_one_of_local_sections m ?_ G hcomm hrank t x
  intro R _ _ K g L hL hfin hfl hrg y
  let v : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) := 𝟙 _
  letI : GrpObj (Over.mk g) := L.grpObjOverMk
  letI : IsFinite g := hfin
  letI : Flat g := hfl
  let a : Over.mk v ⟶ Over.mk g := schemeHomOverToOverHom y
  have ha : a ^ m = 1 :=
    WeilModuliSmallLiftDeligneTorsion.pow_eq_one_of_finite_flat_local_sections L hL m hrg a
  have heval (n : ℕ) : overHomToSchemeHomOver (a ^ n) = nsmulPt L v n y := by
    induction n with
    | zero => simpa only [pow_zero, nsmulPt] using L.overHomToSchemeHomOver_one v
    | succ n ih =>
      rw [pow_succ, L.overHomToSchemeHomOver_mul, ih, nsmulPt]
      exact congrArg (L.mul v (nsmulPt L v n y))
        (overHomToSchemeHomOver_schemeHomOverToOverHom y)
  have hm := heval m
  rw [ha, L.overHomToSchemeHomOver_one] at hm
  exact hm.symm

#print axioms nsmulPt_eq_one_of_finite_flat_rank_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsion
