module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! # The represented translation stabilizer is a subgroup object

A monomorphism into a group object whose points on every test object form a subgroup
carries the group-object structure for which it is a homomorphism (Yoneda). The
translation stabilizer of a module under a relative group law is closed under the group
law on points: translation by a product is the composite of the two translations, and
local isomorphism over the base survives pullback along a map over the base. Together
these give the group object on a closed subscheme representing the stabilizer.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory GoodReductionJacobian NeronModelInfra MonObj

namespace HodgeLean.Foundations.Library.AlgebraicGeometry.StabilizerGrpObj

universe u v w

/-! ### Subgroup objects through points -/

section Generic

variable {C : Type w} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A monomorphism into a group object whose points form a subgroup on every test object
carries a group-object structure for which it is a homomorphism. -/
theorem exists_grpObj_isMonHom_of_mono {Y Z : C} [GrpObj Y] (m : Z ⟶ Y) [Mono m]
    (hone : ∀ T : C, ∃ g : T ⟶ Z, g ≫ m = 1)
    (hmul : ∀ (T : C) (a b : T ⟶ Z), ∃ g : T ⟶ Z, g ≫ m = (a ≫ m) * (b ≫ m))
    (hinv : ∀ (T : C) (a : T ⟶ Z), ∃ g : T ⟶ Z, g ≫ m = (a ≫ m)⁻¹) :
    ∃ _ : GrpObj Z, IsMonHom m := by
  classical
  let S : (T : C) → Subgroup (T ⟶ Y) := fun T =>
    { carrier := {f | ∃ g : T ⟶ Z, g ≫ m = f}
      one_mem' := hone T
      mul_mem' := by
        rintro a b ⟨g, rfl⟩ ⟨h, rfl⟩
        exact hmul T g h
      inv_mem' := by
        rintro a ⟨g, rfl⟩
        exact hinv T g }
  have hcomp : ∀ {T T' : C} (φ : T' ⟶ T) {f : T ⟶ Y}, f ∈ S T → φ ≫ f ∈ S T' := by
    rintro T T' φ f ⟨g, rfl⟩
    exact ⟨φ ≫ g, Category.assoc _ _ _⟩
  let F : Cᵒᵖ ⥤ GrpCat.{v} :=
    { obj := fun T => GrpCat.of (S T.unop)
      map := fun {T T'} φ => GrpCat.ofHom
        { toFun := fun f => ⟨φ.unop ≫ f.1, hcomp φ.unop f.2⟩
          map_one' := Subtype.ext (MonObj.comp_one φ.unop)
          map_mul' := fun a b => Subtype.ext (MonObj.comp_mul φ.unop a.1 b.1) }
      map_id := fun T => by
        ext f
        exact Category.id_comp f.1
      map_comp := fun φ ψ => by
        ext f
        exact Category.assoc _ _ _ }
  let α : (F ⋙ forget GrpCat).RepresentableBy Z :=
    { homEquiv := fun {T} =>
        { toFun := fun g => (⟨g ≫ m, g, rfl⟩ : S T)
          invFun := fun f => (show ∃ g : T ⟶ Z, g ≫ m = f.1 from f.2).choose
          left_inv := fun g => (cancel_mono m).1
            (show ∃ g' : T ⟶ Z, g' ≫ m = g ≫ m from ⟨g, rfl⟩).choose_spec
          right_inv := fun f => Subtype.ext
            (show ∃ g : T ⟶ Z, g ≫ m = f.1 from f.2).choose_spec }
      homEquiv_comp := fun φ g => Subtype.ext (Category.assoc _ _ _) }
  letI : GrpObj Z := GrpObj.ofRepresentableBy Z F α
  have hhom : ∀ (T : C) (a b : T ⟶ Z), (a * b) ≫ m = (a ≫ m) * (b ≫ m) := fun T a b =>
    congrArg Subtype.val
      (((yonedaGrpObjIsoOfRepresentableBy Z F α).hom.app (Opposite.op T)).hom.map_mul a b)
  have hone' : ∀ T : C, (1 : T ⟶ Z) ≫ m = 1 := fun T =>
    congrArg Subtype.val
      (((yonedaGrpObjIsoOfRepresentableBy Z F α).hom.app (Opposite.op T)).hom.map_one)
  refine ⟨inferInstance, ⟨?_, ?_⟩⟩
  · rw [MonObj.one_eq_one (M := Z), MonObj.one_eq_one (M := Y)]
    exact hone' _
  · rw [MonObj.mul_eq_mul (M := Z), hhom, Hom.mul_def, lift_fst_comp_snd_comp]

/-- A monoid object with a monomorphic homomorphism into a commutative monoid object is
commutative. -/
theorem isCommMonObj_of_mono [BraidedCategory C] {Y Z : C} [MonObj Y] [MonObj Z]
    [IsCommMonObj Y] (m : Z ⟶ Y) [Mono m] [IsMonHom m] : IsCommMonObj Z := by
  rw [isCommMonObj_iff_isMulCommutative]
  intro T
  refine ⟨⟨fun a b => (cancel_mono m).1 ?_⟩⟩
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact ((isCommMonObj_iff_isMulCommutative Y).1 inferInstance T).is_comm.comm _ _

end Generic

/-! ### Closure of the translation stabilizer -/

/-- Local isomorphism over the base survives pullback along a map over the base. -/
theorem locallyIsoOver_pullback {P P' T : Scheme.{u}} {q : P ⟶ T} {q' : P' ⟶ T}
    (g : P' ⟶ P) (hg : g ≫ q = q') {M M' : P.Modules}
    (h : Scheme.Modules.LocallyIsoOver q M M') :
    Scheme.Modules.LocallyIsoOver q' ((Scheme.Modules.pullback g).obj M)
      ((Scheme.Modules.pullback g).obj M') := by
  subst hg
  intro τ
  obtain ⟨U, hτ, ⟨e⟩⟩ := h τ
  refine ⟨U, hτ, ⟨?_⟩⟩
  let gU := g.resLE (q ⁻¹ᵁ U) ((g ≫ q) ⁻¹ᵁ U) (fun _ hx => hx)
  have hgU : gU ≫ (q ⁻¹ᵁ U).ι = ((g ≫ q) ⁻¹ᵁ U).ι ≫ g := Scheme.Hom.resLE_comp_ι _ _
  exact (Scheme.Modules.pullbackComp ((g ≫ q) ⁻¹ᵁ U).ι g).app M ≪≫
    (Scheme.Modules.pullbackCongr hgU.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp gU (q ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback gU).mapIso e ≪≫
    (Scheme.Modules.pullbackComp gU (q ⁻¹ᵁ U).ι).app M' ≪≫
    (Scheme.Modules.pullbackCongr hgU).app M' ≪≫
    ((Scheme.Modules.pullbackComp ((g ≫ q) ⁻¹ᵁ U).ι g).app M').symm

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Right translation by a point, as an endomorphism of the base change to the test
scheme. -/
def translateBase (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) : pullback f t ⟶ pullback f t :=
  pullback.lift (G.mulRight t x) (pullback.snd f t) (G.mulRight_over t x)

theorem translateBase_fst (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    translateBase G t x ≫ pullback.fst f t = G.mulRight t x :=
  pullback.lift_fst _ _ _

theorem translateBase_snd (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    translateBase G t x ≫ pullback.snd f t = pullback.snd f t :=
  pullback.lift_snd _ _ _

/-- Translation by a product is the composite of the two translations. -/
theorem mulRight_mul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f) :
    G.mulRight t (G.mul t x y) = translateBase G t x ≫ G.mulRight t y := by
  have hsnd : G.sndPoint t (G.mul t x y) =
      G.mul (pullback.snd f t ≫ t) (G.sndPoint t x) (G.sndPoint t y) :=
    G.mul_natural t (pullback.snd f t ≫ t) (pullback.snd f t) rfl x y
  have hτ : translateBase G t x ≫ (pullback.snd f t ≫ t) = pullback.snd f t ≫ t := by
    rw [← Category.assoc, translateBase_snd]
  have hnat := G.mul_natural (pullback.snd f t ≫ t) (pullback.snd f t ≫ t)
    (translateBase G t x) hτ (G.fstPoint t) (G.sndPoint t y)
  have hfst : GoodReductionJacobian.schemeHomOverComp (translateBase G t x) hτ (G.fstPoint t) =
      G.mul (pullback.snd f t ≫ t) (G.fstPoint t) (G.sndPoint t x) := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.fstPoint_coe,
      translateBase_fst]
    rfl
  have hsndy : GoodReductionJacobian.schemeHomOverComp (translateBase G t x) hτ
      (G.sndPoint t y) = G.sndPoint t y := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.sndPoint_coe,
      ← Category.assoc, translateBase_snd]
  rw [hfst, hsndy] at hnat
  unfold RelativeGroupLaw.mulRight
  rw [hsnd, ← G.mul_assoc]
  exact (congrArg Subtype.val hnat).symm

/-- The translation stabilizer is closed under products. -/
theorem isInStabilizer_mul (G : RelativeGroupLaw R f) (𝓛 : A.Modules) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) {x y : SchemeHomOver t f}
    (hx : G.IsInStabilizer 𝓛 t x) (hy : G.IsInStabilizer 𝓛 t y) :
    G.IsInStabilizer 𝓛 t (G.mul t x y) := by
  unfold RelativeGroupLaw.IsInStabilizer at *
  rw [mulRight_mul]
  have h1 := locallyIsoOver_pullback (translateBase G t x) (translateBase_snd G t x) hy
  refine (Scheme.Modules.LocallyIsoOver.of_iso _
    ((Scheme.Modules.pullbackComp (translateBase G t x) (G.mulRight t y)).app 𝓛).symm).trans
    (h1.trans ?_)
  exact (Scheme.Modules.LocallyIsoOver.of_iso _
    ((Scheme.Modules.pullbackComp (translateBase G t x) (pullback.fst f t)).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (translateBase_fst G t x)).app 𝓛)).trans hx

/-- The translation stabilizer is closed under inverses. -/
theorem isInStabilizer_inv (G : RelativeGroupLaw R f) (𝓛 : A.Modules) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) {x : SchemeHomOver t f}
    (hx : G.IsInStabilizer 𝓛 t x) : G.IsInStabilizer 𝓛 t (G.inv t x) := by
  unfold RelativeGroupLaw.IsInStabilizer at *
  have hkey : translateBase G t (G.inv t x) ≫ G.mulRight t x = pullback.fst f t := by
    rw [← mulRight_mul, G.inv_mul_cancel, RelativeGroupLaw.mulRight_one]
  have h1 := locallyIsoOver_pullback (translateBase G t (G.inv t x))
    (translateBase_snd G t (G.inv t x)) hx
  refine Scheme.Modules.LocallyIsoOver.symm ?_
  refine (Scheme.Modules.LocallyIsoOver.of_iso _
    ((Scheme.Modules.pullbackCongr hkey.symm).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp (translateBase G t (G.inv t x))
        (G.mulRight t x)).app 𝓛).symm)).trans (h1.trans ?_)
  exact Scheme.Modules.LocallyIsoOver.of_iso _
    ((Scheme.Modules.pullbackComp (translateBase G t (G.inv t x)) (pullback.fst f t)).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (translateBase_fst G t (G.inv t x))).app 𝓛)

/-! ### The group object on a represented stabilizer -/

/-- A closed subscheme representing the translation stabilizer of a module carries the
commutative group structure over the base field for which the inclusion is a
homomorphism of group objects. -/
theorem exists_grpObj_of_isInStabilizer_iff {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative) (L : X.left.Modules) {S : Scheme.{u}} (i : S ⟶ X.left)
    [Mono i]
    (hrep : ∀ (T : Scheme.{u}) (p : T ⟶ Spec (CommRingCat.of k))
      (x : SchemeHomOver p X.hom), G.IsInStabilizer L p x ↔ ∃ lift : T ⟶ S, lift ≫ i = x.1) :
    letI := G.grpObjOverMk
    ∃ _ : GrpObj (Over.mk (i ≫ X.hom)), IsCommMonObj (Over.mk (i ≫ X.hom)) ∧
      IsMonHom (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ Over.mk X.hom) := by
  letI := G.grpObjOverMk
  set m : Over.mk (i ≫ X.hom) ⟶ Over.mk X.hom := Over.homMk i with hm
  haveI : Mono m := Over.mono_of_mono_left m
  have hchar : ∀ (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ Over.mk X.hom),
      (∃ g : T ⟶ Over.mk (i ≫ X.hom), g ≫ m = a) ↔
        G.IsInStabilizer L T.hom (overHomEquivSchemeHomOver T X.hom a) := by
    intro T a
    rw [hrep, overHomEquivSchemeHomOver_apply_coe]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.left, rfl⟩
    · rintro ⟨lift, hlift⟩
      refine ⟨Over.homMk lift ?_, ?_⟩
      · change lift ≫ i ≫ X.hom = T.hom
        rw [← Category.assoc, hlift]
        exact Over.w a
      · ext1
        exact hlift
  obtain ⟨inst, hmon⟩ := exists_grpObj_isMonHom_of_mono m
    (fun T => (hchar T 1).2 (by
      rw [G.overHomEquivSchemeHomOver_one]
      exact G.isInStabilizer_one L T.hom))
    (fun T a b => (hchar T _).2 (by
      rw [G.overHomEquivSchemeHomOver_mul]
      exact isInStabilizer_mul G L T.hom ((hchar T _).1 ⟨a, rfl⟩) ((hchar T _).1 ⟨b, rfl⟩)))
    (fun T a => (hchar T _).2 (by
      rw [G.overHomEquivSchemeHomOver_inv]
      exact isInStabilizer_inv G L T.hom ((hchar T _).1 ⟨a, rfl⟩)))
  haveI : IsCommMonObj (Over.mk X.hom) :=
    G.isCommMonObj_grpObjOverMk_iff_mul_comm.2 fun t x y => hcomm t x y
  exact ⟨inst, isCommMonObj_of_mono m, hmon⟩

end HodgeLean.Foundations.Library.AlgebraicGeometry.StabilizerGrpObj
