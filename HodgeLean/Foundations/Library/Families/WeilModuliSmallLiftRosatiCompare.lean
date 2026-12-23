module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructureDefs
import HodgeLean.Foundations.Library.Families.WeilModuliU2LRosatiSteps
import HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs
import HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open MonoidalCategory NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiCompare

open WeilModuliSmallLiftStructure

private def actOnRight {A B : Scheme.{0}} (f : A ⟶ B) (a : A ⟶ A) (ha : a ≫ f = f) :
    pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.fst f f) (pullback.snd f f ≫ a)
    (by rw [Category.assoc, ha]; exact pullback.condition)

private def actOnLeft {A B : Scheme.{0}} (f : A ⟶ B) (a : A ⟶ A) (ha : a ≫ f = f) :
    pullback f f ⟶ pullback f f :=
  pullback.lift (pullback.fst f f ≫ a) (pullback.snd f f)
    (by rw [Category.assoc, ha]; exact pullback.condition)

private def pullbackThrough {A B C : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (e : f ≫ g = h) (M : C.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback h).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr e).app M

private theorem comp_addMor {S : Type} [CommRing S] {A T : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) {t : T ⟶ Spec (CommRingCat.of S)}
    (k : T ⟶ pullback f f) (P Q : SchemeHomOver t f)
    (hP : k ≫ pullback.fst f f = P.1) (hQ : k ≫ pullback.snd f f = Q.1) :
    k ≫ Polarisation.addMor f L = (L.mul t P Q).1 := by
  have ht : k ≫ (pullback.fst f f ≫ f) = t := by rw [← Category.assoc, hP, P.2]
  let p : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.fst f f, rfl⟩
  let q : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.snd f f, pullback.condition.symm⟩
  have hp : GoodReductionJacobian.schemeHomOverComp k ht p = P := Subtype.ext hP
  have hq : GoodReductionJacobian.schemeHomOverComp k ht q = Q := Subtype.ext hQ
  have h := L.mul_natural _ _ k ht p q
  rw [hp, hq] at h
  exact congrArg Subtype.val h

private def mumfordPullbackIso {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) (M : A.Modules)
    {k : A ⟶ pullback f f} {v p q : A ⟶ A}
    (hv : k ≫ Polarisation.addMor f L = v)
    (hp : k ≫ pullback.fst f f = p) (hq : k ≫ pullback.snd f f = q) :
    (Scheme.Modules.pullback k).obj (Polarisation.mumfordBundle f L M) ≅
      (Scheme.Modules.pullback v).obj M ⊗
        ((Scheme.Modules.pullback p).obj M.dual ⊗ (Scheme.Modules.pullback q).obj M.dual) :=
  Scheme.Modules.pullbackTensorObjIso k _ _ ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso k _ _) ≪≫
    (pullbackThrough hv M ⊗ᵢ (pullbackThrough hp M.dual ⊗ᵢ pullbackThrough hq M.dual))

private def cancelPulledBackDual {A : Scheme.{0}} (v : A ⟶ A) {M : A.Modules}
    (e : M ⊗ M.dual ≅ 𝟙_ A.Modules) :
    (Scheme.Modules.pullback v).obj M ⊗ (Scheme.Modules.pullback v).obj M.dual ≅ 𝟙_ A.Modules :=
  (Scheme.Modules.pullbackTensorObjIso v M M.dual).symm ≪≫
    (Scheme.Modules.pullback v).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso v

private theorem mumfordAlongLeftAxis {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) {M : A.Modules}
    (hM : M.IsInvertible) (k : A ⟶ pullback f f) (v : SchemeHomOver f f)
    (hv : k ≫ pullback.fst f f = v.1)
    (he : k ≫ pullback.snd f f = f ≫ (L.one (𝟙 _)).1) :
    Nonempty ((Scheme.Modules.pullback k).obj (Polarisation.mumfordBundle f L M) ≅
      (Scheme.Modules.pullback (f ≫ (L.one (𝟙 _)).1)).obj M.dual) := by
  have hone : f ≫ (L.one (𝟙 _)).1 = (L.one f).1 :=
    congrArg Subtype.val (L.one_natural (𝟙 _) f f (Category.comp_id f))
  have hadd := (comp_addMor L k v (L.one f) hv (he.trans hone)).trans
    (congrArg Subtype.val (L.mul_one f v))
  obtain ⟨ev⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).2
  exact ⟨mumfordPullbackIso L M hadd hv he ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (cancelPulledBackDual v.1 ev) _ ≪≫ λ_ _⟩

private theorem mumfordAlongRightAxis {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) {M : A.Modules}
    (hM : M.IsInvertible) (k : A ⟶ pullback f f) (v : SchemeHomOver f f)
    (he : k ≫ pullback.fst f f = f ≫ (L.one (𝟙 _)).1)
    (hv : k ≫ pullback.snd f f = v.1) :
    Nonempty ((Scheme.Modules.pullback k).obj (Polarisation.mumfordBundle f L M) ≅
      (Scheme.Modules.pullback (f ≫ (L.one (𝟙 _)).1)).obj M.dual) := by
  have hone : f ≫ (L.one (𝟙 _)).1 = (L.one f).1 :=
    congrArg Subtype.val (L.one_natural (𝟙 _) f f (Category.comp_id f))
  have hadd := (comp_addMor L k (L.one f) v (he.trans hone) hv).trans
    (congrArg Subtype.val (L.one_mul f v))
  obtain ⟨ev⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).2
  exact ⟨mumfordPullbackIso L M hadd he hv ≪≫ whiskerLeftIso _ (BraidedCategory.braiding _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (cancelPulledBackDual v.1 ev) _ ≪≫ λ_ _⟩

/-- The Rosati lines are invertible and have isomorphic restrictions along both identity axes.
Source: G34 v1.5, §2, Def. 2.1 (`def:weiltype`, the Rosati identity), in the bundle form of
FLT at 6e837e75, `Polarisation.mumfordBundle` and
`Polarisation.nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap` (checked against source). -/
theorem rosatiLinePair_on_identity_axes {O S : Type} [CommRing O] [CommRing S]
    {g d n : ℕ} (star : O → O) (Y : PolarisedAbelianScheme g d n S)
    (i : WeilModuli.WeilAction O Y.f Y.L) (x : O) :
    let e := Y.L.one (𝟙 (Spec (CommRingCat.of S)))
    let M := (rosatiLinePair star Y i x).1
    let N := (rosatiLinePair star Y i x).2
    M.IsInvertible ∧ N.IsInvertible ∧
      LineIsoLocally Y.f ((Scheme.Modules.pullback (identityLeftAxis Y.f e.1 e.2)).obj M)
        ((Scheme.Modules.pullback (identityLeftAxis Y.f e.1 e.2)).obj N) ∧
      LineIsoLocally Y.f ((Scheme.Modules.pullback (identityRightAxis Y.f e.1 e.2)).obj M)
        ((Scheme.Modules.pullback (identityRightAxis Y.f e.1 e.2)).obj N) := by
  let e := Y.L.one (𝟙 (Spec (CommRingCat.of S)))
  let l := identityLeftAxis Y.f e.1 e.2
  let r := identityRightAxis Y.f e.1 e.2
  let u := actOnRight Y.f (i.act x) (i.act_over x)
  let v := actOnLeft Y.f (i.act (star x)) (i.act_over (star x))
  let D := Polarisation.mumfordBundle Y.f Y.L Y.pol
  have hD : D.IsInvertible :=
    WeilModuliU2LRosatiSteps.isInvertible_mumfordBundle Y.f Y.L Y.pol Y.pol_isInvertible
  have hx : e.1 ≫ i.act x = e.1 :=
    WeilModuliU5Proofs.one_comp_eq_of_hom Y.L _ _ (i.act_hom x)
  have hs : e.1 ≫ i.act (star x) = e.1 :=
    WeilModuliU5Proofs.one_comp_eq_of_hom Y.L _ _ (i.act_hom (star x))
  obtain ⟨lu⟩ := mumfordAlongLeftAxis Y.L Y.pol_isInvertible (l ≫ u)
    ⟨𝟙 _, Category.id_comp _⟩
    (by simp only [l, u, identityLeftAxis, actOnRight, Category.assoc, pullback.lift_fst])
    (by
      simp only [l, u, identityLeftAxis, actOnRight, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, hx]
      rfl)
  obtain ⟨lv⟩ := mumfordAlongLeftAxis Y.L Y.pol_isInvertible (l ≫ v)
    ⟨i.act (star x), i.act_over (star x)⟩
    (by simp only [l, v, identityLeftAxis, actOnLeft, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_fst, Category.id_comp])
    (by
      simp only [l, v, identityLeftAxis, actOnLeft, Category.assoc, pullback.lift_snd]
      rfl)
  obtain ⟨ru⟩ := mumfordAlongRightAxis Y.L Y.pol_isInvertible (r ≫ u)
    ⟨i.act x, i.act_over x⟩
    (by
      simp only [r, u, identityRightAxis, actOnRight, Category.assoc, pullback.lift_fst]
      rfl)
    (by simp only [r, u, identityRightAxis, actOnRight, Category.assoc, pullback.lift_snd_assoc,
      pullback.lift_snd, Category.id_comp])
  obtain ⟨rv⟩ := mumfordAlongRightAxis Y.L Y.pol_isInvertible (r ≫ v)
    ⟨𝟙 _, Category.id_comp _⟩
    (by
      simp only [r, v, identityRightAxis, actOnLeft, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst, hs]
      rfl)
    (by simp only [r, v, identityRightAxis, actOnLeft, Category.assoc, pullback.lift_snd])
  refine ⟨hD.pullback u, hD.pullback v, ?_, ?_⟩
  · exact SatisfyingUniversalFamily.locIsoOnBase_of_iso Y.f
      ((Scheme.Modules.pullbackComp l u).app D ≪≫ lu ≪≫ lv.symm ≪≫
        ((Scheme.Modules.pullbackComp l v).app D).symm)
  · exact SatisfyingUniversalFamily.locIsoOnBase_of_iso Y.f
      ((Scheme.Modules.pullbackComp r u).app D ≪≫ ru ≪≫ rv.symm ≪≫
        ((Scheme.Modules.pullbackComp r v).app D).symm)

private def pullbackAcrossSquare {A B C D : Scheme.{0}}
    {c : A ⟶ B} {u : B ⟶ D} {v : A ⟶ C} {s : C ⟶ D}
    (h : c ≫ u = v ≫ s) (M : D.Modules) :
    (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback u).obj M) ≅
      (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback s).obj M) :=
  pullbackThrough h M ≪≫ ((Scheme.Modules.pullbackComp v s).app M).symm

/-- The action intertwining identities carry the Rosati comparison to the product reduction.
Source: G34 v1.5, §2, Def. 2.1 (`def:weiltype`, the Rosati identity), in the bundle form of
FLT at 6e837e75,
`Polarisation.nonempty_mumfordBundle_pullback_iso_pullback_mumfordBundle_of_isPullback`
and `Polarisation.RosatiCompatible` (checked against source). -/
theorem rosatiLinePair_on_reduction {O S R : Type} [CommRing O] [CommRing S] [CommRing R]
    {star : O → O} {sig g d n : ℕ} (q : S →+* R) {Y : PolarisedAbelianScheme g d n S}
    {X : PolarisedAbelianScheme g d n R} (w : WeilModuli.WeilStructure O star sig X)
    {c : X.A ⟶ Y.A} (hpb : IsPullback c X.f Y.f (Spec.map (CommRingCat.ofHom q)))
    (hY : SatisfyingUniversalFamily.IsLocalPullbackHom (Spec.map (CommRingCat.ofHom q)) Y X c)
    (i : WeilModuli.WeilAction O Y.f Y.L) (hi : ∀ x, w.act x ≫ c = c ≫ i.act x) (x : O) :
    let c₂ := pullback.map X.f X.f Y.f Y.f c c (Spec.map (CommRingCat.ofHom q)) hpb.w.symm hpb.w.symm
    LineIsoLocally (pullback.fst X.f X.f ≫ X.f)
      ((Scheme.Modules.pullback c₂).obj (rosatiLinePair star Y i x).1)
      ((Scheme.Modules.pullback c₂).obj (rosatiLinePair star Y i x).2) := by
  obtain ⟨hc, hmul, _, hpol⟩ := hY
  let σ := Spec.map (CommRingCat.ofHom q)
  let c₂ := pullback.map X.f X.f Y.f Y.f c c σ hpb.w.symm hpb.w.symm
  let u := actOnRight Y.f (i.act x) (i.act_over x)
  let v := actOnLeft Y.f (i.act (star x)) (i.act_over (star x))
  let u₀ := actOnRight X.f (w.act x) (w.act_over x)
  let v₀ := actOnLeft X.f (w.act (star x)) (w.act_over (star x))
  let b := pullback.fst X.f X.f ≫ X.f
  let D := Polarisation.mumfordBundle Y.f Y.L Y.pol
  let P := (Scheme.Modules.pullback c).obj Y.pol
  let D₀ := Polarisation.mumfordBundle X.f X.L P
  have hP : P.IsInvertible := Y.pol_isInvertible.pullback c
  have heq := Polarisation.LocIsoOnBase.equivalence X.f
  have hros := WeilModuliU6aTransitionProofs.rosatiCompatible_of_locIsoOnBase X.L w.act w.act_over
    star X.pol_isInvertible hP (heq.symm hpol) w.rosati
  have h₀ : Polarisation.LocIsoOnBase b
      ((Scheme.Modules.pullback u₀).obj D₀) ((Scheme.Modules.pullback v₀).obj D₀) := hros x
  obtain ⟨e⟩ := Polarisation.nonempty_mumfordBundle_pullback_iso_pullback_mumfordBundle_of_isPullback
    S R q Y.f Y.L X.f X.L c hc hmul Y.pol Y.pol_isInvertible
  have e₀ : D₀ ≅ (Scheme.Modules.pullback c₂).obj D := e
  have hu : c₂ ≫ u = u₀ ≫ c₂ := by
    apply pullback.hom_ext
    · simp only [c₂, u, u₀, actOnRight, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [c₂, u, u₀, actOnRight, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hi]
  have hv : c₂ ≫ v = v₀ ≫ c₂ := by
    apply pullback.hom_ext
    · simp only [c₂, v, v₀, actOnLeft, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hi]
    · simp only [c₂, v, v₀, actOnLeft, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  let eu := pullbackAcrossSquare hu D ≪≫ (Scheme.Modules.pullback u₀).mapIso e₀.symm
  let ev := pullbackAcrossSquare hv D ≪≫ (Scheme.Modules.pullback v₀).mapIso e₀.symm
  have heq₂ := Polarisation.LocIsoOnBase.equivalence b
  exact heq₂.trans (SatisfyingUniversalFamily.locIsoOnBase_of_iso b eu)
    (heq₂.trans h₀ (SatisfyingUniversalFamily.locIsoOnBase_of_iso b ev.symm))

#print axioms rosatiLinePair_on_identity_axes
#print axioms rosatiLinePair_on_reduction

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiCompare
