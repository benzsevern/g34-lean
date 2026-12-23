module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanks
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningCoherence
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningImmersionSteps
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFlatStratumProofs
import HodgeLean.Foundations.Library.BaseChange.GeometricFibreIso

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningSectionRanksProofs

open Scheme.Modules

/-- The base change map over a closed subscheme does not depend on the presentation of the
subscheme's ideal or of the comparison map. -/
private theorem baseChangeMap_isIso_of_ideal_eq {W P B B' : Scheme.{0}}
    {J : W.IdealSheafData} (p : J.subscheme ⟶ B) (π : P ⟶ B') (b b' : B' ⟶ B) (hb : b = b')
    {L L' : P.IdealSheafData} (hL : L = L') (a a' : P ⟶ W) (ha : a = a')
    (c : L.subscheme ⟶ J.subscheme) (c' : L'.subscheme ⟶ J.subscheme)
    (hc : c ≫ J.subschemeι = L.subschemeι ≫ a) (hc' : c' ≫ J.subschemeι = L'.subschemeι ≫ a')
    (w : (L.subschemeι ≫ π) ≫ b = c ≫ p) (w' : (L'.subschemeι ≫ π) ≫ b' = c' ≫ p)
    (N : J.subscheme.Modules)
    (h : IsIso (pushforwardBaseChangeMap p (L.subschemeι ≫ π) c b w N)) :
    IsIso (pushforwardBaseChangeMap p (L'.subschemeι ≫ π) c' b' w' N) := by
  subst hb ha hL
  obtain rfl : c = c' := (cancel_mono J.subschemeι).1 (hc.trans hc'.symm)
  exact h

private theorem comapMap_comp_subschemeι {W P : Scheme.{0}} (J : W.IdealSheafData)
    (a : P ⟶ W) :
    ((J.comapIso a).hom ≫ Limits.pullback.snd a J.subschemeι) ≫ J.subschemeι =
      (J.comap a).subschemeι ≫ a := by
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, J.comapIso_hom_fst]

open HodgeLean.Foundations.Curves.Picard.LineBundles in
/-- The comparison map is the base change map of the closed family followed by the pushforward
of an isomorphism of pulled-back twists. -/
private theorem sectionComparison_eq_baseChange (n : ℕ) {S T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (g : T ⟶ S) (d : ℕ) :
    ∃ E : (Scheme.Modules.pullback ((J.comapIso (productMap (degreeProjectiveSpace n) g)).hom ≫
        pullback.snd (productMap (degreeProjectiveSpace n) g) J.subschemeι)).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫
            pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj (projectiveDegreeTwist n d)) ≅
        (Scheme.Modules.pullback ((J.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
          pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj (projectiveDegreeTwist n d),
      projectiveFlatteningSectionComparison n J g d =
        pushforwardBaseChangeMap (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)
          ((J.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
            pullback.snd (degreeProjectiveSpace n).hom T.hom)
          ((J.comapIso (productMap (degreeProjectiveSpace n) g)).hom ≫
            pullback.snd (productMap (degreeProjectiveSpace n) g) J.subschemeι) g.left
          (ideal_parameter_square (degreeProjectiveSpace n) g J).w.symm
          ((Scheme.Modules.pullback (J.subschemeι ≫
            pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj (projectiveDegreeTwist n d)) ≫
        (Scheme.Modules.pushforward ((J.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
          pullback.snd (degreeProjectiveSpace n).hom T.hom)).map E.hom := by
  unfold projectiveFlatteningSectionComparison
  dsimp only
  exact ⟨_, rfl⟩

open HodgeLean.Foundations.Curves.Picard.LineBundles in
open HodgeLean.Foundations.Curves.Picard.Families (ideal_pullback_comp productMap_comp) in
set_option maxHeartbeats 400000 in
/-- If the comparison along a composite `u ≫ g` and the comparison for the pulled-back family
along `u` are isomorphisms, then the comparison along `g` becomes an isomorphism after
pullback along `u`. -/
private theorem projectiveFlatteningSectionComparison_isIso_pullback_of_comp (n : ℕ)
    {S T U : Over (Spec ↧ℂ)} (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (g : T ⟶ S) (u : U ⟶ T) (d : ℕ)
    (hc : IsIso (projectiveFlatteningSectionComparison n J (u ≫ g) d))
    (hu : IsIso (projectiveFlatteningSectionComparison n
      (J.comap (productMap (degreeProjectiveSpace n) g)) u d)) :
    IsIso ((Scheme.Modules.pullback u.left).map
      (projectiveFlatteningSectionComparison n J g d)) := by
  let X := degreeProjectiveSpace n
  let M := projectiveDegreeTwist n d
  let K := J.comap (productMap X g)
  let K' := K.comap (productMap X u)
  let K2 := J.comap (productMap X (u ≫ g))
  let cg := (J.comapIso (productMap X g)).hom ≫ pullback.snd (productMap X g) J.subschemeι
  let cu := (K.comapIso (productMap X u)).hom ≫ pullback.snd (productMap X u) K.subschemeι
  let cug := (J.comapIso (productMap X (u ≫ g))).hom ≫
    pullback.snd (productMap X (u ≫ g)) J.subschemeι
  let p := J.subschemeι ≫ pullback.snd X.hom S.hom
  let qT := K.subschemeι ≫ pullback.snd X.hom T.hom
  let qU := K'.subschemeι ≫ pullback.snd X.hom U.hom
  let q2 := K2.subschemeι ≫ pullback.snd X.hom U.hom
  let j := J.subschemeι ≫ pullback.fst X.hom S.hom
  let kT := K.subschemeι ≫ pullback.fst X.hom T.hom
  let N := (Scheme.Modules.pullback j).obj M
  have wg : qT ≫ g.left = cg ≫ p := (ideal_parameter_square X g J).w.symm
  have wu : qU ≫ u.left = cu ≫ qT := (ideal_parameter_square X u K).w.symm
  have wug : q2 ≫ (u ≫ g).left = cug ≫ p := (ideal_parameter_square X (u ≫ g) J).w.symm
  obtain ⟨Eg, hEg⟩ := sectionComparison_eq_baseChange n J g d
  obtain ⟨Eu, hEu⟩ := sectionComparison_eq_baseChange n K u d
  obtain ⟨Eug, hEug⟩ := sectionComparison_eq_baseChange n J (u ≫ g) d
  have hBu : IsIso (pushforwardBaseChangeMap qT qU cu u.left wu
      ((Scheme.Modules.pullback kT).obj M)) := by
    rw [hEu] at hu
    exact IsIso.of_isIso_comp_right _ ((pushforward qU).map Eu.hom)
  have hBu' : IsIso (pushforwardBaseChangeMap qT qU cu u.left wu
      ((Scheme.Modules.pullback cg).obj N)) := by
    have hn := ProjectiveFlatteningFlatStratumProofs.pushforwardBaseChangeMap_naturality qT qU cu u.left wu Eg.hom
    have hcomp : IsIso (pushforwardBaseChangeMap qT qU cu u.left wu
        ((Scheme.Modules.pullback cg).obj N) ≫
        (pushforward qU).map ((Scheme.Modules.pullback cu).map Eg.hom)) := by
      rw [← hn]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      ((pushforward qU).map ((Scheme.Modules.pullback cu).map Eg.hom))
  have hB2 : IsIso (pushforwardBaseChangeMap p q2 cug (u ≫ g).left wug N) := by
    rw [hEug] at hc
    exact IsIso.of_isIso_comp_right _ ((pushforward q2).map Eug.hom)
  have hcug : cug ≫ J.subschemeι = K2.subschemeι ≫ productMap X (u ≫ g) :=
    comapMap_comp_subschemeι J (productMap X (u ≫ g))
  have hcu : (cu ≫ cg) ≫ J.subschemeι =
      K'.subschemeι ≫ (productMap X u ≫ productMap X g) := by
    rw [Category.assoc, comapMap_comp_subschemeι J (productMap X g), ← Category.assoc,
      comapMap_comp_subschemeι K (productMap X u), Category.assoc]
  have w'' : qU ≫ (u.left ≫ g.left) = (cu ≫ cg) ≫ p :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left) wu).trans
      ((Category.assoc _ _ _).trans ((congrArg (cu ≫ ·) wg).trans (Category.assoc _ _ _).symm)))
  have hB' : IsIso (pushforwardBaseChangeMap p qU (cu ≫ cg) (u.left ≫ g.left) w'' N) :=
    baseChangeMap_isIso_of_ideal_eq p (pullback.snd X.hom U.hom) _ _ rfl
      (ideal_pullback_comp X u g J) _ _ (productMap_comp X u g) cug (cu ≫ cg) hcug hcu
      wug w'' N hB2
  have hp := ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_comp_base p qT qU cg g.left cu u.left wg wu N
  have hcomp : IsIso ((Scheme.Modules.pullback u.left).map
      (pushforwardBaseChangeMap p qT cg g.left wg N) ≫
      pushforwardBaseChangeMap qT qU cu u.left wu ((Scheme.Modules.pullback cg).obj N) ≫
        (pushforward qU).map ((Scheme.Modules.pullbackComp cu cg).hom.app N)) := by
    rw [← hp]
    infer_instance
  have hpull : IsIso ((Scheme.Modules.pullback u.left).map
      (pushforwardBaseChangeMap p qT cg g.left wg N)) :=
    IsIso.of_isIso_comp_right _
      (pushforwardBaseChangeMap qT qU cu u.left wu ((Scheme.Modules.pullback cg).obj N) ≫
        (pushforward qU).map ((Scheme.Modules.pullbackComp cu cg).hom.app N))
  rw [hEg, Functor.map_comp]
  infer_instance

#print axioms projectiveFlatteningSectionComparison_isIso_pullback_of_comp

/-- The comparison map is an isomorphism once it is one at every geometric point of the base
and of the test scheme and the target sheaf is locally free: at a geometric point `u` of `T`,
the comparison along `u ≫ g` factors through the pullback of the comparison along `g`
(`projectiveFlatteningSectionComparison_isIso_pullback_of_comp`), and
`Scheme.Modules.isIso_of_geometricFibres_of_locallyFree` concludes. -/
private theorem sectionComparison_isIso_of_geometricFibres (n : ℕ)
    {S T : Over (Spec ↧ℂ)} [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (g : T ⟶ S)
    (d r : ℕ)
    (hS : projectiveFlatteningGeometricComparison n J d)
    (hT : projectiveFlatteningGeometricComparison n
      (J.comap (productMap (degreeProjectiveSpace n) g)) d)
    (hr : f5_IsLocallyFreeOfRank r
      (projectiveFlatteningSections n (J.comap (productMap (degreeProjectiveSpace n) g)) d)) :
    IsIso (projectiveFlatteningSectionComparison n J g d) := by
  let E := projectiveFlatteningSections n J d
  obtain ⟨hqc, hft⟩ := projectiveFlatteningSections_coherent n J d
  haveI : ((Scheme.Modules.pullback g.left).obj E).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent g.left E
  haveI : ((Scheme.Modules.pullback g.left).obj E).IsFiniteType :=
    pullback_isFiniteType_of_isQuasicoherent g.left E
  have hN : HodgeLean.Foundations.Algebraic.ConstantRank.FiniteLocallyFree
      (projectiveFlatteningSections n (J.comap (productMap (degreeProjectiveSpace n) g)) d) := by
    intro x
    obtain ⟨U, hx, he⟩ := hr x
    exact ⟨U, r, hx, he⟩
  refine Scheme.Modules.isIso_of_geometricFibres_of_locallyFree hN _ ?_
  intro K _ _ u
  let t : Over.mk (u ≫ T.hom) ⟶ T := Over.homMk u rfl
  exact projectiveFlatteningSectionComparison_isIso_pullback_of_comp n J g t d
    (hS K (u ≫ T.hom) (t ≫ g)) (hT K (u ≫ T.hom) t)

/-- The section sheaves pulled from the original base acquire the expected ranks on a fixed
Hilbert family in sufficiently high degree. -/
theorem fixedFamily_eventually_sectionRank (n : ℕ)
    {S : Over (Spec ↧ℂ)} [CompactSpace S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) (g : T ⟶ S),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
        (J.comap (productMap (degreeProjectiveSpace n) g)) →
      ∀ d ≥ D, IsEmpty T.left ∨ ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧
        f5_IsLocallyFreeOfRank r
          ((Scheme.Modules.pullback g.left).obj (projectiveFlatteningSections n J d)) := by
  obtain ⟨D₁, h₁⟩ := projectiveFlattening_fibreSectionsEventually n J
  obtain ⟨D₂, h₂⟩ := projectiveFlattening_flatTestSectionsEventually n P
  refine ⟨max D₁ D₂, fun T g hT d hd => ?_⟩
  obtain ⟨hfibre, hempty | ⟨r, hr, hfree⟩⟩ :=
    h₂ T _ hT d ((le_max_right D₁ D₂).trans hd)
  · exact Or.inl hempty
  · haveI := sectionComparison_isIso_of_geometricFibres n J g d r
      (h₁ d ((le_max_left D₁ D₂).trans hd)) hfibre hfree
    let e := asIso (projectiveFlatteningSectionComparison n J g d)
    refine Or.inr ⟨r, hr, fun x => ?_⟩
    obtain ⟨U, hx, ⟨φ⟩⟩ := hfree x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ φ⟩⟩

#print axioms fixedFamily_eventually_sectionRank

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningSectionRanksProofs
