module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksDefs
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Library.BaseChange.LineCoherence
import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeClosedImmersion
import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputs
import HodgeLean.Foundations.Library.BaseChange.ImmersionResidueLift
import HodgeLean.Foundations.Library.BaseChange.FlatPushforwardBaseChange
import HodgeLean.Foundations.Library.Hilbert.FlatProjectiveTwist
import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamily
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFollowups
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFlatStratum
import HodgeLean.Foundations.Library.Hilbert.NoetherianApproximation
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocus
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningImmersionSteps

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningRanksProofs

open Scheme.Modules

open HodgeLean.Foundations.Curves.Picard.LineBundles in
private theorem degreeTwist_pullback_isQuasicoherent
    (n d : ℕ) {Z : Scheme.{0}} (j : Z ⟶ (degreeProjectiveSpace n).left) :
    ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)).IsQuasicoherent := by
  let L := (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)
  have hL : L.IsInvertible :=
    (HilbertCohomologyInputsProofs.isInvertible_tensorPow
      (ProjSpace.isInvertible_twistingSheaf ℂ n) d).pullback j
  let line : Line Z := {
    module := L
    trivial := fun x => by
      obtain ⟨U, hx, ⟨e⟩⟩ := hL.exists_trivialization x
      exact ⟨U, hx, ⟨(restrictFunctorIsoPullback U.ι).app L ≪≫ e⟩⟩ }
  exact line.isQuasicoherent

/-- The comap of an ideal sheaf sits in a cartesian square over the original subscheme. -/
private theorem comap_subscheme_isPullback {W P : Scheme.{0}} (J : W.IdealSheafData)
    (a : P ⟶ W) :
    IsPullback (J.comap a).subschemeι ((J.comapIso a).hom ≫ Limits.pullback.snd a J.subschemeι)
      a J.subschemeι := by
  have h : IsPullback (J.comapIso a).hom (J.comap a).subschemeι
      (Limits.pullback.fst a J.subschemeι) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id]
      exact J.comapIso_hom_fst a⟩
  simpa only [Category.id_comp] using
    (h.paste_horiz (IsPullback.of_hasPullback a J.subschemeι).flip).flip

open Limits HodgeLean.Foundations.Curves.Picard.LineBundles in
open HodgeLean.Foundations.Curves.Picard.Families (productMap_comp) in
set_option maxHeartbeats 400000 in
/-- Base change of the pushed-forward twist along a composite `u ≫ g`: an isomorphism along `g`
for the family over `S`, and along `u` for the pulled-back family over `T`, give one along
`u ≫ g`. The pulled-back module `a_g^* F` is identified with the pushed-forward twist of the
pulled-back family by affine base change along the closed immersion. -/
private theorem ambientBaseChange_isIso_comp (X : Over (Spec ↧ℂ)) (M : X.left.Modules)
    (hM : ∀ {Z : Scheme.{0}} (j : Z ⟶ X.left), ((Scheme.Modules.pullback j).obj M).IsQuasicoherent)
    {S T U : Over (Spec ↧ℂ)} (J : (Product X S).IdealSheafData) (g : T ⟶ S) (u : U ⟶ T)
    (hg : IsIso (pushforwardBaseChangeMap (pullback.snd X.hom S.hom) (pullback.snd X.hom T.hom)
      (productMap X g) g.left (productMap_isPullback X g).w.symm
      ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj M))))
    (hu : IsIso (pushforwardBaseChangeMap (pullback.snd X.hom T.hom) (pullback.snd X.hom U.hom)
      (productMap X u) u.left (productMap_isPullback X u).w.symm
      ((Scheme.Modules.pushforward (J.comap (productMap X g)).subschemeι).obj
        ((Scheme.Modules.pullback ((J.comap (productMap X g)).subschemeι ≫
          pullback.fst X.hom T.hom)).obj M)))) :
    IsIso (pushforwardBaseChangeMap (pullback.snd X.hom S.hom) (pullback.snd X.hom U.hom)
      (productMap X (u ≫ g)) (u ≫ g).left (productMap_isPullback X (u ≫ g)).w.symm
      ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj M))) := by
  let p := pullback.snd X.hom S.hom
  let pT := pullback.snd X.hom T.hom
  let pU := pullback.snd X.hom U.hom
  let ag := productMap X g
  let au := productMap X u
  let K := J.comap ag
  let jS := J.subschemeι ≫ pullback.fst X.hom S.hom
  let jT := K.subschemeι ≫ pullback.fst X.hom T.hom
  let F := (Scheme.Modules.pushforward J.subschemeι).obj ((Scheme.Modules.pullback jS).obj M)
  let L := (Scheme.Modules.pullback jT).obj M
  have wg : pT ≫ g.left = ag ≫ p := (productMap_isPullback X g).w.symm
  have wu : pU ≫ u.left = au ≫ pT := (productMap_isPullback X u).w.symm
  -- the pulled-back module is the pushed-forward twist of the pulled-back family
  let cg := (J.comapIso ag).hom ≫ pullback.snd ag J.subschemeι
  have hiG : IsPullback K.subschemeι cg ag J.subschemeι := comap_subscheme_isPullback J ag
  have ha : ag ≫ pullback.fst X.hom S.hom = pullback.fst X.hom T.hom := by
    simp [ag, productMap]
  have hj : cg ≫ jS = jT := by
    rw [show cg ≫ jS = (cg ≫ J.subschemeι) ≫ pullback.fst X.hom S.hom from
      (Category.assoc _ _ _).symm, ← hiG.w, Category.assoc, ha]
  haveI hβι := pushforwardBaseChangeMap_isIso_of_affine J.subschemeι K.subschemeι cg ag hiG
    ((Scheme.Modules.pullback jS).obj M) (hM jS)
  let e : (Scheme.Modules.pullback ag).obj F ≅ (Scheme.Modules.pushforward K.subschemeι).obj L :=
    asIso (pushforwardBaseChangeMap J.subschemeι K.subschemeι cg ag hiG.w
      ((Scheme.Modules.pullback jS).obj M)) ≪≫
    (Scheme.Modules.pushforward K.subschemeι).mapIso
      ((Scheme.Modules.pullbackComp cg jS ≪≫ Scheme.Modules.pullbackCongr hj).app M)
  -- base change along `u` of the pulled-back module
  let cu := (K.comapIso au).hom ≫ pullback.snd au K.subschemeι
  have hiU : IsPullback (K.comap au).subschemeι cu au K.subschemeι :=
    comap_subscheme_isPullback K au
  have wcu : ((K.comap au).subschemeι ≫ pU) ≫ u.left = cu ≫ (K.subschemeι ≫ pT) := by
    rw [Category.assoc, wu, ← Category.assoc, hiU.w, Category.assoc]
  have hcomp : IsIso (pushforwardBaseChangeMap (K.subschemeι ≫ pT)
      ((K.comap au).subschemeι ≫ pU) cu u.left wcu L) :=
    pushforwardBaseChangeMap_isIso_composite_of_affine pT pU au u.left wu K.subschemeι
      (K.comap au).subschemeι cu hiU L (hM jT) wcu hu
  have hstep : IsIso (pushforwardBaseChangeMap pT pU au u.left wu
      ((Scheme.Modules.pullback ag).obj F)) :=
    pushforwardBaseChangeMap_isIso_of_affine_composite pT pU au u.left wu
      ((Scheme.Modules.pullback ag).obj F) K.subschemeι (K.comap au).subschemeι cu hiU L (hM jT)
      e hcomp
  -- paste the two squares
  have hp := ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_comp_base p pT pU ag g.left au u.left wg wu F
  dsimp only at hp
  have w'' : pU ≫ (u.left ≫ g.left) = (au ≫ ag) ≫ p := by
    rw [← Category.assoc, wu, Category.assoc, wg, Category.assoc]
  haveI : IsIso ((Scheme.Modules.pullbackComp u.left g.left).hom.app
      ((Scheme.Modules.pushforward p).obj F) ≫
      pushforwardBaseChangeMap p pU (au ≫ ag) (u.left ≫ g.left) w'' F) := by
    rw [hp]
    infer_instance
  have hcomposite : IsIso (pushforwardBaseChangeMap p pU (au ≫ ag) (u.left ≫ g.left) w'' F) :=
    IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp u.left g.left).hom.app
      ((Scheme.Modules.pushforward p).obj F)) _
  exact ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_isIso_of_eq p pU (productMap_comp X u g).symm rfl w'' _ F hcomposite

/-- Compare high-twist sections uniformly at the residue points.
Use generic flatness and Noetherian induction to obtain finitely many reduced
locally closed flat strata. On each stratum use a fixed-map high-twist base-change
bound, then use flat cohomology and base change on its fibres and take the maximum.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1
(2005), §3 Lemma 3.1 and §4 Theorem 4.3(C), checked against source. -/
theorem projectiveFlattening_ambientResidueSectionsEventually_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
  ∃ D : ℕ, ∀ d ≥ D, ∀ x : S.left,
    let X := degreeProjectiveSpace n
    let t : Over.mk (S.left.fromSpecResidueField x ≫ S.hom) ⟶ S :=
      Over.homMk (S.left.fromSpecResidueField x) rfl
    let a := productMap X t
    let p := Limits.pullback.snd X.hom S.hom
    let q := Limits.pullback.snd X.hom (S.left.fromSpecResidueField x ≫ S.hom)
    let F := (Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback (J.subschemeι ≫ Limits.pullback.fst X.hom S.hom)).obj
        (projectiveDegreeTwist n d))
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p q a t.left
      (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X t).w.symm F) := by
  obtain ⟨m, T, g, hT, hcover⟩ := projectiveFlattening_exists_finite_reduced_affine_flat_strata n J
  choose D6 hD6 using fun i => @projectiveFlattening_ambientBaseChangeEventually_of_stratum n S (T i)
    _ _ (hT i).1 (hT i).2.1 J (g i) (hT i).2.2.2.1
  choose D1 hD1 using fun i => @projectiveFlattening_flatStratum_baseChangeEventually n (T i)
    (hT i).1 (hT i).2.1 _ (hT i).2.2.2.2
  refine ⟨Finset.univ.sup fun i => max (D6 i) (D1 i), fun d hd x => ?_⟩
  obtain ⟨i, y, rfl⟩ := hcover x
  have hdi : max (D6 i) (D1 i) ≤ d := le_trans (Finset.le_sup (f := fun i => max (D6 i) (D1 i)) (Finset.mem_univ i)) hd
  haveI : IsImmersion (g i).left := (hT i).2.2.2.1
  obtain ⟨u₀, hu₀⟩ :=
    HodgeLean.Foundations.Library.BaseChange.ImmersionResidueLift.fromSpecResidueField_lift_of_surjectiveOnStalks (g i).left y
  let Tx := Over.mk (S.left.fromSpecResidueField ((g i).left y) ≫ S.hom)
  let u : Tx ⟶ T i := Over.homMk u₀ (by
    change u₀ ≫ (T i).hom = S.left.fromSpecResidueField ((g i).left y) ≫ S.hom
    rw [← Over.w (g i), ← Category.assoc, hu₀])
  have key : ∀ t : Tx ⟶ S, t = u ≫ g i →
      IsIso (Scheme.Modules.pushforwardBaseChangeMap
        (Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom)
        (Limits.pullback.snd (degreeProjectiveSpace n).hom Tx.hom)
        (productMap (degreeProjectiveSpace n) t) t.left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
          (degreeProjectiveSpace n) t).w.symm
        ((Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫
            Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
              (projectiveDegreeTwist n d)))) := by
    rintro _ rfl
    exact ambientBaseChange_isIso_comp (degreeProjectiveSpace n) (projectiveDegreeTwist n d)
      (fun j => degreeTwist_pullback_isQuasicoherent n d j) J (g i) u
      (hD6 i d (le_trans (le_max_left _ _) hdi))
      (hD1 i d (le_trans (le_max_right _ _) hdi) Tx u)
  exact key _ (Over.OverMorphism.ext hu₀.symm)

#print axioms projectiveFlattening_ambientResidueSectionsEventually_aux

open Limits HodgeLean.Foundations.Curves.Picard.LineBundles in
set_option maxHeartbeats 400000 in
private theorem sectionComparison_isIso_of_ambient (n : ℕ)
    {S T : Over (Spec ↧ℂ)} (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (t : T ⟶ S) (d : ℕ)
    (hAmbient :
      let X := degreeProjectiveSpace n
      let a := productMap X t
      let p := pullback.snd X.hom S.hom
      let q := pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      IsIso (pushforwardBaseChangeMap p q a t.left (productMap_isPullback X t).w.symm F)) :
    IsIso (projectiveFlatteningSectionComparison n J t d) := by
  let X := degreeProjectiveSpace n
  let a := productMap X t
  let K := J.comap a
  let c := (J.comapIso a).hom ≫ pullback.snd a J.subschemeι
  let p := pullback.snd X.hom S.hom
  let q := pullback.snd X.hom (T.hom)
  let j := J.subschemeι ≫ pullback.fst X.hom S.hom
  let L := (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)
  have hi : IsPullback K.subschemeι c a J.subschemeι := by
    have h : IsPullback (J.comapIso a).hom K.subschemeι
        (pullback.fst a J.subschemeι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.comp_id]
        exact J.comapIso_hom_fst a⟩
    simpa only [Category.id_comp, c] using
      (h.paste_horiz (IsPullback.of_hasPullback a J.subschemeι).flip).flip
  have hβ : IsIso (pushforwardBaseChangeMap (J.subschemeι ≫ p) (K.subschemeι ≫ q)
      c t.left (ideal_parameter_square X t J).w.symm L) :=
    pushforwardBaseChangeMap_isIso_composite_of_affine p q a t.left
      (productMap_isPullback X t).w.symm J.subschemeι K.subschemeι c hi L
      (degreeTwist_pullback_isQuasicoherent n d j) (ideal_parameter_square X t J).w.symm hAmbient
  unfold projectiveFlatteningSectionComparison
  dsimp only
  apply IsIso.comp_isIso' hβ
  apply Functor.map_isIso

open Limits in
open HodgeLean.Foundations.Curves.Picard.Families (ideal_parameter_square ideal_pullback_comp) in
private theorem projectiveFlattening_descendFixedFamily (n : ℕ) (P : Polynomial ℚ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hJ : IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J) :
    ∃ (S : Over (Spec ↧ℂ)) (_ : IsAffine S.left) (_ : IsLocallyNoetherian S.left)
      (g : T ⟶ S) (I : (Product (degreeProjectiveSpace n) S).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) S (projectiveDegreeTwist n) P I ∧
        I.comap (productMap (degreeProjectiveSpace n) g) = J := by
  obtain ⟨S, hS, hSn, g, I, hFlat, _, hI⟩ :=
    embeddedFlat_noetherianApproximation n T J hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1
  letI := hS
  letI := hSn
  obtain ⟨U, hU, _, hPoly⟩ := projectiveFlattening_flatPolynomialLocus n P S I hFlat
  have hgPoly : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T
      (projectiveDegreeTwist n) P (I.comap (productMap (degreeProjectiveSpace n) g)) :=
    hI.symm ▸ hJ.2.2.2.2
  have hr : Set.range g.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact (hPoly T g).mp hgPoly
  let l := IsOpenImmersion.lift U.ι g.left hr
  have hl : l ≫ U.ι = g.left := IsOpenImmersion.lift_fac U.ι g.left hr
  let S' := Over.mk (U.ι ≫ S.hom)
  let i : S' ⟶ S := Over.homMk U.ι rfl
  let g' : T ⟶ S' := Over.homMk l (by
    change l ≫ (U.ι ≫ S.hom) = T.hom
    rw [← Category.assoc, hl, g.w])
  have hg' : g' ≫ i = g := by
    apply Over.OverMorphism.ext
    exact hl
  let X := degreeProjectiveSpace n
  let I' := I.comap (productMap X i)
  have hFlat' : Flat (I'.subschemeι ≫ pullback.snd X.hom S'.hom) :=
    MorphismProperty.of_isPullback (P := @Flat) (ideal_parameter_square X i I) hFlat
  have hPoly' : HasGeometricHilbertPolynomial X S' (projectiveDegreeTwist n) P I' := by
    apply (hPoly S' i).mpr
    exact (Scheme.Opens.range_ι U).le
  letI : IsProjective X.hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  let q := pullback.snd X.hom S'.hom
  letI : IsProjective q := HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  letI : IsProper q := IsProjective.isProper
  letI : IsLocallyNoetherian S'.left := isLocallyNoetherian_of_isOpenImmersion U.ι
  have hfp : LocallyOfFinitePresentation (I'.subschemeι ≫ q) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  refine ⟨S', hU, inferInstance, g', I',
    ⟨hFlat', hfp, inferInstanceAs (QuasiCompact (I'.subschemeι ≫ q)),
      inferInstanceAs (QuasiSeparated (I'.subschemeι ≫ q)), hPoly'⟩, ?_⟩
  change (I.comap (productMap X i)).comap (productMap X g') = J
  rw [← ideal_pullback_comp, hg', hI]

open Limits HodgeLean.Foundations.Curves.Picard.LineBundles in
set_option maxHeartbeats 400000 in
/-- Base change of the pushed-forward twist along a flat morphism of bases. -/
private theorem ambientBaseChange_isIso_of_flat (n d : ℕ) {S T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (g : T ⟶ S) [Flat g.left] :
    IsIso (pushforwardBaseChangeMap (pullback.snd (degreeProjectiveSpace n).hom S.hom)
      (pullback.snd (degreeProjectiveSpace n).hom T.hom) (productMap (degreeProjectiveSpace n) g)
      g.left (productMap_isPullback (degreeProjectiveSpace n) g).w.symm
      ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫
          pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj (projectiveDegreeTwist n d)))) := by
  let X := degreeProjectiveSpace n
  letI : IsProjective X.hom := HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  letI : IsProjective (pullback.snd X.hom S.hom) :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  letI : IsProper (pullback.snd X.hom S.hom) := IsProjective.isProper
  haveI := degreeTwist_pullback_isQuasicoherent n d (J.subschemeι ≫ pullback.fst X.hom S.hom)
  haveI := Scheme.Modules.pushforward_isQuasicoherent_of_qcqs J.subschemeι
    ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj
      (projectiveDegreeTwist n d))
  exact HodgeLean.Foundations.Library.BaseChange.FlatPushforwardBaseChange.pushforwardBaseChangeMap_isIso_of_flat
    _ _ _ _ _ (productMap_isPullback X g).flip _

open Limits in
theorem projectiveFlattening_fibreSectionsEventually_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [CompactSpace S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D, projectiveFlatteningGeometricComparison n J d := by
  classical
  let X := degreeProjectiveSpace n
  have hnbhd : ∀ z : S.left, ∃ U : S.left.Opens, IsAffineOpen U ∧ z ∈ U := fun z => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
      S.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    exact ⟨U, hU, hzU⟩
  choose U hUa hzU using hnbhd
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z => ((U z : S.left.Opens) : Set S.left))
    (fun z => (U z).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hzU x⟩)
  choose D hD using fun z => @projectiveFlattening_ambientResidueSectionsEventually_aux n
    (Over.mk ((U z).ι ≫ S.hom)) (hUa z) (isLocallyNoetherian_of_isOpenImmersion (U z).ι)
    (J.comap (productMap X (Over.homMk (U z).ι rfl : Over.mk ((U z).ι ≫ S.hom) ⟶ S)))
  refine ⟨F.sup D, fun d hd K _ _ s t => ?_⟩
  let c := IsLocalRing.closedPoint K
  obtain ⟨z, hzF, hxz⟩ : ∃ z ∈ F, t.left c ∈ U z := by
    have hx := hF (Set.mem_univ (t.left c))
    simp only [Set.mem_iUnion] at hx
    obtain ⟨z, hzF, hxz⟩ := hx
    exact ⟨z, hzF, hxz⟩
  have hdz : D z ≤ d := le_trans (Finset.le_sup (f := D) hzF) hd
  have hr : Set.range t.left ⊆ Set.range (U z).ι := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hq : q = c := Subsingleton.elim (α := PrimeSpectrum K) q c
    rw [hq]
    exact hxz
  let t₀ := IsOpenImmersion.lift (U z).ι t.left hr
  have ht₀ : t₀ ≫ (U z).ι = t.left := IsOpenImmersion.lift_fac (U z).ι t.left hr
  let y := t₀ c
  let φ := (U z : Scheme).descResidueField (Scheme.stalkClosedPointTo t₀)
  have hφ : Spec.map φ ≫ (U z : Scheme).fromSpecResidueField y = t₀ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K _ t₀
  let Sz : Over (Spec ↧ℂ) := Over.mk ((U z).ι ≫ S.hom)
  let iz : Sz ⟶ S := Over.homMk (U z).ι rfl
  let Ry : Over (Spec ↧ℂ) := Over.mk ((U z : Scheme).fromSpecResidueField y ≫ Sz.hom)
  let r : Ry ⟶ Sz := Over.homMk ((U z : Scheme).fromSpecResidueField y) rfl
  let v : Over.mk s ⟶ Ry := Over.homMk (Spec.map φ) (by
    change Spec.map φ ≫ (U z : Scheme).fromSpecResidueField y ≫ (U z).ι ≫ S.hom = s
    rw [reassoc_of% hφ, reassoc_of% ht₀]
    exact Over.w t)
  have htv : t = (v ≫ r) ≫ iz := by
    apply Over.OverMorphism.ext
    change t.left = (Spec.map φ ≫ (U z : Scheme).fromSpecResidueField y) ≫ (U z).ι
    rw [hφ, ht₀]
  haveI : Flat iz.left := (inferInstance : Flat (U z).ι)
  have hflatφ : φ.hom.Flat := by
    letI := φ.hom.toAlgebra
    show Module.Flat ((U z : Scheme).residueField y) K
    infer_instance
  haveI : Flat v.left := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflatφ
  have hM : ∀ {Z : Scheme.{0}} (j : Z ⟶ X.left),
      ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)).IsQuasicoherent :=
    fun j => degreeTwist_pullback_isQuasicoherent n d j
  have hAmb := ambientBaseChange_isIso_comp X (projectiveDegreeTwist n d) hM J iz (v ≫ r)
    (ambientBaseChange_isIso_of_flat n d J iz)
    (ambientBaseChange_isIso_comp X (projectiveDegreeTwist n d) hM (J.comap (productMap X iz)) r v
      (hD z d hdz y) (ambientBaseChange_isIso_of_flat n d _ v))
  have key : ∀ t' : Over.mk s ⟶ S, t' = (v ≫ r) ≫ iz →
      IsIso (projectiveFlatteningSectionComparison n J t' d) := by
    rintro _ rfl
    exact sectionComparison_isIso_of_ambient n J _ d hAmb
  exact key t htv

#print axioms projectiveFlattening_fibreSectionsEventually_aux

/-- An isomorphism of modules transports invertibility of the base change map. -/
private theorem baseChangeMap_isIso_of_moduleIso {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) {N N' : X.Modules} (e : N ≅ N')
    (h : IsIso (pushforwardBaseChangeMap p p' a b w N)) :
    IsIso (pushforwardBaseChangeMap p p' a b w N') := by
  have hn := ProjectiveFlatteningFlatStratumProofs.pushforwardBaseChangeMap_naturality p p' a b w e.hom
  haveI : IsIso ((pullback b).map ((pushforward p).map e.hom) ≫
      pushforwardBaseChangeMap p p' a b w N') := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_left ((pullback b).map ((pushforward p).map e.hom)) _

open Limits HodgeLean.Foundations.Curves.Picard.LineBundles in
open HodgeLean.Foundations.Curves.Picard.Families (productMap_comp) in
set_option maxHeartbeats 400000 in
/-- Cancellation along `g`: isomorphisms along `u ≫ g` and along `g` for the family over `S`
give one along `u` for the pulled-back family over `T`. -/
private theorem ambientBaseChange_isIso_cancel (X : Over (Spec ↧ℂ)) (M : X.left.Modules)
    (hM : ∀ {Z : Scheme.{0}} (j : Z ⟶ X.left), ((Scheme.Modules.pullback j).obj M).IsQuasicoherent)
    {S T U : Over (Spec ↧ℂ)} (J : (Product X S).IdealSheafData) (g : T ⟶ S) (u : U ⟶ T)
    (hg : IsIso (pushforwardBaseChangeMap (pullback.snd X.hom S.hom) (pullback.snd X.hom T.hom)
      (productMap X g) g.left (productMap_isPullback X g).w.symm
      ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj M))))
    (hug : IsIso (pushforwardBaseChangeMap (pullback.snd X.hom S.hom) (pullback.snd X.hom U.hom)
      (productMap X (u ≫ g)) (u ≫ g).left (productMap_isPullback X (u ≫ g)).w.symm
      ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj M)))) :
    IsIso (pushforwardBaseChangeMap (pullback.snd X.hom T.hom) (pullback.snd X.hom U.hom)
      (productMap X u) u.left (productMap_isPullback X u).w.symm
      ((Scheme.Modules.pushforward (J.comap (productMap X g)).subschemeι).obj
        ((Scheme.Modules.pullback ((J.comap (productMap X g)).subschemeι ≫
          pullback.fst X.hom T.hom)).obj M))) := by
  let p := pullback.snd X.hom S.hom
  let pT := pullback.snd X.hom T.hom
  let pU := pullback.snd X.hom U.hom
  let ag := productMap X g
  let au := productMap X u
  let K := J.comap ag
  let jS := J.subschemeι ≫ pullback.fst X.hom S.hom
  let jT := K.subschemeι ≫ pullback.fst X.hom T.hom
  let F := (Scheme.Modules.pushforward J.subschemeι).obj ((Scheme.Modules.pullback jS).obj M)
  let L := (Scheme.Modules.pullback jT).obj M
  have wg : pT ≫ g.left = ag ≫ p := (productMap_isPullback X g).w.symm
  have wu : pU ≫ u.left = au ≫ pT := (productMap_isPullback X u).w.symm
  let cg := (J.comapIso ag).hom ≫ pullback.snd ag J.subschemeι
  have hiG : IsPullback K.subschemeι cg ag J.subschemeι := comap_subscheme_isPullback J ag
  have ha : ag ≫ pullback.fst X.hom S.hom = pullback.fst X.hom T.hom := by
    simp [ag, productMap]
  have hj : cg ≫ jS = jT := by
    rw [show cg ≫ jS = (cg ≫ J.subschemeι) ≫ pullback.fst X.hom S.hom from
      (Category.assoc _ _ _).symm, ← hiG.w, Category.assoc, ha]
  haveI hβι := pushforwardBaseChangeMap_isIso_of_affine J.subschemeι K.subschemeι cg ag hiG
    ((Scheme.Modules.pullback jS).obj M) (hM jS)
  let e : (Scheme.Modules.pullback ag).obj F ≅ (Scheme.Modules.pushforward K.subschemeι).obj L :=
    asIso (pushforwardBaseChangeMap J.subschemeι K.subschemeι cg ag hiG.w
      ((Scheme.Modules.pullback jS).obj M)) ≪≫
    (Scheme.Modules.pushforward K.subschemeι).mapIso
      ((Scheme.Modules.pullbackComp cg jS ≪≫ Scheme.Modules.pullbackCongr hj).app M)
  have w'' : pU ≫ (u.left ≫ g.left) = (au ≫ ag) ≫ p := by
    rw [← Category.assoc, wu, Category.assoc, wg, Category.assoc]
  have hcomposite : IsIso (pushforwardBaseChangeMap p pU (au ≫ ag) (u.left ≫ g.left) w'' F) :=
    ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_isIso_of_eq p pU (productMap_comp X u g) rfl _ w'' F hug
  have hp := ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_comp_base p pT pU ag g.left au u.left wg wu F
  dsimp only at hp
  haveI : IsIso ((Scheme.Modules.pullback u.left).map (pushforwardBaseChangeMap p pT ag g.left wg F) ≫
      pushforwardBaseChangeMap pT pU au u.left wu ((Scheme.Modules.pullback ag).obj F) ≫
      (Scheme.Modules.pushforward pU).map ((Scheme.Modules.pullbackComp au ag).hom.app F)) := by
    rw [← hp]
    infer_instance
  haveI : IsIso (pushforwardBaseChangeMap pT pU au u.left wu ((Scheme.Modules.pullback ag).obj F) ≫
      (Scheme.Modules.pushforward pU).map ((Scheme.Modules.pullbackComp au ag).hom.app F)) :=
    IsIso.of_isIso_comp_left
      ((Scheme.Modules.pullback u.left).map (pushforwardBaseChangeMap p pT ag g.left wg F)) _
  have hstep : IsIso (pushforwardBaseChangeMap pT pU au u.left wu
      ((Scheme.Modules.pullback ag).obj F)) :=
    IsIso.of_isIso_comp_right _
      ((Scheme.Modules.pushforward pU).map ((Scheme.Modules.pullbackComp au ag).hom.app F))
  exact baseChangeMap_isIso_of_moduleIso pT pU au u.left wu e hstep

/-- Local freeness of a fixed rank is preserved by pullback. -/
private theorem locallyFreeOfRank_pullback
    {X Y : Scheme.{0}} (g : X ⟶ Y) {k : ℕ} {L : Y.Modules} (hL : f5_IsLocallyFreeOfRank k L) :
    f5_IsLocallyFreeOfRank k ((Scheme.Modules.pullback g).obj L) := by
  intro x
  obtain ⟨U, hu, ⟨e⟩⟩ := hL (g x)
  let V := g ⁻¹ᵁ U
  let j := g.resLE U V le_rfl
  have w : V.ι ≫ g = j ≫ U.ι := (Scheme.Hom.resLE_comp_ι g le_rfl).symm
  let e₀ := (restrictFunctorIsoPullback U.ι).app L
  refine ⟨V, hu, ⟨?_⟩⟩
  exact (restrictFunctorIsoPullback V.ι).app _ ≪≫
    (pullbackComp V.ι g).app L ≪≫ (pullbackCongr w).app L ≪≫
    ((pullbackComp j U.ι).app L).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (e₀.symm ≪≫ e) ≪≫ f5sheaf_pullbackFreeIso j (Fin k)

/-- Local freeness of a fixed rank is invariant under isomorphism. -/
private theorem locallyFreeOfRank_of_iso {X : Scheme.{0}} {k : ℕ} {L L' : X.Modules}
    (e : L ≅ L') (hL : f5_IsLocallyFreeOfRank k L) : f5_IsLocallyFreeOfRank k L' := by
  intro x
  obtain ⟨U, hu, ⟨e'⟩⟩ := hL x
  exact ⟨U, hu, ⟨(restrictFunctor U.ι).mapIso e.symm ≪≫ e'⟩⟩

/-- Local freeness of a fixed rank is local on an open cover. -/
private theorem locallyFreeOfRank_of_openCover {X : Scheme.{0}} {k : ℕ} (L : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      f5_IsLocallyFreeOfRank k ((Scheme.Modules.pullback U.ι).obj L)) :
    f5_IsLocallyFreeOfRank k L := by
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  let y : U.toScheme := ⟨x, hx⟩
  obtain ⟨V, hy, ⟨c⟩⟩ := hU y
  let f := V.ι ≫ U.ι
  let W := f.opensRange
  let e : V.toScheme ≅ W.toScheme := f.isoOpensRange
  have he : e.inv ≫ f = W.ι := by
    rw [← Scheme.Hom.isoOpensRange_hom_ι f, Iso.inv_hom_id_assoc]
  have hxW : x ∈ W := ⟨(⟨y, hy⟩ : V.toScheme), rfl⟩
  refine ⟨W, hxW, ⟨?_⟩⟩
  exact (restrictFunctorIsoPullback W.ι).app L ≪≫ (pullbackCongr he.symm).app L ≪≫
    ((pullbackComp e.inv f).app L).symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso (((pullbackComp V.ι U.ι).app L).symm ≪≫
      ((restrictFunctorIsoPullback V.ι).app _).symm ≪≫ c) ≪≫
    f5sheaf_pullbackFreeIso e.inv (Fin k)

open Limits HodgeLean.Foundations.Curves.Picard.LineBundles in
set_option maxHeartbeats 400000 in
/-- The ambient base change map of a fixed Hilbert family over an affine locally Noetherian base,
in the module form of this file, along any test morphism, from `flatProjectiveTwist_baseChange`. -/
private theorem ambientBaseChange_isIso_of_fixed (n : ℕ) (P : Polynomial ℚ) (D₀ : ℕ)
    (hD₀ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D₀, ∀ (T' : Over (Spec ↧ℂ)) (b : T' ⟶ T),
        IsIso (pushforwardBaseChangeMap (pullback.snd (degreeProjectiveSpace n).hom T.hom)
          (pullback.snd (degreeProjectiveSpace n).hom T'.hom)
          (productMap (degreeProjectiveSpace n) b) b.left
          (productMap_isPullback (degreeProjectiveSpace n) b).w.symm
          ((Scheme.Modules.pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj
            ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
              (projectiveDegreeTwist n d))))))
    (S : Over (Spec ↧ℂ)) [IsAffine S.left] [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hI : IsFixedHilbertFamily (degreeProjectiveSpace n) S (projectiveDegreeTwist n) P I)
    (d : ℕ) (hd : D₀ ≤ d) (T' : Over (Spec ↧ℂ)) (b : T' ⟶ S) :
    IsIso (pushforwardBaseChangeMap (pullback.snd (degreeProjectiveSpace n).hom S.hom)
      (pullback.snd (degreeProjectiveSpace n).hom T'.hom)
      (productMap (degreeProjectiveSpace n) b) b.left
      (productMap_isPullback (degreeProjectiveSpace n) b).w.symm
      ((Scheme.Modules.pushforward I.subschemeι).obj
        ((Scheme.Modules.pullback (I.subschemeι ≫
          pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj (projectiveDegreeTwist n d)))) :=
  baseChangeMap_isIso_of_moduleIso _ _ _ _ _
    ((Scheme.Modules.pushforward I.subschemeι).mapIso
      ((Scheme.Modules.pullbackComp I.subschemeι
        (pullback.fst (degreeProjectiveSpace n).hom S.hom)).app (projectiveDegreeTwist n d)))
    (hD₀ S I hI d hd T' b)

open Limits in
theorem projectiveFlattening_flatTestSectionsEventually_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ))
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D, projectiveFlatteningGeometricComparison n J d ∧
        (IsEmpty T.left ∨ ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) ∧
          f5_IsLocallyFreeOfRank r (projectiveFlatteningSections n J d)) := by
  classical
  let X := degreeProjectiveSpace n
  obtain ⟨D₀, hD₀full⟩ := flatProjectiveTwist_baseChange n P
  have hD₀ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product X T).IdealSheafData),
      IsFixedHilbertFamily X T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D₀, ∀ (T' : Over (Spec ↧ℂ)) (b : T' ⟶ T),
        IsIso (pushforwardBaseChangeMap (Limits.pullback.snd X.hom T.hom)
          (Limits.pullback.snd X.hom T'.hom) (productMap X b) b.left
          (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X b).w.symm
          ((Scheme.Modules.pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj
            ((Scheme.Modules.pullback (Limits.pullback.fst X.hom T.hom)).obj
              (projectiveDegreeTwist n d))))) := by
    intro T _ _ J hJ d hd T' b
    exact ((hD₀full T J hJ d hd).2.2 T' b).1
  have hrank₀ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product X T).IdealSheafData),
      IsFixedHilbertFamily X T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D₀, f5_IsLocallyFreeOfRank ⌊P.eval (d : ℚ)⌋₊
        ((Scheme.Modules.pushforward (Limits.pullback.snd X.hom T.hom)).obj
          ((Scheme.Modules.pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj
            ((Scheme.Modules.pullback (Limits.pullback.fst X.hom T.hom)).obj
              (projectiveDegreeTwist n d))))) := by
    intro T _ _ J hJ d hd
    exact (hD₀full T J hJ d hd).2.1
  let N : ℕ := if h : ∃ N : ℕ, ∀ d ≥ N, ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) then h.choose else 0
  refine ⟨max D₀ N, fun T J hJ d hd => ?_⟩
  have hdD₀ : D₀ ≤ d := le_trans (le_max_left _ _) hd
  have hM : ∀ {Z : Scheme.{0}} (j : Z ⟶ X.left),
      ((Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)).IsQuasicoherent :=
    fun j => degreeTwist_pullback_isQuasicoherent n d j
  -- the local model on an affine open of the test scheme
  have hlocal : ∀ (U : T.left.Opens), IsAffineOpen U →
      let TU : Over (Spec ↧ℂ) := Over.mk (U.ι ≫ T.hom)
      let iU : TU ⟶ T := Over.homMk U.ι rfl
      (∀ (T' : Over (Spec ↧ℂ)) (u : T' ⟶ TU),
        IsIso (pushforwardBaseChangeMap (Limits.pullback.snd X.hom TU.hom)
          (Limits.pullback.snd X.hom T'.hom) (productMap X u) u.left
          (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X u).w.symm
          ((Scheme.Modules.pushforward (J.comap (productMap X iU)).subschemeι).obj
            ((Scheme.Modules.pullback ((J.comap (productMap X iU)).subschemeι ≫
              Limits.pullback.fst X.hom TU.hom)).obj (projectiveDegreeTwist n d))))) ∧
      f5_IsLocallyFreeOfRank ⌊P.eval (d : ℚ)⌋₊
        (projectiveFlatteningSections n (J.comap (productMap X iU)) d) := by
    intro U hU TU iU
    haveI : IsAffine TU.left := hU
    obtain ⟨S, hS, hSn, g, I, hI, hIJ⟩ := projectiveFlattening_descendFixedFamily n P TU
      (J.comap (productMap X iU)) (fixedHilbertFamily_comap iU hJ)
    haveI := hS
    haveI := hSn
    have hβ := ambientBaseChange_isIso_of_fixed n P D₀ hD₀ S I hI d hdD₀
    rw [← hIJ]
    refine ⟨fun T' u => ambientBaseChange_isIso_cancel X (projectiveDegreeTwist n d) hM I g u
      (hβ TU g) (hβ T' (u ≫ g)), ?_⟩
    haveI := sectionComparison_isIso_of_ambient n I g d (hβ TU g)
    have hrI : f5_IsLocallyFreeOfRank ⌊P.eval (d : ℚ)⌋₊ (projectiveFlatteningSections n I d) :=
      locallyFreeOfRank_of_iso
        ((Scheme.Modules.pushforward (Limits.pullback.snd X.hom S.hom)).mapIso
          ((Scheme.Modules.pushforward I.subschemeι).mapIso
            ((Scheme.Modules.pullbackComp I.subschemeι (Limits.pullback.fst X.hom S.hom)).app
              (projectiveDegreeTwist n d))) ≪≫
          (Scheme.Modules.pushforwardComp I.subschemeι (Limits.pullback.snd X.hom S.hom)).app _)
        (hrank₀ S I hI d hdD₀)
    exact locallyFreeOfRank_of_iso (asIso (projectiveFlatteningSectionComparison n I g d))
      (locallyFreeOfRank_pullback g.left hrI)
  refine ⟨fun K _ _ s t => ?_, ?_⟩
  · -- geometric comparison
    let c := IsLocalRing.closedPoint K
    obtain ⟨U, hU, hxU⟩ : ∃ U : T.left.Opens, IsAffineOpen U ∧ t.left c ∈ U := by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        T.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (t.left c)) isOpen_univ
      exact ⟨U, hU, hxU⟩
    have hr : Set.range t.left ⊆ Set.range U.ι := by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hq : q = c := Subsingleton.elim (α := PrimeSpectrum K) q c
      rw [hq]
      exact hxU
    let TU : Over (Spec ↧ℂ) := Over.mk (U.ι ≫ T.hom)
    let iU : TU ⟶ T := Over.homMk U.ι rfl
    let t₀ := IsOpenImmersion.lift U.ι t.left hr
    have ht₀ : t₀ ≫ U.ι = t.left := IsOpenImmersion.lift_fac U.ι t.left hr
    let v : Over.mk s ⟶ TU := Over.homMk t₀ (by
      change t₀ ≫ U.ι ≫ T.hom = s
      rw [reassoc_of% ht₀]
      exact Over.w t)
    have htv : t = v ≫ iU := Over.OverMorphism.ext ht₀.symm
    haveI : Flat iU.left := (inferInstance : Flat U.ι)
    have hAmb := ambientBaseChange_isIso_comp X (projectiveDegreeTwist n d) hM J iU v
      (ambientBaseChange_isIso_of_flat n d J iU) ((hlocal U hU).1 _ v)
    have key : ∀ t' : Over.mk s ⟶ T, t' = v ≫ iU →
        IsIso (projectiveFlatteningSectionComparison n J t' d) := by
      rintro _ rfl
      exact sectionComparison_isIso_of_ambient n J _ d hAmb
    exact key t htv
  · -- local freeness of rank `P(d)`
    rcases isEmpty_or_nonempty T.left with hE | ⟨⟨x₀⟩⟩
    · exact Or.inl hE
    right
    let κ := T.left.residueField x₀
    let K := AlgebraicClosure κ
    let φ : κ ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap κ K)
    let s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ :=
      Spec.map φ ≫ T.left.fromSpecResidueField x₀ ≫ T.hom
    let t : Over.mk s ⟶ T := Over.homMk (Spec.map φ ≫ T.left.fromSpecResidueField x₀)
      (Category.assoc _ _ _)
    have hpoly : ∃ N : ℕ, ∀ d ≥ N, ∃ r : ℕ, (r : ℚ) = P.eval (d : ℚ) := by
      obtain ⟨N', hN'⟩ := hJ.2.2.2.2 K s t
      exact ⟨N', fun d hd => ⟨_, (hN' d hd).2⟩⟩
    have hdN : hpoly.choose ≤ d := by
      have h1 : N = hpoly.choose := dif_pos hpoly
      exact h1 ▸ le_trans (le_max_right _ _) hd
    obtain ⟨r, hr⟩ := hpoly.choose_spec d hdN
    refine ⟨r, hr, ?_⟩
    have hfl : ⌊P.eval (d : ℚ)⌋₊ = r := by
      rw [← hr, Nat.floor_natCast]
    rw [← hfl]
    refine locallyFreeOfRank_of_openCover _ fun x => ?_
    obtain ⟨U, hU, hxU⟩ : ∃ U : T.left.Opens, IsAffineOpen U ∧ x ∈ U := by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        T.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact ⟨U, hU, hxU⟩
    refine ⟨U, hxU, ?_⟩
    let TU : Over (Spec ↧ℂ) := Over.mk (U.ι ≫ T.hom)
    let iU : TU ⟶ T := Over.homMk U.ι rfl
    haveI : Flat iU.left := (inferInstance : Flat U.ι)
    haveI := sectionComparison_isIso_of_ambient n J iU d (ambientBaseChange_isIso_of_flat n d J iU)
    exact locallyFreeOfRank_of_iso (asIso (projectiveFlatteningSectionComparison n J iU d)).symm
      (hlocal U hU).2

#print axioms projectiveFlattening_flatTestSectionsEventually_aux

end ProjectiveFlatteningRanksProofs

end HodgeLean.Foundations.Library.Hilbert
