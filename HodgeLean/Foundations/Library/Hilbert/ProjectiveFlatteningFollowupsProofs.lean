module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGenericStrata
import HodgeLean.Foundations.Curves.Picard.Families.PullbackHelpers
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedBaseChange
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksSteps
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningImmersionSteps
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningFollowupsProofs

/-- An isomorphism is one once it equals a composite of isomorphisms. -/
private theorem isIso_of_eq_isIso {C : Type*} [Category C] {A B : C} {f g : A ⟶ B}
    (h : f = g) [IsIso g] : IsIso f := by
  rw [h]
  infer_instance

/-- B6 from its closed half: an immersion `g` of affine bases is the open immersion
`Scheme.Hom.toImage` onto its scheme-theoretic image followed by the closed immersion
`Scheme.Hom.imageι`; the comparison along the closed immersion is invertible in high twist
(`projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion`), the comparison along the
open immersion is invertible for every quasi-coherent module
(`pushforwardBaseChangeMap_isIso_of_isOpenImmersion`), and the comparison along `g` is their
composite (`ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_comp_base`). -/
theorem projectiveFlattening_ambientBaseChangeEventually_of_stratum_aux
    (n : ℕ) {S T : Over (Spec ↧ℂ)}
    [IsAffine S.left] [IsLocallyNoetherian S.left]
    [IsAffine T.left] [IsLocallyNoetherian T.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (g : T ⟶ S) [IsImmersion g.left] :
    ∃ D : ℕ, ∀ d ≥ D,
      let X := degreeProjectiveSpace n
      let p := Limits.pullback.snd X.hom S.hom
      let q := Limits.pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ Limits.pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      IsIso (Scheme.Modules.pushforwardBaseChangeMap p q (productMap X g) g.left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm F) := by
  haveI : QuasiCompact g.left := inferInstance
  let Z : Over (Spec ↧ℂ) := Over.mk (g.left.imageι ≫ S.hom)
  let c : Z ⟶ S := Over.homMk g.left.imageι rfl
  have hoW : g.left.toImage ≫ Z.hom = T.hom := by
    change g.left.toImage ≫ g.left.imageι ≫ S.hom = T.hom
    rw [Scheme.Hom.toImage_imageι_assoc]
    exact Over.w g
  let o : T ⟶ Z := Over.homMk g.left.toImage hoW
  have hoc : o ≫ c = g := Over.OverMorphism.ext (Scheme.Hom.toImage_imageι g.left)
  haveI : IsClosedImmersion c.left := inferInstanceAs (IsClosedImmersion g.left.imageι)
  haveI : IsOpenImmersion o.left := inferInstanceAs (IsOpenImmersion g.left.toImage)
  obtain ⟨D, hD⟩ := projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion n J c
  refine ⟨D, fun d hd => ?_⟩
  have hc := hD d hd
  dsimp only at hc ⊢
  letI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  letI : IsProjective (Limits.pullback.snd (degreeProjectiveSpace n).hom Z.hom) :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  letI : IsProper (Limits.pullback.snd (degreeProjectiveSpace n).hom Z.hom) :=
    IsProjective.isProper
  letI : ((Scheme.Modules.pullback (productMap (degreeProjectiveSpace n) c)).obj
      ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫
          Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
            (projectiveDegreeTwist n d)))).IsQuasicoherent :=
    (ProjectiveFlatteningImmersionSteps.ambientTwist_pullback_isQuasicoherent n d J
      (productMap (degreeProjectiveSpace n) c)).2
  haveI ho : IsIso (Scheme.Modules.pushforwardBaseChangeMap
      (Limits.pullback.snd (degreeProjectiveSpace n).hom Z.hom)
      (Limits.pullback.snd (degreeProjectiveSpace n).hom T.hom)
      (productMap (degreeProjectiveSpace n) o) o.left
      (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
        (degreeProjectiveSpace n) o).w.symm
      ((Scheme.Modules.pullback (productMap (degreeProjectiveSpace n) c)).obj
        ((Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫
            Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
              (projectiveDegreeTwist n d))))) :=
    pushforwardBaseChangeMap_isIso_of_isOpenImmersion _ _ _ o.left
      (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
        (degreeProjectiveSpace n) o) _
  have hp := ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_comp_base
    (Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom)
    (Limits.pullback.snd (degreeProjectiveSpace n).hom Z.hom)
    (Limits.pullback.snd (degreeProjectiveSpace n).hom T.hom)
    (productMap (degreeProjectiveSpace n) c) c.left (productMap (degreeProjectiveSpace n) o) o.left
    (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
      (degreeProjectiveSpace n) c).w.symm
    (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
      (degreeProjectiveSpace n) o).w.symm
    ((Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback (J.subschemeι ≫
        Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
          (projectiveDegreeTwist n d)))
  dsimp only at hp
  have h' := isIso_of_eq_isIso hp
  have hcomp := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ h'
  have ha : productMap (degreeProjectiveSpace n) o ≫ productMap (degreeProjectiveSpace n) c =
      productMap (degreeProjectiveSpace n) g :=
    (HodgeLean.Foundations.Curves.Picard.Families.productMap_comp
      (degreeProjectiveSpace n) o c).symm.trans
        (congrArg (productMap (degreeProjectiveSpace n)) hoc)
  have hb : o.left ≫ c.left = g.left := congrArg (fun h : T ⟶ S => h.left) hoc
  exact ProjectiveFlatteningImmersionSteps.pushforwardBaseChangeMap_isIso_of_eq _ _ ha hb _ _ _
    hcomp

#print axioms projectiveFlattening_ambientBaseChangeEventually_of_stratum_aux

theorem projectiveFlattening_exists_finite_reduced_affine_flat_strata_aux
    (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ (m : ℕ) (T : Fin m → Over (Spec ↧ℂ)) (g : ∀ i, T i ⟶ S),
      (∀ i, IsAffine (T i).left ∧ IsLocallyNoetherian (T i).left ∧
        IsReduced (T i).left ∧ IsImmersion (g i).left ∧
        Flat ((J.comap (productMap (degreeProjectiveSpace n) (g i))).subschemeι ≫
          Limits.pullback.snd (degreeProjectiveSpace n).hom (T i).hom)) ∧
      ∀ x : S.left, ∃ (i : Fin m) (y : (T i).left), (g i).left y = x := by
  classical
  haveI : IsNoetherian S.left := {}
  let Q : Set S.left → Prop := fun W => ∃ (T : Over (Spec ↧ℂ)) (g : T ⟶ S),
      (IsAffine T.left ∧ IsLocallyNoetherian T.left ∧ IsReduced T.left ∧ IsImmersion g.left ∧
        Flat ((J.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
          Limits.pullback.snd (degreeProjectiveSpace n).hom T.hom)) ∧
      W ⊆ Set.range g.left
  have hQ : ∀ Z : Set S.left, IsClosed Z → IsIrreducible Z → ∃ W ⊆ Z, W.Nonempty ∧
      IsOpen (Subtype.val ⁻¹' W : Set Z) ∧ Q W := by
    intro Z hZc hZirr
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hZc⟩ : TopologicalSpace.Closeds S.left)
    have hsupp : (I.support : Set S.left) = Z :=
      Scheme.IdealSheafData.coe_support_vanishingIdeal _
    have hrange : Set.range I.subschemeι = Z := by
      rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
    haveI : IsReduced I.subscheme :=
      ProjectiveFlatteningGenericStrata.vanishingIdeal_subscheme_isReduced _
    haveI : IrreducibleSpace I.subscheme := by
      change IrreducibleSpace (I.support : Set S.left)
      rw [hsupp]
      exact Subtype.irreducibleSpace hZirr
    haveI : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
    haveI : IsLocallyNoetherian I.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
    let S' : Over (Spec ↧ℂ) := Over.mk (I.subschemeι ≫ S.hom)
    let gZ : S' ⟶ S := Over.homMk I.subschemeι rfl
    haveI : IsIntegral S'.left := inferInstanceAs (IsIntegral I.subscheme)
    haveI : IsLocallyNoetherian S'.left := inferInstanceAs (IsLocallyNoetherian I.subscheme)
    obtain ⟨U, hUne, hUaff, hflat⟩ :=
      projectiveFlattening_exists_affine_flat_open_of_integral n
        (J.comap (productMap (degreeProjectiveSpace n) gZ))
    let T : Over (Spec ↧ℂ) := Over.mk (U.ι ≫ S'.hom)
    let g₁ : T ⟶ S' := Over.homMk U.ι rfl
    let g : T ⟶ S := g₁ ≫ gZ
    have hemb := I.subschemeι.isClosedEmbedding
    let Us : Set I.subscheme := (U : Set S'.left)
    obtain ⟨O, hO, hOU⟩ : ∃ O : Set S.left, IsOpen O ∧ I.subschemeι ⁻¹' O = Us :=
      hemb.isInducing.isOpen_iff.mp U.isOpen
    refine ⟨I.subschemeι '' Us, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, -, rfl⟩
      rw [← hrange]
      exact ⟨u, rfl⟩
    · exact hUne.image _
    · have heq : (Subtype.val ⁻¹' (I.subschemeι '' Us) : Set Z) =
          Subtype.val ⁻¹' O := by
        ext ⟨z, hz⟩
        constructor
        · rintro ⟨u, hu, hzu⟩
          change z ∈ O
          have hzu' : I.subschemeι u = z := hzu
          rw [← hzu']
          change u ∈ I.subschemeι ⁻¹' O
          rw [hOU]
          exact hu
        · intro hzO
          change z ∈ O at hzO
          rw [← hrange] at hz
          obtain ⟨u, rfl⟩ := hz
          refine ⟨u, ?_, rfl⟩
          change u ∈ Us
          rw [← hOU]
          exact hzO
      rw [heq]
      exact hO.preimage continuous_subtype_val
    · refine ⟨T, g, ⟨hUaff, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact isLocallyNoetherian_of_isOpenImmersion U.ι
      · exact isReduced_of_isOpenImmersion U.ι
      · change IsImmersion (U.ι ≫ I.subschemeι)
        infer_instance
      · have hcomp := HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp
          (degreeProjectiveSpace n) g₁ gZ J
        rw [show g = g₁ ≫ gZ from rfl, hcomp]
        exact hflat
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨⟨u, hu⟩, ?_⟩
        change I.subschemeι (U.ι ⟨u, hu⟩) = I.subschemeι u
        rfl
  obtain ⟨m, W, hW, hcov⟩ := exists_finite_locallyClosed_cover_of_generic Q hQ
  choose T g hprops hsub using fun i => (hW i).2
  refine ⟨m, T, g, hprops, ?_⟩
  intro x
  have hx : x ∈ ⋃ i, W i := by
    rw [hcov]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := hsub i hi
  exact ⟨i, y, hy⟩

#print axioms projectiveFlattening_exists_finite_reduced_affine_flat_strata_aux

end ProjectiveFlatteningFollowupsProofs

end HodgeLean.Foundations.Library.Hilbert
