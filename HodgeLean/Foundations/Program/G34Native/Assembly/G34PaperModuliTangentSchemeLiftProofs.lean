module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSchemeLiftDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSchemeLiftCoordinates
import HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportPoints
import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTools
import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameCarrierTheta
import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyGroup
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLift
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Defs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLine
import HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs
import HodgeLean.Foundations.Library.Families.WeilModuliU6aDescentProofs
import HodgeLean.Foundations.Library.Families.StructureCechProduct
import HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroPicard
import HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroSymmetricSquare
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_comp_translate_eq_mul
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_translate_mul
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroRelTangent
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleFrameIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Artinian.Module

/-! # Proof targets for the marked first-order lift and its graph coordinates -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped MonoidalCategory TensorProduct
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift

open G34PaperModuliTangentGraph G34PaperModuliTangentSupport
open AbelianDeformCohomology (CechPullback structureCech structureSections)
open AbelianDeformPolarisation (Lie tangentPoint TranslationCocycle)
open AbelianDeformTwistHandoff (TwistClosedFibre)
open HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel
open Stacks.CategoryTheory.CechComplex (inter interMap inter_eq_iInf)
open WeilModuliSmallLiftAxisH1 (IsStructureCechCocycle IsStructureCechCoboundary
  StructureH1 structureCechCocycles structureH1Pullback)
open WeilModuliSmallLiftRosatiRigid (OneCochain restrictSection)
open TopologicalSpace

variable {a b : ℤ} {sig d n : ℕ}

set_option maxHeartbeats 400000 in
theorem exists_pointedWeilPair_of_schemeLift_aux
    (hn : 3 ≤ n) (u : WeilPairWithoutTheta a b sig d n ℂ) : MarkedWeilSchemeLiftExistence u := by
  intro V _ _ _ _ _ x
  let R := TrivSqZeroExt ℂ V
  let π := TrivSqZeroExt.fstHom ℂ ℂ V
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  let coords : (ℂ × V) →ₗ[ℂ] R :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  haveI : Module.Finite ℂ R :=
    Module.Finite.of_surjective coords fun z ↦ ⟨(z.fst, z.snd), TrivSqZeroExt.ext rfl rfl⟩
  letI : IsLocalRing R := SquareZero.isLocalRing ℂ V
  letI : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  have hmax : IsLocalRing.maximalIdeal R = TrivSqZeroExt.kerIdeal ℂ V := by
    ext z
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit z ↔ z.fst = 0
    exact (not_congr (TrivSqZeroExt.isUnit_iff_isUnit_fst.trans isUnit_iff_ne_zero)).trans not_ne_iff
  have hsmall : RingHom.ker π.toRingHom * IsLocalRing.maximalIdeal R = ⊥ := by
    rw [hmax]
    exact (pow_two (TrivSqZeroExt.kerIdeal ℂ V)).symm.trans (TrivSqZeroExt.kerIdeal_sq ℂ V)
  obtain ⟨L, hL, hline⟩ := x.line
  obtain ⟨j, hjbase, hjmark⟩ := x.generator
  have hlineIso : Nonempty ((Scheme.Modules.pullback x.mark).obj L ≅ u.1.val.pol) :=
    ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field u.1.val.f hline
  obtain ⟨X, e, he, hsym, hcompare⟩ :=
    exists_symmetric_polarisedAbelianScheme_of_smallLift hn R ℂ π hπ hsmall u.1.val
      u.2.symmetric x.Y x.f x.mark x.fibre x.smooth x.proper L hL hlineIso
  have hjover : (e.inv ≫ j ≫ e.hom) ≫ X.f = X.f := by
    calc
      _ = e.inv ≫ x.f := by simp only [Category.assoc, he, hjbase]
      _ = _ := by rw [← he, Iso.inv_hom_id_assoc]
  have hj : u.2.act ⟨0, 1⟩ ≫ (x.mark ≫ e.hom) =
      (x.mark ≫ e.hom) ≫ (e.inv ≫ j ≫ e.hom) := by
    rw [← Category.assoc, hjmark]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨w, hw⟩ := exists_weilStructure_of_order_generator_smallLift a b R ℂ π hπ hsmall
    X u.1.val u.2 (x.mark ≫ e.hom) hcompare hsym (e.inv ≫ j ≫ e.hom) hjover hj
  let v : PointedWeilPairs u V := ⟨⟨⟨X, trivial⟩, w⟩, x.mark ≫ e.hom, hcompare, hw⟩
  have hchosen : IsLocalPullbackHom (SquareZero.basePoint ℂ V) X u.1.val
      (toMarkedWeilSchemeLift v).mark := v.2.choose_spec.1
  have hmark : (toMarkedWeilSchemeLift v).mark = x.mark ≫ e.hom :=
    isLocalPullbackHom_unique hn π.toRingHom
      (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn) hchosen hcompare
  refine ⟨v, e.symm, ?_, ?_⟩
  · change e.inv ≫ x.f = X.f
    rw [← he, Iso.inv_hom_id_assoc]
  · change (toMarkedWeilSchemeLift v).mark ≫ e.inv = x.mark
    calc
      _ = (x.mark ≫ e.hom) ≫ e.inv :=
        congrArg (fun t : u.1.val.A ⟶ X.A ↦ t ≫ e.inv) hmark
      _ = x.mark ≫ e.hom ≫ e.inv := Category.assoc x.mark e.hom e.inv
      _ = x.mark ≫ 𝟙 x.Y := congrArg (fun t : x.Y ⟶ x.Y ↦ x.mark ≫ t) e.hom_inv_id
      _ = x.mark := Category.comp_id x.mark

set_option maxHeartbeats 400000 in
/-- Subtract the image of the source zero section. Its reduction is zero, so the
translation preserves the specified special-fibre comparison. -/
private theorem normalizeMarkedSchemeIso
    {R K : Type} [CommRing R] [CommRing K]
    {g : ℕ} {X Y : PolarisedAbelianScheme g d n R} {Z : PolarisedAbelianScheme g d n K}
    {s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)}
    {cx : Z.A ⟶ X.A} {cy : Z.A ⟶ Y.A}
    (hx : IsLocalPullbackHom s X Z cx) (hy : IsLocalPullbackHom s Y Z cy)
    (e : X.A ≅ Y.A) (he : e.hom ≫ Y.f = X.f) (hm : cx ≫ e.hom = cy) :
    ∃ e' : X.A ≅ Y.A, e'.hom ≫ Y.f = X.f ∧ cx ≫ e'.hom = cy ∧
      (X.L.one (𝟙 _)).1 ≫ e'.hom = (Y.L.one (𝟙 _)).1 := by
  let p : SchemeHomOver (𝟙 _) Y.f :=
    ⟨(X.L.one (𝟙 _)).1 ≫ e.hom, by
      rw [Category.assoc, he]
      exact (X.L.one (𝟙 _)).2⟩
  let pInv := Y.L.inv (𝟙 _) p
  have hp : GoodReductionJacobian.schemeHomOverComp s (Category.comp_id s) p = Y.L.one s := by
    apply Subtype.ext
    change s ≫ (X.L.one (𝟙 _)).1 ≫ e.hom = (Y.L.one s).1
    have hxone := congrArg Subtype.val (X.L.one_natural (𝟙 _) s s (Category.comp_id s))
    have hxone' : (Z.L.one (𝟙 _)).1 ≫ cx = (X.L.one s).1 :=
      (one_comp_of_isLocalPullbackHom hx (𝟙 _)).trans (one_val_congr X.L (Category.id_comp s))
    have hyone : (Z.L.one (𝟙 _)).1 ≫ cy = (Y.L.one s).1 :=
      (one_comp_of_isLocalPullbackHom hy (𝟙 _)).trans (one_val_congr Y.L (Category.id_comp s))
    calc
      s ≫ (X.L.one (𝟙 _)).1 ≫ e.hom = (X.L.one s).1 ≫ e.hom :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun k : Spec (CommRingCat.of K) ⟶ X.A ↦ k ≫ e.hom) hxone)
      _ = (Z.L.one (𝟙 _)).1 ≫ cy := by rw [← hxone', Category.assoc, hm]
      _ = (Y.L.one s).1 := hyone
  have hpInv : GoodReductionJacobian.schemeHomOverComp s (Category.comp_id s) pInv = Y.L.one s := by
    have h := Y.L.mul_natural (𝟙 _) s s (Category.comp_id s) pInv p
    rw [Y.L.inv_mul_cancel, Y.L.one_natural, hp, Y.L.mul_one] at h
    exact h.symm
  let t : Y.A ≅ Y.A :=
    { hom := Y.L.translate pInv
      inv := Y.L.translate p
      hom_inv_id := by rw [← Y.L.translate_mul, Y.L.inv_mul_cancel, Y.L.translate_one]
      inv_hom_id := by rw [← Y.L.translate_mul, Y.L.mul_inv_cancel, Y.L.translate_one] }
  have hfixed : cy ≫ t.hom = cy := by
    let c : SchemeHomOver (Z.f ≫ s) Y.f := ⟨cy, hy.choose.w⟩
    change c.1 ≫ Y.L.translate pInv = c.1
    rw [Y.L.comp_translate_eq_mul]
    have hrest : GoodReductionJacobian.schemeHomOverComp (Z.f ≫ s) (Category.comp_id _) pInv =
        Y.L.one (Z.f ≫ s) := by
      calc
        _ = GoodReductionJacobian.schemeHomOverComp Z.f rfl
              (GoodReductionJacobian.schemeHomOverComp s (Category.comp_id s) pInv) := by
          apply Subtype.ext
          exact Category.assoc _ _ _
        _ = _ := by rw [hpInv, Y.L.one_natural]
    rw [hrest, Y.L.mul_one]
  refine ⟨e.trans t, ?_, ?_, ?_⟩
  · change (e.hom ≫ Y.L.translate pInv) ≫ Y.f = X.f
    rw [Category.assoc, Y.L.translate_over, he]
  · change cx ≫ e.hom ≫ t.hom = cy
    rw [← Category.assoc, hm, hfixed]
  · change (X.L.one (𝟙 _)).1 ≫ e.hom ≫ Y.L.translate pInv = (Y.L.one (𝟙 _)).1
    rw [← Category.assoc]
    change p.1 ≫ Y.L.translate pInv = (Y.L.one (𝟙 _)).1
    rw [Y.L.comp_translate_eq_mul]
    have hid : GoodReductionJacobian.schemeHomOverComp (𝟙 _) (Category.comp_id _) pInv = pInv :=
      Subtype.ext (Category.id_comp _)
    rw [hid, Y.L.mul_inv_cancel]

set_option maxHeartbeats 400000 in
theorem pointedWeilPair_iso_of_schemeLift_iso_aux
    (hn : 3 ≤ n) (u : WeilPairWithoutTheta a b sig d n ℂ) : MarkedWeilSchemeLiftUniqueness u := by
  intro V _ _ _ _ _ v w h
  let X := v.1.1.val
  let Y := w.1.1.val
  let v₀ : u.1.val.A ⟶ X.A := v.2.choose
  let w₀ : u.1.val.A ⟶ Y.A := w.2.choose
  let s := SquareZero.basePoint ℂ V
  let R := TrivSqZeroExt ℂ V
  letI : IsLocalRing R := SquareZero.isLocalRing ℂ V
  let π : R →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hπsq : RingHom.ker π ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq ℂ V
  have hv : IsLocalPullbackHom s X u.1.val v₀ := v.2.choose_spec.1
  have hw : IsLocalPullbackHom s Y u.1.val w₀ := w.2.choose_spec.1
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨f, hf, hmark, hzero⟩ := normalizeMarkedSchemeIso hv hw e he hm
  let φ : SchemeHomOver X.f Y.f := ⟨f.hom, hf⟩
  have hmul (T : Scheme.{0}) (t : T ⟶ SquareZero.spec ℂ V) (p q : SchemeHomOver t X.f) :
      NeronModelInfra.schemeHomOverComp (X.L.mul t p q) φ =
        Y.L.mul t (NeronModelInfra.schemeHomOverComp p φ)
          (NeronModelInfra.schemeHomOverComp q φ) :=
    X.bundle.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one Y.bundle X.L Y.L φ
      (Subtype.ext hzero) t p q
  refine ⟨f, ?_, ?_⟩
  · have hpb : IsPullback f.hom X.f Y.f (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨hf.trans (Category.comp_id _).symm⟩
    refine ⟨hpb, ?_, ?_, ?_⟩
    · intro T t p q
      refine (congrArg Subtype.val (hmul T t p q)).trans ?_
      exact WeilModuliU6aDescentProofs.mul_coe_congr Y.L (Category.comp_id t).symm rfl rfl
    · intro i
      rw [Category.id_comp]
      have hsb : IsPullback s (𝟙 _) (𝟙 _) s := IsPullback.of_id_snd
      have ⟨hs, hssq⟩ := WeilModuliSmallLiftSymmetricLine.closedImmersion_and_square_zero_ker
        π hπ hπsq hsb
      letI := hs
      have hnR : IsUnit (n : R) := by
        rw [← map_natCast (algebraMap ℂ R) n]
        exact (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn).map (algebraMap ℂ R)
      letI := Y.L.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing Y.comm n hnR
      apply FormallyUnramified.hom_ext s ⟨2, (pow_two s.ker).trans hssq⟩ (Y.L.schemeNsmul n)
      · calc
          s ≫ ((X.P i).1 ≫ f.hom) = ((u.1.val.P i).1 ≫ v₀) ≫ f.hom :=
            (Category.assoc _ _ _).symm.trans
              (congrArg (fun m : Spec (CommRingCat.of ℂ) ⟶ X.A ↦ m ≫ f.hom)
                (hv.choose_spec.2.1 i).symm)
          _ = s ≫ (Y.P i).1 := by rw [Category.assoc, hmark, hw.choose_spec.2.1 i]
      · let p := NeronModelInfra.schemeHomOverComp (X.P i) φ
        have hpres (k : ℕ) :
            Y.L.nsmul (𝟙 _) k p =
              NeronModelInfra.schemeHomOverComp (X.L.nsmul (𝟙 _) k (X.P i)) φ := by
          induction k with
          | zero =>
            simp only [GoodReductionJacobian.RelativeGroupLaw.nsmul_zero]
            exact Subtype.ext hzero.symm
          | succ k ih =>
            simp only [GoodReductionJacobian.RelativeGroupLaw.nsmul_succ, ih]
            exact (hmul _ _ _ _).symm
        have hPn : Y.L.nsmul (𝟙 _) n p = Y.L.one (𝟙 _) :=
          (hpres n).trans (by rw [X.P_torsion i]; exact Subtype.ext hzero)
        calc
          p.1 ≫ Y.L.schemeNsmul n = (Y.L.nsmul (𝟙 _) n p).1 :=
            (Y.L.coe_nsmul_eq_comp_schemeNsmul _ n p).symm
          _ = (Y.L.nsmul (𝟙 _) n (Y.P i)).1 :=
            congrArg Subtype.val (hPn.trans (Y.P_torsion i).symm)
          _ = (Y.P i).1 ≫ Y.L.schemeNsmul n := Y.L.coe_nsmul_eq_comp_schemeNsmul _ n _
    · obtain ⟨eX⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field u.1.val.f
        hv.choose_spec.2.2
      obtain ⟨eY⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field u.1.val.f
        hw.choose_spec.2.2
      have hpol₀ : Nonempty ((Scheme.Modules.pullback v₀).obj X.pol ≅
          (Scheme.Modules.pullback v₀).obj ((Scheme.Modules.pullback f.hom).obj Y.pol)) :=
        ⟨eX ≪≫ eY.symm ≪≫ (Scheme.Modules.pullbackCongr hmark.symm).app Y.pol ≪≫
          ((Scheme.Modules.pullbackComp v₀ f.hom).app Y.pol).symm⟩
      have ⟨hc, hcsq⟩ := WeilModuliSmallLiftSymmetricLine.closedImmersion_and_square_zero_ker
        π hπ hπsq hv.choose
      letI := hc
      have hunit := WeilModuliSmallLiftSymmetricLine.globalUnits_surjective_of_base_pullback
        π hπ u.1.val.bundle hv.choose
      let M := (Scheme.Modules.pullback f.hom).obj Y.pol
      have hpbId : IsPullback f.hom X.f Y.f (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
        rw [CommRingCat.ofHom_id, Spec.map_id]
        exact hpb
      have hsymX : Polarisation.IsSymmetric X.f X.L X.pol := v.1.2.symmetric
      have hsymM : Polarisation.IsSymmetric X.f X.L M := by
        refine Polarisation.IsSymmetric.pullback_of_isPullback (RingHom.id R) hpbId Y.L X.L
          (fun t p q ↦ ?_) Y.pol w.1.2.symmetric
        refine (congrArg Subtype.val (hmul _ t p q)).trans ?_
        exact WeilModuliU6aDescentProofs.mul_coe_congr Y.L
          (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]) rfl rfl
      have hM : Scheme.Modules.IsInvertible M := Y.pol_isInvertible.pullback f.hom
      have hsq : Nonempty (X.pol ⊗ X.pol ≅ M ⊗ M) :=
        WeilModuliSquareZeroSymmetricSquare.tensor_square_iso_of_symmetric_lifts
          X v₀ hv.choose X.pol M X.pol_isInvertible hM hsymX hsymM hpol₀
      obtain ⟨ePol⟩ := WeilModuliSquareZeroPicard.iso_of_tensor_square_iso_of_square_zero
        (X.f ≫ SquareZero.toBase ℂ V) v₀ hcsq hunit X.pol M X.pol_isInvertible hM hpol₀ hsq
      exact locIsoOnBase_of_iso X.f ePol.symm
  · intro j
    have hnil := WeilModuliU5Proofs.isNilpotent_of_ker_sq π hπsq
    have hinv : f.inv ≫ X.f = Y.f := by rw [← hf, Iso.inv_hom_id_assoc]
    have hleft' : (v.1.2.act j ≫ f.hom ≫ f.inv) ≫ X.f = X.f := by
      rw [Category.assoc, Category.assoc, hinv, hf, v.1.2.act_over j]
    have hright' : (f.hom ≫ w.1.2.act j ≫ f.inv) ≫ X.f = X.f := by
      rw [Category.assoc, Category.assoc, hinv, w.1.2.act_over j, hf]
    have ha := WeilModuliU5Proofs.one_comp_eq_of_hom X.L _ _ (v.1.2.act_hom j)
    have hb := WeilModuliU5Proofs.one_comp_eq_of_hom Y.L _ _ (w.1.2.act_hom j)
    have hon :
        (X.L.one (𝟙 _)).1 ≫ (v.1.2.act j ≫ f.hom ≫ f.inv) =
          (X.L.one (𝟙 _)).1 ≫ (f.hom ≫ w.1.2.act j ≫ f.inv) := by
      simp only [← Category.assoc, ha, hzero, hb]
    have hred :
        v₀ ≫ (v.1.2.act j ≫ f.hom ≫ f.inv) = v₀ ≫ (f.hom ≫ w.1.2.act j ≫ f.inv) := by
      have hvj : u.2.act j ≫ v₀ = v₀ ≫ v.1.2.act j := v.2.choose_spec.2 j
      have hwj : u.2.act j ≫ w₀ = w₀ ≫ w.1.2.act j := w.2.choose_spec.2 j
      have hcomp : (v₀ ≫ v.1.2.act j) ≫ f.hom = (v₀ ≫ f.hom) ≫ w.1.2.act j := by
        calc
          _ = (u.2.act j ≫ v₀) ≫ f.hom :=
            congrArg (fun m : u.1.val.A ⟶ X.A ↦ m ≫ f.hom) hvj.symm
          _ = u.2.act j ≫ w₀ := by rw [Category.assoc, hmark]
          _ = _ := hwj.trans (congrArg (fun m : u.1.val.A ⟶ Y.A ↦ m ≫ w.1.2.act j) hmark.symm)
      simpa only [← Category.assoc] using congrArg (fun m : u.1.val.A ⟶ Y.A ↦ m ≫ f.inv) hcomp
    have hacts := X.bundle.eq_of_one_comp_eq_one_comp_of_isPullback_of_comp_eq_comp_of_isNilpotent X.L
      _ _ hleft' hright' hon π hπ hnil v₀ hv.choose hred
    apply (cancel_mono f.inv).mp
    simpa only [Category.assoc] using hacts

set_option maxHeartbeats 400000 in
private noncomputable def baseChangeMarkedWeilSchemeLift
    {u : WeilPairWithoutTheta a b sig d n ℂ} {I J : Type}
    [AddCommGroup I] [Module ℂ I] [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I]
    [AddCommGroup J] [Module ℂ J] [Module ℂᵐᵒᵖ J] [IsCentralScalar ℂ J]
    (φ : I →ₗ[ℂ] J) (x : MarkedWeilSchemeLift u I) :
    {y : MarkedWeilSchemeLift u J // x.IsBaseChange φ y} := by
  let X := u.1.val
  let m := SquareZero.specMap ℂ φ
  let b := SquareZero.basePoint ℂ J
  let q := pullback.fst x.f m
  let f := pullback.snd x.f m
  have hp : IsPullback q f x.f m := IsPullback.of_hasPullback x.f m
  have houter : IsPullback x.mark X.f x.f (b ≫ m) := by
    rw [show b ≫ m = SquareZero.basePoint ℂ I from SquareZero.basePoint_specMap ℂ φ]
    exact x.fibre
  let c := hp.lift x.mark (X.f ≫ b) (by rw [houter.w, Category.assoc])
  have hcq : c ≫ q = x.mark := hp.lift_fst _ _ _
  have hc : IsPullback c X.f f b := houter.of_right' hp
  letI : Smooth x.f := x.smooth
  letI : IsProper x.f := x.proper
  refine ⟨{ Y := pullback x.f m
            f := f
            mark := c
            fibre := hc
            smooth := inferInstanceAs (Smooth (pullback.snd x.f m))
            proper := inferInstanceAs (IsProper (pullback.snd x.f m))
            line := ?_
            generator := ?_ }, ⟨q, hp, hcq⟩⟩
  · obtain ⟨L, hL, hloc⟩ := x.line
    obtain ⟨e⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field X.f hloc
    refine ⟨(Scheme.Modules.pullback q).obj L, hL.pullback q, locIsoOnBase_of_iso X.f ?_⟩
    exact (Scheme.Modules.pullbackComp c q).app L ≪≫
      (Scheme.Modules.pullbackCongr hcq).app L ≪≫ e
  · obtain ⟨j, hj, hjmark⟩ := x.generator
    let j₀ := u.2.act ⟨0, 1⟩
    let j' := hp.lift (q ≫ j) f (by rw [Category.assoc, hj, hp.w])
    have hJq : j' ≫ q = q ≫ j := hp.lift_fst _ _ _
    have hJf : j' ≫ f = f := hp.lift_snd _ _ _
    have hj₀ : j₀ ≫ X.f = X.f := u.2.act_over ⟨0, 1⟩
    refine ⟨j', hJf, hp.hom_ext ?_ ?_⟩
    · change (j₀ ≫ c) ≫ q = (c ≫ j') ≫ q
      rw [Category.assoc, hcq, Category.assoc, hJq, ← Category.assoc, hcq]
      exact hjmark
    · change (j₀ ≫ c) ≫ f = (c ≫ j') ≫ f
      simp only [Category.assoc, hc.w, hJf, reassoc_of% hj₀]

set_option maxHeartbeats 400000 in
private theorem isomorphic_of_marked_base_change
    {u : WeilPairWithoutTheta a b sig d n ℂ} {I J : Type}
    [AddCommGroup I] [Module ℂ I] [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I]
    [AddCommGroup J] [Module ℂ J] [Module ℂᵐᵒᵖ J] [IsCentralScalar ℂ J]
    {φ : I →ₗ[ℂ] J} {x : MarkedWeilSchemeLift u I} {y z : MarkedWeilSchemeLift u J}
    (hy : x.IsBaseChange φ y) (hz : x.IsBaseChange φ z) : y.Isomorphic z := by
  obtain ⟨q, hq, hqm⟩ := hy
  obtain ⟨r, hr, hrm⟩ := hz
  let e := hq.isoIsPullback _ _ hr
  have he₁ : e.hom ≫ r = q := hq.isoIsPullback_hom_fst _ _ hr
  have he₂ : e.hom ≫ z.f = y.f := hq.isoIsPullback_hom_snd _ _ hr
  refine ⟨e, he₂, hr.hom_ext ?_ ?_⟩
  · simp only [Category.assoc, he₁, hqm, hrm]
  · simp only [Category.assoc, he₂, y.fibre.w, z.fibre.w]

set_option maxHeartbeats 400000 in
private theorem exists_orderedAffineCover_subordinate {X : Scheme.{0}} [CompactSpace X]
    {ι : Type} (O : ι → X.Opens) (hO : ⨆ i, O i = ⊤) :
    ∃ (K : X.OrderedAffineCover) (chart : K.ι → ι), ∀ i, K.U i ≤ O (chart i) := by
  classical
  have hlocal (x : X) : ∃ (i : ι) (V : X.Opens), IsAffineOpen V ∧ x ∈ V ∧ V ≤ O i := by
    have hx : x ∈ ⨆ i, O i := by rw [hO]; exact Opens.mem_top x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVO⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hi (O i).isOpen
    exact ⟨i, V, hV, hxV, hVO⟩
  choose chart V hV hxV hVO using hlocal
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, (V x : Set X) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (V x : Set X)) (fun x ↦ (V x).isOpen) hcover
  let e := (Fintype.equivFin ↥s).symm
  let K : X.OrderedAffineCover :=
    { ι := Fin (Fintype.card ↥s)
      U := fun i ↦ V (e i)
      isAffineOpen := fun i ↦ hV (e i)
      iSup_eq_top := by
        apply top_unique
        intro x _
        obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
        obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
        exact Opens.mem_iSup.mpr ⟨e.symm ⟨y, hys⟩, by
          change x ∈ V (e (e.symm ⟨y, hys⟩))
          rw [e.apply_symm_apply]
          exact hxy⟩ }
  exact ⟨K, fun i ↦ chart (e i), fun i ↦ hVO (e i)⟩

set_option maxHeartbeats 400000 in
private noncomputable def cechPullbackOfCharts
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : Y ⟶ X)
    (K : X.left.OrderedAffineCover) (L : Y.left.OrderedAffineCover)
    (chart : L.ι → K.ι) (hchart : ∀ i, L.U i ≤ f.left ⁻¹ᵁ K.U (chart i)) :
    CechPullback f K L := by
  let tupleLE (n : ℕ) (s : Fin (n + 1) → L.ι) :
      inter L.U s ≤ f.left ⁻¹ᵁ inter K.U (chart ∘ s) := by
    intro x hx
    change x ∈ (↑(inter L.U s) : Set Y.left) at hx
    change f.left x ∈ (↑(inter K.U (chart ∘ s)) : Set X.left)
    rw [inter_eq_iInf, Opens.coe_iInf, Set.mem_iInter] at hx ⊢
    exact fun i ↦ hchart (s i) (hx i)
  let sectionPull (U : X.left.Opens) (V : Y.left.Opens) (h : V ≤ f.left ⁻¹ᵁ U) :
      (structureSections X).obj (Opposite.op U) ⟶ (structureSections Y).obj (Opposite.op V) := by
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom Y.hom V
    let F : Γ(X.left, U) →ₐ[ℂ] Γ(Y.left, V) :=
      { (f.left.appLE U V h).hom with
        commutes' := fun c ↦ by
          have he : X.hom.appLE ⊤ U le_top ≫ f.left.appLE U V h =
              Y.hom.appLE ⊤ V le_top := by
            calc
              _ = (f.left ≫ X.hom).appLE ⊤ V le_top :=
                Scheme.Hom.appLE_comp_appLE f.left X.hom ⊤ U V le_top h
              _ = _ := congrArg (fun g : Y.left ⟶ Spec (.of ℂ) ↦ g.appLE ⊤ V le_top) (Over.w f)
          exact congrArg (fun m : Γ(Spec (.of ℂ), ⊤) ⟶ Γ(Y.left, V) ↦
            m.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c)) he }
    exact ModuleCat.ofHom F.toLinearMap
  let PX := structureSections X
  let PY := structureSections Y
  let component n (s : Fin (n + 1) → L.ι) :=
    sectionPull (inter K.U (chart ∘ s)) (inter L.U s) (tupleLE n s)
  let cochain n : (structureCech X K).X n ⟶ (structureCech Y L).X n :=
    Stacks.CategoryTheory.CechComplex.lift L.U PY fun s ↦
      Stacks.CategoryTheory.CechComplex.π K.U PX n (chart ∘ s) ≫ component n s
  have hcomponent n (s : Fin (n + 1) → L.ι) :
      cochain n ≫ Stacks.CategoryTheory.CechComplex.π L.U PY n s =
        Stacks.CategoryTheory.CechComplex.π K.U PX n (chart ∘ s) ≫ component n s :=
    Stacks.CategoryTheory.CechComplex.lift_comp_π L.U PY _ s
  refine
    { chart := chart
      mapsTo := hchart
      tupleMapsTo := tupleLE
      cochain := { f := cochain, comm' := ?_ }
      component_apply := fun n s z ↦
        ConcreteCategory.congr_hom (hcomponent n s) z }
  intro n m hm
  have hnm : m = n + 1 := hm.symm
  subst m
  apply Stacks.CategoryTheory.CechComplex.hom_ext L.U PY
  intro s
  rw [Category.assoc, Category.assoc, hcomponent,
    ← Category.assoc ((structureCech X K).d n (n + 1)),
    Stacks.CategoryTheory.CechComplex.d_comp_π L.U PY,
    Stacks.CategoryTheory.CechComplex.d_comp_π K.U PX,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Category.assoc (cochain n),
    hcomponent, Category.assoc, Category.assoc]
  apply congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
  apply congrArg (Stacks.CategoryTheory.CechComplex.π K.U PX n
    (chart ∘ (s ∘ i.succAbove)) ≫ ·)
  apply ConcreteCategory.hom_ext
  intro z
  have hface :
      f.left.appLE _ _ (tupleLE n (s ∘ i.succAbove)) ≫
          Y.left.presheaf.map (interMap L.U s i.succAbove).op =
        X.left.presheaf.map (interMap K.U (chart ∘ s) i.succAbove).op ≫
          f.left.appLE _ _ (tupleLE (n + 1) s) := by
    exact (Scheme.Hom.appLE_map f.left (tupleLE n (s ∘ i.succAbove))
      (interMap L.U s i.succAbove).op).trans
      (Scheme.Hom.map_appLE f.left (tupleLE (n + 1) s)
        (interMap K.U (chart ∘ s) i.succAbove).op).symm
  exact congrArg (fun m : Γ(X.left, inter K.U (chart ∘ (s ∘ i.succAbove))) ⟶
    Γ(Y.left, inter L.U s) ↦ m.hom z) hface

set_option maxHeartbeats 400000 in
private theorem exists_commonCechPullbacks
    (X : Over (Spec (CommRingCat.of ℂ))) [CompactSpace X.left] (j : X ⟶ X)
    (K : X.left.OrderedAffineCover) :
    ∃ L : X.left.OrderedAffineCover, Nonempty (CechPullback j K L × CechPullback (𝟙 X) K L) := by
  let O (p : K.ι × K.ι) : X.left.Opens := K.U p.1 ⊓ j.left ⁻¹ᵁ K.U p.2
  have hO : ⨆ p, O p = ⊤ := by
    apply top_unique
    intro x _
    have hcover (y : X.left) : ∃ i, y ∈ K.U i :=
      Opens.mem_iSup.mp (K.iSup_eq_top.symm ▸ Opens.mem_top y)
    obtain ⟨i, hi⟩ := hcover x
    obtain ⟨k, hk⟩ := hcover (j.left x)
    exact Opens.mem_iSup.mpr ⟨(i, k), ⟨hi, hk⟩⟩
  obtain ⟨L, chart, hchart⟩ := exists_orderedAffineCover_subordinate O hO
  let F := cechPullbackOfCharts j K L (fun i ↦ (chart i).2)
    (fun i ↦ (hchart i).trans inf_le_right)
  let R := cechPullbackOfCharts (𝟙 X) K L (fun i ↦ (chart i).1) (fun i ↦ by
    change L.U i ≤ (𝟙 X.left : X.left ⟶ X.left) ⁻¹ᵁ K.U (chart i).1
    simpa only [Scheme.Hom.id_base, Opens.map_id_obj] using (hchart i).trans inf_le_left)
  exact ⟨L, ⟨⟨F, R⟩⟩⟩

open Scheme.Modules.GlueOfCocycle (rO rO_rO) in
set_option maxHeartbeats 400000 in
private theorem exists_framedCechPullbacks
    (X : Over (Spec (CommRingCat.of ℂ))) [CompactSpace X.left] (j : X ⟶ X)
    (M : X.left.Modules) (hM : M.ClosedImmersionBySections X.hom) :
    ∃ (K L : X.left.OrderedAffineCover),
      Nonempty (CechPullback j K L × CechPullback (𝟙 X) K L) ∧
      ∃ g : Scheme.Modules.UnitCocycle K.U, Nonempty (Scheme.Modules.glueOfCocycle g ≅ M) := by
  have hframes := RelativeAmpleCocycle.exists_isFrameOn_affineCover_overSpec X.hom hM
  obtain ⟨q, W, hW, hcov, s, w, hs, hw, _⟩ := hframes
  let K : X.left.OrderedAffineCover := ⟨Fin q, W, hW, hcov⟩
  obtain ⟨hrefl, hcomp⟩ := RelativeAmpleCocycle.affineCover_cocycle_of_isFrameOn W s w hs hw
  let g : Scheme.Modules.UnitCocycle W :=
    { u := fun i j ↦ rO (inf_le_left : W i ⊓ W j ≤ W i) (w i j)
      refl := fun i ↦ by rw [hrefl i, map_one]
      cocycle := fun i j k ↦ by
        let h : W i ⊓ W j ⊓ W k ≤ W i ⊓ W j := inf_le_left
        have he := congrArg (rO h) (hcomp i j k)
        simpa only [map_mul, rO_rO] using he.symm }
  let m (i : Fin q) : Γ(M, W i) := M.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)
  have hm (i : Fin q) : M.IsFrameOn (m i) (W i) := (hs i).map (homOfLE le_top)
  have htrans (i j : Fin q) :
      M.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (m j) =
        g.u i j • M.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (m i) := by
    have he := congrArg (M.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op) (hw i j)
    rw [Scheme.Modules.map_smul, RelativeAmpleCocycle.map_homOfLE_map_le_top] at he
    simpa only [m, g, RelativeAmpleCocycle.map_homOfLE_map_le_top] using he
  obtain ⟨e, _⟩ := Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame hcov g m hm htrans
  have hmaps := exists_commonCechPullbacks X j K
  obtain ⟨L, hL⟩ := hmaps
  exact ⟨K, L, hL, g, ⟨e.symm⟩⟩

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- A component of a Čech cochain restricted to a smaller open. -/
private noncomputable def cechEntry {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (n : ℕ) (s : Fin (n + 1) → K.ι)
    {V : X.left.Opens} (h : V ≤ inter K.U s) :
    (structureCech X K).X n ⟶ (structureSections X).obj (Opposite.op V) :=
  cechπ K.U (structureSections X) n s ≫ (structureSections X).map (homOfLE h).op

private noncomputable def cechPairs {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).X 1) : OneCochain K.U :=
  fun a b ↦ (cechEntry K 1 ![a, b]
    (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U ![a, b]).ge).hom z

private theorem cechPairEntry {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).X 1) (s : Fin 2 → K.ι)
    {V : X.left.Opens} (h : V ≤ K.U (s 0) ⊓ K.U (s 1)) :
    (cechEntry K 1 s (h.trans (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U s).ge)).hom z =
      restrictSection h (cechPairs K z (s 0) (s 1)) := by
  have htuple (a b : K.ι) (t : Fin 2 → K.ι) (ht : t = ![a, b])
      (hV : V ≤ K.U a ⊓ K.U b) :
      (cechEntry K 1 t (hV.trans ((Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U t).trans
        (congrArg (fun r : Fin 2 → K.ι ↦ K.U (r 0) ⊓ K.U (r 1)) ht)).ge)).hom z =
        restrictSection hV (cechPairs K z a b) := by
    subst t
    let P := structureSections X
    let e : K.U a ⊓ K.U b ≤ inter K.U ![a, b] :=
      (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U ![a, b]).ge
    change (cechEntry K 1 ![a, b] (hV.trans e)).hom z =
      (cechEntry K 1 ![a, b] e ≫ P.map (homOfLE hV).op).hom z
    have hcomp : P.map (homOfLE e).op ≫ P.map (homOfLE hV).op =
        P.map (homOfLE (hV.trans e)).op := (P.map_comp _ _).symm
    change (cechπ K.U P 1 ![a, b] ≫ P.map (homOfLE (hV.trans e)).op).hom z =
      ((cechπ K.U P 1 ![a, b] ≫ P.map (homOfLE e).op) ≫ P.map (homOfLE hV).op).hom z
    rw [Category.assoc, hcomp]
  exact htuple (s 0) (s 1) s (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) h

set_option maxHeartbeats 400000 in
private theorem cechDegreeOneDifferential {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).X 1) (s : Fin 3 → K.ι) :
    let W := K.U (s 0) ⊓ K.U (s 1) ⊓ K.U (s 2)
    let w := cechPairs K z
    let hW : W ≤ inter K.U s := by
      rw [inter_eq_iInf]
      exact le_iInf (Fin.forall_fin_succ.2 ⟨inf_le_left.trans inf_le_left,
        Fin.forall_fin_two.2 ⟨inf_le_left.trans inf_le_right, inf_le_right⟩⟩)
    (cechEntry K 2 s hW).hom (((structureCech X K).d 1 2).hom z) =
      restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (w (s 1) (s 2)) -
        restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (w (s 0) (s 2)) +
        restrictSection (V := W) inf_le_left (w (s 0) (s 1)) := by
  intro W w hW
  let P := structureSections X
  have hface (i : Fin 3) :
      cechπ K.U P 1 (s ∘ i.succAbove) ≫ P.map (interMap K.U s i.succAbove).op ≫
          P.map (homOfLE hW).op =
        cechEntry K 1 (s ∘ i.succAbove)
          (hW.trans (leOfHom (interMap K.U s i.succAbove))) := by
    rw [cechEntry, ← P.map_comp]
    rfl
  have hd : (structureCech X K).d 1 2 ≫ cechEntry K 2 s hW =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        cechEntry K 1 (s ∘ i.succAbove) (hW.trans (leOfHom (interMap K.U s i.succAbove))) := by
    rw [cechEntry, ← Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc]
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (hface i)
  change (((structureCech X K).d 1 2 ≫ cechEntry K 2 s hW).hom z) = _
  rw [hd, Fin.sum_univ_three]
  have hsign : (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) = 1 := by decide
  simp only [hsign, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply, LinearMap.neg_apply]
  rw [cechPairEntry K z (s ∘ (0 : Fin 3).succAbove)
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right : W ≤ K.U (s 1) ⊓ K.U (s 2)),
    cechPairEntry K z (s ∘ (1 : Fin 3).succAbove)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right : W ≤ K.U (s 0) ⊓ K.U (s 2)),
    cechPairEntry K z (s ∘ (2 : Fin 3).succAbove) (inf_le_left : W ≤ K.U (s 0) ⊓ K.U (s 1))]
  let bc : Γ(X.left, W) :=
    restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (w (s 1) (s 2))
  let ac : Γ(X.left, W) :=
    restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (w (s 0) (s 2))
  let ab : Γ(X.left, W) := restrictSection inf_le_left (w (s 0) (s 1))
  change bc + -ac + ab = bc - ac + ab
  rw [sub_eq_add_neg]

private theorem cechPairs_isCocycle {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).cycles 1) :
    IsStructureCechCocycle K.U (cechPairs K (((structureCech X K).iCycles 1).hom z)) := by
  intro a b c
  let C := structureCech X K
  have hd : (C.d 1 2).hom ((C.iCycles 1).hom z) = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d 1 2) z
  have hdifferential := cechDegreeOneDifferential K ((C.iCycles 1).hom z) ![a, b, c]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hdifferential
  rw [hd, map_zero] at hdifferential
  apply sub_eq_zero.mp
  rw [add_sub_assoc, add_comm]
  exact hdifferential.symm

#print axioms cechPairs_isCocycle

set_option maxHeartbeats 400000 in
private theorem cechPairs_pullback {X Y : Over (Spec (CommRingCat.of ℂ))}
    {f : Y ⟶ X} {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (z : (structureCech X K).X 1) :
    cechPairs L ((F.cochain.f 1).hom z) =
      StructureCechProduct.refinedPullbackOneCochain f.left K L F.chart F.mapsTo (cechPairs K z) := by
  funext a b
  let s : Fin 2 → L.ι := ![a, b]
  let t : Fin 2 → K.ι := F.chart ∘ s
  let V := L.U a ⊓ L.U b
  let U := K.U (F.chart a) ⊓ K.U (F.chart b)
  let eV : V ≤ inter L.U s := (Stacks.CategoryTheory.CechComplex.inter_eq_inf L.U s).ge
  let eU : U ≤ inter K.U t := (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U t).ge
  let h : V ≤ f.left ⁻¹ᵁ U := inf_le_inf (F.mapsTo a) (F.mapsTo b)
  let rV := Y.left.presheaf.map (homOfLE eV).op
  let rU := X.left.presheaf.map (homOfLE eU).op
  have hpull : f.left.appLE _ _ (F.tupleMapsTo 1 s) ≫ rV = rU ≫ f.left.appLE U V h :=
    (Scheme.Hom.appLE_map f.left (F.tupleMapsTo 1 s) (homOfLE eV).op).trans
      (Scheme.Hom.map_appLE f.left h (homOfLE eU).op).symm
  have hpairs : rU.hom ((cechπ K.U (structureSections X) 1 t).hom z) =
      cechPairs K z (F.chart a) (F.chart b) := by
    have he := cechPairEntry K z t (le_refl U)
    change rU.hom ((cechπ K.U (structureSections X) 1 t).hom z) =
      (X.left.presheaf.map (𝟙 (Opposite.op U))).hom
        (cechPairs K z (F.chart a) (F.chart b)) at he
    simpa only [X.left.presheaf.map_id, CommRingCat.id_apply] using he
  change rV.hom ((cechπ L.U (structureSections Y) 1 s).hom ((F.cochain.f 1).hom z)) =
    (f.left.appLE U V h).hom (cechPairs K z (F.chart a) (F.chart b))
  rw [F.component_apply]
  have he := ConcreteCategory.congr_hom hpull ((cechπ K.U (structureSections X) 1 t).hom z)
  rw [← hpairs]
  exact he

private noncomputable def cechVertices {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).X 0) (a : K.ι) :
    Γ(X.left, K.U a) :=
  (cechEntry K 0 (fun _ ↦ a)
    (Stacks.CategoryTheory.CechComplex.inter_eq_single K.U (fun _ ↦ a)).ge).hom z

set_option maxHeartbeats 400000 in
private theorem cechPairs_boundary {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).X 0) (a b : K.ι) :
    cechPairs K (((structureCech X K).d 0 1).hom z) a b =
      restrictSection inf_le_right (cechVertices K z b) -
        restrictSection inf_le_left (cechVertices K z a) := by
  let P := structureSections X
  let s : Fin 2 → K.ι := ![a, b]
  let V := K.U a ⊓ K.U b
  let e : V ≤ inter K.U s := (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U s).ge
  let r := P.map (homOfLE e).op
  let vertex (i : Fin 2) := fun _ : Fin 1 ↦ s i
  let face (i : Fin 2) := cechπ K.U P 0 (vertex i) ≫ P.map (interMap K.U s (fun _ ↦ i)).op
  have hface (i : Fin 2) (h : V ≤ K.U (s i)) :
      face i ≫ r =
        cechEntry K 0 (vertex i)
          (Stacks.CategoryTheory.CechComplex.inter_eq_single K.U (vertex i)).ge ≫
            P.map (homOfLE h).op := by
    let e' := (Stacks.CategoryTheory.CechComplex.inter_eq_single K.U (vertex i)).ge
    have hres : P.map (interMap K.U s (fun _ ↦ i)).op ≫ r =
        P.map (homOfLE e').op ≫ P.map (homOfLE h).op :=
      (P.map_comp (interMap K.U s (fun _ ↦ i)).op (homOfLE e).op).symm.trans
        (P.map_comp (homOfLE e').op (homOfLE h).op)
    change (cechπ K.U P 0 (vertex i) ≫ _) ≫ r = (cechπ K.U P 0 (vertex i) ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, hres]
  have hd :
      (structureCech X K).d 0 1 ≫ cechEntry K 1 s e =
        (cechEntry K 0 (vertex 1)
          (Stacks.CategoryTheory.CechComplex.inter_eq_single K.U (vertex 1)).ge ≫
            P.map (homOfLE (inf_le_right : V ≤ K.U b)).op) -
        (cechEntry K 0 (vertex 0)
          (Stacks.CategoryTheory.CechComplex.inter_eq_single K.U (vertex 0)).ge ≫
            P.map (homOfLE (inf_le_left : V ≤ K.U a)).op) := calc
    _ = ((structureCech X K).d 0 1 ≫ cechπ K.U P 1 s) ≫ r :=
      (Category.assoc _ _ _).symm
    _ = (face 1 - face 0) ≫ r :=
      congrArg (· ≫ r) (Stacks.CategoryTheory.CechComplex.d_zero_comp_π K.U P s)
    _ = face 1 ≫ r - face 0 ≫ r := Preadditive.sub_comp _ _ _
    _ = _ := congrArg₂ (· - ·) (hface 1 inf_le_right) (hface 0 inf_le_left)
  exact ConcreteCategory.congr_hom hd z

set_option maxHeartbeats 400000 in
private theorem exists_cechCochain_with_entries {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (q : ℕ)
    (V : (Fin (q + 1) → K.ι) → X.left.Opens) (e : ∀ t, V t = inter K.U t)
    (x : ∀ t, Γ(X.left, V t)) :
    ∃ z : (structureCech X K).X q, ∀ t, (cechEntry K q t (e t).le).hom z = x t := by
  let P := structureSections X
  let scalarMap (M : ModuleCat ℂ) (m : M) : ModuleCat.of ℂ ℂ ⟶ M :=
    ConcreteCategory.ofHom (C := ModuleCat ℂ) (LinearMap.toSpanSingleton ℂ M m)
  let f (t : Fin (q + 1) → K.ι) : ModuleCat.of ℂ ℂ ⟶ P.obj (Opposite.op (inter K.U t)) :=
    scalarMap (P.obj (Opposite.op (inter K.U t))) ((P.map (homOfLE (e t).ge).op).hom (x t))
  let k := Stacks.CategoryTheory.CechComplex.lift K.U P f
  refine ⟨k.hom 1, fun t ↦ ?_⟩
  have ht : (cechπ K.U P q t).hom (k.hom 1) = (f t).hom (1 : ℂ) :=
    ConcreteCategory.congr_hom (Stacks.CategoryTheory.CechComplex.lift_comp_π K.U P f t) 1
  change (P.map (homOfLE (e t).le).op).hom ((cechπ K.U P q t).hom (k.hom 1)) = x t
  rw [ht]
  change (P.map (homOfLE (e t).le).op).hom
    ((1 : ℂ) • (P.map (homOfLE (e t).ge).op).hom (x t)) = x t
  rw [one_smul]
  have hr : P.map (homOfLE (e t).ge).op ≫ P.map (homOfLE (e t).le).op =
      𝟙 (P.obj (Opposite.op (V t))) :=
    (P.map_comp (homOfLE (e t).ge).op (homOfLE (e t).le).op).symm.trans (P.map_id _)
  exact ConcreteCategory.congr_hom hr (x t)

set_option maxHeartbeats 400000 in
private theorem cechEntry_ext {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (q : ℕ)
    (V : (Fin (q + 1) → K.ι) → X.left.Opens) (e : ∀ t, V t = inter K.U t)
    {x y : (structureCech X K).X q}
    (h : ∀ t, (cechEntry K q t (e t).le).hom x = (cechEntry K q t (e t).le).hom y) :
    x = y := by
  let P := structureSections X
  let kx : ModuleCat.of ℂ ℂ ⟶ (structureCech X K).X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ x)
  let ky : ModuleCat.of ℂ ℂ ⟶ (structureCech X K).X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ y)
  have hk : kx = ky := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext K.U P
    intro t
    let r := P.map (homOfLE (e t).ge).op
    have hr : P.map (homOfLE (e t).le).op ≫ r = 𝟙 (P.obj (Opposite.op (inter K.U t))) :=
      (P.map_comp (homOfLE (e t).le).op (homOfLE (e t).ge).op).symm.trans (P.map_id _)
    have ht := congrArg r.hom (h t)
    change ((cechπ K.U P q t ≫ P.map (homOfLE (e t).le).op ≫ r).hom x) =
      ((cechπ K.U P q t ≫ P.map (homOfLE (e t).le).op ≫ r).hom y) at ht
    rw [hr, Category.comp_id] at ht
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change (cechπ K.U P q t).hom (c • x) = (cechπ K.U P q t).hom (c • y)
    rw [map_smul, map_smul, ht]
  have h1 : (1 : ℂ) • x = (1 : ℂ) • y := ConcreteCategory.congr_hom hk 1
  simpa only [one_smul] using h1

private theorem cechPairs_injective {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) : Function.Injective (cechPairs K) := by
  intro x y h
  apply cechEntry_ext K 1 (fun t ↦ K.U (t 0) ⊓ K.U (t 1))
    (fun t ↦ (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U t).symm)
  intro t
  rw [cechPairEntry K x t le_rfl, cechPairEntry K y t le_rfl, h]

set_option maxHeartbeats 400000 in
private theorem exists_cechCycle_with_pairs {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (w : OneCochain K.U) (hw : IsStructureCechCocycle K.U w) :
    ∃ z : (structureCech X K).cycles 1,
      cechPairs K (((structureCech X K).iCycles 1).hom z) = w := by
  let C := structureCech X K
  obtain ⟨x, hx⟩ := exists_cechCochain_with_entries K 1 (fun t ↦ K.U (t 0) ⊓ K.U (t 1))
    (fun t ↦ (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U t).symm)
    (fun t ↦ w (t 0) (t 1))
  have hp : cechPairs K x = w := funext fun a ↦ funext fun b ↦ hx ![a, b]
  have hd : (C.d 1 2).hom x = 0 := by
    let V (t : Fin 3 → K.ι) := K.U (t 0) ⊓ K.U (t 1) ⊓ K.U (t 2)
    have he (t : Fin 3 → K.ι) : V t = inter K.U t := by
      rw [inter_eq_iInf]
      exact le_antisymm (le_iInf (Fin.forall_fin_succ.2 ⟨inf_le_left.trans inf_le_left,
        Fin.forall_fin_two.2 ⟨inf_le_left.trans inf_le_right, inf_le_right⟩⟩))
        (le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2))
    apply cechEntry_ext K 2 V he
    intro t
    have hdiff := cechDegreeOneDifferential K x t
    dsimp only at hdiff
    rw [hp] at hdiff
    let ab : Γ(X.left, V t) := restrictSection inf_le_left (w (t 0) (t 1))
    let bc : Γ(X.left, V t) :=
      restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (w (t 1) (t 2))
    let ac : Γ(X.left, V t) :=
      restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (w (t 0) (t 2))
    change (cechEntry K 2 t (he t).le).hom ((C.d 1 2).hom x) = bc - ac + ab at hdiff
    change (cechEntry K 2 t (he t).le).hom ((C.d 1 2).hom x) = _
    rw [map_zero, hdiff]
    calc
      bc - ac + ab = ab + (bc - ac) := add_comm _ _
      _ = ab + bc - ac := (add_sub_assoc _ _ _).symm
      _ = 0 := sub_eq_zero.mpr (hw (t 0) (t 1) (t 2))
  let k : ModuleCat.of ℂ ℂ ⟶ C.X 1 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ x)
  have hk : k ≫ C.d 1 2 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change (C.d 1 2).hom (c • x) = 0
    rw [map_smul, hd, smul_zero]
  have hnext : (ComplexShape.up ℕ).next 1 = 2 :=
    (ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2)
  refine ⟨(C.liftCycles k 2 hnext hk).hom 1, ?_⟩
  have h1 : (C.iCycles 1).hom ((C.liftCycles k 2 hnext hk).hom 1) = (1 : ℂ) • x :=
    ConcreteCategory.congr_hom (C.liftCycles_i k 2 hnext hk) 1
  rw [h1, one_smul, hp]

set_option maxHeartbeats 400000 in
private theorem cechCycle_class_eq_zero_of_coboundary {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).cycles 1)
    (hz : WeilModuliSmallLiftAxisH1.IsStructureCechCoboundary K.U
      (cechPairs K (((structureCech X K).iCycles 1).hom z))) :
    ((structureCech X K).homologyπ 1).hom z = 0 := by
  let C := structureCech X K
  obtain ⟨v, hv⟩ := hz
  obtain ⟨x, hx⟩ := exists_cechCochain_with_entries K 0 (fun t ↦ K.U (t 0))
    (fun t ↦ (Stacks.CategoryTheory.CechComplex.inter_eq_single K.U t).symm)
    (fun t ↦ v (t 0))
  have hi : (C.iCycles 1).hom z = (C.d 0 1).hom x := by
    apply cechPairs_injective K
    funext a b
    change _ = cechPairs K ((C.d 0 1).hom x) a b
    rw [hv, cechPairs_boundary K x a b]
    have hvertex (a : K.ι) : cechVertices K x a = v a := hx (fun _ ↦ a)
    rw [hvertex a, hvertex b]
  have hcycle : z = (C.toCycles 0 1).hom x := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance
    rw [hi]
    exact (ConcreteCategory.congr_hom (C.toCycles_i (i := 0) (j := 1)) x).symm
  rw [hcycle]
  exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 0 1) x

#print axioms exists_cechCochain_with_entries
#print axioms cechEntry_ext
#print axioms cechPairs_injective
#print axioms exists_cechCycle_with_pairs
#print axioms cechCycle_class_eq_zero_of_coboundary

#print axioms cechPairs_pullback
#print axioms cechPairs_boundary

set_option maxHeartbeats 400000 in
private theorem exists_cechHomologyToSheaf {X : Over (Spec (CommRingCat.of ℂ))}
    (K : X.left.OrderedAffineCover)
    (compare : structureCechCocycles K.U →+ StructureH1 X.left)
    (hsurj : Function.Surjective compare)
    (hker : ∀ z : structureCechCocycles K.U, compare z = 0 ↔ IsStructureCechCoboundary K.U z.val) :
    let C := structureCech X K
    ∃ e : C.homology 1 →+ StructureH1 X.left, Function.Bijective e ∧
      ∀ z : C.cycles 1, e ((C.homologyπ 1).hom z) =
        compare ⟨cechPairs K ((C.iCycles 1).hom z), cechPairs_isCocycle K z⟩ := by
  intro C
  let π := (C.homologyπ 1).hom.toAddMonoidHom
  let pairs : C.cycles 1 →+ structureCechCocycles K.U :=
    { toFun := fun z ↦ ⟨cechPairs K ((C.iCycles 1).hom z), cechPairs_isCocycle K z⟩
      map_zero' := by
        apply Subtype.ext
        funext a b
        change (cechEntry K 1 ![a, b] _).hom ((C.iCycles 1).hom 0) = 0
        rw [map_zero, map_zero]
      map_add' := by
        intro z w
        apply Subtype.ext
        funext a b
        let p := (cechEntry K 1 ![a, b]
          (Stacks.CategoryTheory.CechComplex.inter_eq_inf K.U ![a, b]).ge).hom
        change p ((C.iCycles 1).hom (z + w)) = p ((C.iCycles 1).hom z) + p ((C.iCycles 1).hom w)
        rw [map_add, map_add] }
  have hπ : Function.Surjective π := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance
  have hzero (z : C.cycles 1) : π z = 0 ↔ compare (pairs z) = 0 := by
    rw [hker]
    constructor
    · intro hz
      let S := ShortComplex.mk (C.toCycles 0 1) (C.homologyπ 1) (C.toCycles_comp_homologyπ 0 1)
      have hp : (ComplexShape.up ℕ).prev 1 = 0 :=
        (ComplexShape.up ℕ).prev_eq' (by rfl : (ComplexShape.up ℕ).Rel 0 1)
      have hex : S.Exact := ShortComplex.exact_of_g_is_cokernel (S := S)
        (C.homologyIsCokernel (i := 0) (j := 1) hp)
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).mp hex z hz
      change (C.toCycles 0 1).hom x = z at hx
      refine ⟨cechVertices K x, fun a b ↦ ?_⟩
      have hi : (C.iCycles 1).hom z = (C.d 0 1).hom x :=
        hx ▸ ConcreteCategory.congr_hom (C.toCycles_i (i := 0) (j := 1)) x
      change cechPairs K ((C.iCycles 1).hom z) a b = _
      rw [hi, cechPairs_boundary]
    · exact cechCycle_class_eq_zero_of_coboundary K z
  let e := π.liftOfSurjective hπ ⟨compare.comp pairs, fun z hz ↦ (hzero z).mp hz⟩
  have he (z : C.cycles 1) : e (π z) = compare (pairs z) :=
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) _ z
  refine ⟨e, ⟨?_, ?_⟩, he⟩
  · apply (e.ker_eq_bot_iff).mp
    apply bot_unique
    intro y hy
    obtain ⟨z, rfl⟩ := hπ y
    exact AddSubgroup.mem_bot.mpr ((hzero z).mpr ((he z).symm.trans hy))
  · intro y
    obtain ⟨w, hw⟩ := hsurj y
    obtain ⟨z, hz⟩ := exists_cechCycle_with_pairs K w.val w.property
    exact ⟨π z, (he z).trans ((congrArg compare (Subtype.ext hz)).trans hw)⟩

set_option maxHeartbeats 400000 in
private theorem cechPullback_identity_bijective {X : Over (Spec (CommRingCat.of ℂ))}
    {K L : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K L) :
    Function.Bijective (R.onH 1) := by
  obtain ⟨compare, hsurj, hker, hnat⟩ := StructureCechProduct.structureCechH1_affineCover_surjective.{0}
  obtain ⟨eK, heK, hK⟩ := exists_cechHomologyToSheaf K (compare X.left K) (hsurj _ _) (hker _ _)
  obtain ⟨eL, heL, hL⟩ := exists_cechHomologyToSheaf L (compare X.left L) (hsurj _ _) (hker _ _)
  have hid (y : StructureH1 X.left) : structureH1Pullback (𝟙 X.left) y = y := by
    obtain ⟨z, rfl⟩ := hsurj X.left K y
    have h : ∀ a, K.U a ≤ (𝟙 X.left) ⁻¹ᵁ K.U (id a) := fun _ ↦ le_rfl
    have hz : StructureCechProduct.refinedPullbackOneCochain (𝟙 X.left) K K id h z.val = z.val := by
      have happ (U : X.left.Opens) (hU : U ≤ (𝟙 X.left) ⁻¹ᵁ U) :
          Scheme.Hom.appLE (𝟙 X.left) U U hU = 𝟙 (Γ(X.left, U)) := by
        obtain ⟨V, hV⟩ := U
        let U : X.left.Opens := ⟨V, hV⟩
        have happ' : Scheme.Hom.appLE (𝟙 X.left) U U hU = Scheme.Hom.app (𝟙 X.left) U :=
          Scheme.Hom.appLE_eq_app (𝟙 X.left) (U := U)
        exact happ'.trans (Scheme.Hom.id_app U)
      funext a b
      let U := K.U a ⊓ K.U b
      have hU : U ≤ (𝟙 X.left) ⁻¹ᵁ U := inf_le_inf (h a) (h b)
      change (Scheme.Hom.appLE (𝟙 X.left) U U hU).hom (z.val a b) = z.val a b
      exact ConcreteCategory.congr_hom (happ U hU) (z.val a b)
    have hc : IsStructureCechCocycle K.U
        (StructureCechProduct.refinedPullbackOneCochain (𝟙 X.left) K K id h z.val) := hz.symm ▸ z.property
    exact (hnat (𝟙 X.left) K K id h z hc).symm.trans (congrArg (compare X.left K) (Subtype.ext hz))
  let C := structureCech X K
  let D := structureCech X L
  have hmaps (a : L.ι) : L.U a ≤ (𝟙 X.left) ⁻¹ᵁ K.U (R.chart a) := R.mapsTo a
  have hcomm (x : C.homology 1) : eL (R.onH 1 x) = eK x := by
    have hsurjπ : Function.Surjective (C.homologyπ 1).hom :=
      (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance
    obtain ⟨z, rfl⟩ := hsurjπ x
    let w := (HomologicalComplex.cyclesMap R.cochain 1).hom z
    have hπ : R.onH 1 ((C.homologyπ 1).hom z) = (D.homologyπ 1).hom w :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality R.cochain 1) z
    have hi : (D.iCycles 1).hom w = (R.cochain.f 1).hom ((C.iCycles 1).hom z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i R.cochain 1) z
    let t : structureCechCocycles K.U := ⟨cechPairs K ((C.iCycles 1).hom z), cechPairs_isCocycle K z⟩
    let q := StructureCechProduct.refinedPullbackOneCochain (𝟙 X.left) K L R.chart hmaps t.val
    have hp : cechPairs L ((D.iCycles 1).hom w) = q :=
      (congrArg (cechPairs L) hi).trans (cechPairs_pullback R ((C.iCycles 1).hom z))
    have ht : IsStructureCechCocycle L.U q := hp ▸ cechPairs_isCocycle L w
    have heq : (⟨cechPairs L ((D.iCycles 1).hom w), cechPairs_isCocycle L w⟩ :
        structureCechCocycles L.U) = ⟨q, ht⟩ := Subtype.ext hp
    change eL (R.onH 1 ((C.homologyπ 1).hom z)) = eK ((C.homologyπ 1).hom z)
    rw [hπ, hL w, hK z, heq]
    exact (hnat (𝟙 X.left) K L R.chart hmaps t ht).trans (hid (compare X.left K t))
  refine ⟨fun x y h ↦ heK.injective ((hcomm x).symm.trans ((congrArg eL h).trans (hcomm y))), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := heK.surjective (eL y)
  exact ⟨x, heL.injective ((hcomm x).trans hx)⟩

#print axioms exists_cechHomologyToSheaf
#print axioms cechPullback_identity_bijective

set_option maxHeartbeats 400000 in
private theorem exists_tangentPostcomposition
    {k : Type} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (G : GoodReductionJacobian.RelativeGroupLaw k X.hom) (j : X ⟶ X)
    (hj : (G.one (𝟙 _)).val ≫ j.left = (G.one (𝟙 _)).val) :
    ∃ D : Lie X G →ₗ[k] Lie X G,
      ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ j.left := by
  let pt := (G.one (𝟙 _)).val
  letI := AbelianDeformPolarisation.identityStalkAlgebra X G
  let C := IsLocalRing.CotangentSpace (X.left.presheaf.stalk (pt.base (IsLocalRing.closedPoint k)))
  letI : Module kᵐᵒᵖ C := Module.compHom C (RingEquiv.toOpposite k).symm.toRingHom
  letI : IsCentralScalar k C := ⟨fun _ _ ↦ rfl⟩
  let γ := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom pt (G.one (𝟙 _)).2)
  have hγ := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom pt (G.one (𝟙 _)).2)
  let push (V : Type) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
      (p : TangentPoints X.hom pt V) : TangentPoints X.hom pt V :=
    ⟨p.val ≫ j.left, by rw [Category.assoc, Over.w, p.property.1],
      by rw [← Category.assoc, p.property.2, hj]⟩
  -- The identity coordinate gives a point from which all tangent points are obtained by changing coefficients.
  let p : TangentPoints X.hom pt C := (γ C).symm LinearMap.id
  let f : C →ₗ[k] C := γ C (push C p)
  let D : Lie X G →ₗ[k] Lie X G :=
    { toFun := fun v ↦ v.comp f
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  refine ⟨D, fun v ↦ ?_⟩
  have hsource : p.map v = (γ k).symm v := by
    apply (γ k).injective
    calc
      _ = v.comp (γ C p) := hγ C k v p
      _ = v := by
        change v.comp ((γ C) ((γ C).symm LinearMap.id)) = v
        rw [Equiv.apply_symm_apply, LinearMap.comp_id]
      _ = _ := (Equiv.apply_symm_apply (γ k) v).symm
  have hmap : push k (p.map v) = (push C p).map v := by
    apply TangentPoints.ext
    change (SquareZero.specMap k v ≫ p.val) ≫ j.left =
      SquareZero.specMap k v ≫ (p.val ≫ j.left)
    exact Category.assoc _ _ _
  have happ : γ k (push k ((γ k).symm v)) = v.comp f := by
    rw [← hsource, hmap]
    exact hγ C k v (push C p)
  have hp : (γ k).symm (v.comp f) = push k ((γ k).symm v) :=
    (γ k).injective ((Equiv.apply_symm_apply _ _).trans happ.symm)
  exact congrArg Subtype.val hp

#print axioms exists_tangentPostcomposition

private theorem mulRight_tangent_preimage_eq
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
    (X : Over (Spec (CommRingCat.of k))) (G : GoodReductionJacobian.RelativeGroupLaw k X.hom)
    (p : TangentPoints X.hom (G.one (𝟙 _)).val V) (U : X.left.Opens) :
    (pullback.fst X.hom (SquareZero.toBase k V)) ⁻¹ᵁ U =
      G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩ ⁻¹ᵁ U :=
  AbelianDeformInvariantDifferentialsSupportPoints.mulRight_tangent_preimage_eq X G p U

#print axioms mulRight_tangent_preimage_eq

set_option maxHeartbeats 400000 in
-- choice-def: The private record carries the chosen maps with their laws in U_on_refinement and D_on_points.
private noncomputable def twistClosedFibreOverIdentity
    (X : Over (Spec (CommRingCat.of ℂ))) (G : GoodReductionJacobian.RelativeGroupLaw ℂ X.hom)
    (j : X ⟶ X) {K L : X.left.OrderedAffineCover}
    (F : CechPullback j K L) (R : CechPullback (𝟙 X) K L)
    (hR : Function.Bijective (R.onH 1))
    (hj : (G.one (𝟙 _)).val ≫ j.left = (G.one (𝟙 _)).val) :
    TwistClosedFibre (RingHom.id ℂ) X.hom j.left K :=
  let e := LinearEquiv.ofBijective (R.onH 1) hR
  let hD := exists_tangentPostcomposition X G j hj
  { fibre := X
    reduction := 𝟙 _
    square := by
      rw [CommRingCat.ofHom_id, Spec.map_id]
      exact IsPullback.id_horiz X.hom
    cover := K
    index := Equiv.refl _
    preimage := by intro i; simp only [Scheme.Hom.id_base, Opens.map_id_obj, Equiv.refl_apply]
    group := G
    generator := j
    reduces := by rw [Category.comp_id, Category.id_comp]
    refinement := L
    pullGenerator := F
    pullIdentity := R
    U := e.symm.toLinearMap.comp (F.onH 1)
    U_on_refinement := fun x ↦ e.apply_symm_apply (F.onH 1 x)
    D := Classical.choose hD
    D_on_points := Classical.choose_spec hD }

set_option maxHeartbeats 400000 in
private theorem markedWeilGraphs_of_closedFibreCoordinates
    (hdisc : b ^ 2 + 4 * a < 0) (u : WeilPairWithoutTheta a b sig d n ℂ)
    {K L : u.1.val.A.OrderedAffineCover}
    (F : CechPullback
      (Over.homMk (u.2.act ⟨0, 1⟩) (u.2.act_over ⟨0, 1⟩) : Over.mk u.1.val.f ⟶ Over.mk u.1.val.f) K L)
    (R : CechPullback (𝟙 (Over.mk u.1.val.f)) K L)
    (g : Scheme.Modules.UnitCocycle K.U)
    (hg : Nonempty (Scheme.Modules.glueOfCocycle g ≅ u.1.val.pol))
    (C : TranslationCocycle (Over.mk u.1.val.f) u.1.val.L g)
    (U : (structureCech (Over.mk u.1.val.f) K).homology 1 →ₗ[ℂ]
      (structureCech (Over.mk u.1.val.f) K).homology 1)
    (hU : ∀ x, R.onH 1 (U x) = F.onH 1 x)
    (D : Lie (Over.mk u.1.val.f) u.1.val.L →ₗ[ℂ] Lie (Over.mk u.1.val.f) u.1.val.L)
    (hD : ∀ v, (tangentPoint (Over.mk u.1.val.f) u.1.val.L (D v)).val =
      (tangentPoint (Over.mk u.1.val.f) u.1.val.L v).val ≫ u.2.act ⟨0, 1⟩) :
    MarkedWeilSchemeLiftGraphComparison u := by
  let A := u.1.val
  let X := Over.mk A.f
  let G : GoodReductionJacobian.RelativeGroupLaw ℂ X.hom := A.L
  letI : Smooth X.hom := A.bundle.smooth
  letI : IsProper X.hom := A.bundle.proper
  letI : GeometricallyIntegral X.hom := A.bundle.geometricallyIntegral_of_ring
  obtain ⟨κ, hκ⟩ := AbelianDeformPolarisation.polarisation_tangent_equiv_H1
    X G A.comm A.pol A.pol_isInvertible (FLTComplexAdapters.isAmpleBySections_pol A) g hg C
  have hconj := weilGenerator_conjugate_on_tangent A u.2 D hD
  have hlinear (v : Lie X G) : U (κ v) = (b : ℂ) • κ v - κ (D v) := by
    have h := AbelianDeformPolarisation.polarisation_tangent_intertwines_conjugate_on_cover
      X G A.comm A.pol A.pol_isInvertible g hg C u.2.act u.2.act_over star star_involutive
      u.2.rosati ⟨0, 1⟩ F R U hU (b : ℂ) D hconj v
    have hκv (x : Lie X G) : C.onH x = κ x :=
      (DFunLike.congr_fun hκ x).symm
    rw [← hκv v, ← hκv (D v)]
    exact h
  obtain ⟨hfinite, leftRoot, rightRoot, hroots, hsum, _, hquad, hleft, hright⟩ :=
    weilGenerator_cech_eigenspaces hdisc A u.2 K D hD U κ hlinear
  letI := hfinite
  have hrootLinear (v : Lie X G) : U (κ v) = (leftRoot + rightRoot) • κ v - κ (D v) := by
    rw [hsum]
    exact hlinear v
  obtain ⟨δ, hδ⟩ := markedWeilSchemeLiftClasses_equiv_commonTwistKernel
    hdisc u F R g hg C U hU D hD κ hκ
  obtain ⟨γ, hγ⟩ := weilTwistCommonKernel_equiv_pairedGraphs
    U D κ leftRoot rightRoot hroots hquad hleft hright hrootLinear
  refine ⟨fun I _ _ _ _ _ ↦ (δ I).trans (γ I), ?_⟩
  intro I J _ _ _ _ _ _ _ _ _ _ φ x y h
  exact hγ I J φ (δ I (Quotient.mk'' x)) (δ J (Quotient.mk'' y)) (hδ I J φ x y h)

set_option maxHeartbeats 400000 in
private theorem markedWeilGraphs_of_framedCechPullbacks
    (hdisc : b ^ 2 + 4 * a < 0) (u : WeilPairWithoutTheta a b sig d n ℂ)
    {K L : u.1.val.A.OrderedAffineCover}
    (F : CechPullback
      (Over.homMk (u.2.act ⟨0, 1⟩) (u.2.act_over ⟨0, 1⟩) : Over.mk u.1.val.f ⟶ Over.mk u.1.val.f) K L)
    (R : CechPullback (𝟙 (Over.mk u.1.val.f)) K L)
    (g : Scheme.Modules.UnitCocycle K.U)
    (hpol : Nonempty (Scheme.Modules.glueOfCocycle g ≅ u.1.val.pol)) :
    MarkedWeilSchemeLiftGraphComparison u := by
  let A := u.1.val
  let X := Over.mk A.f
  let G : GoodReductionJacobian.RelativeGroupLaw ℂ X.hom := A.L
  let j := u.2.act ⟨0, 1⟩
  let jOver : X ⟶ X := Over.homMk j (u.2.act_over ⟨0, 1⟩)
  have hC : Nonempty (TranslationCocycle X G g) :=
    exists_translationCocycle (k := ℂ) (K := K) X G g fun v U ↦
      mulRight_tangent_preimage_eq (k := ℂ) (V := ℂ) X G (tangentPoint X G v) U
  obtain ⟨C⟩ := hC
  have hj : (G.one (𝟙 _)).val ≫ jOver.left = (G.one (𝟙 _)).val :=
    WeilModuliU5Proofs.one_comp_eq_of_hom G j (u.2.act_over ⟨0, 1⟩) (u.2.act_hom ⟨0, 1⟩)
  let P := twistClosedFibreOverIdentity X G jOver F R (cechPullback_identity_bijective R) hj
  exact markedWeilGraphs_of_closedFibreCoordinates hdisc u F R g hpol C
    P.U P.U_on_refinement P.D P.D_on_points

set_option maxHeartbeats 400000 in
theorem markedWeilSchemeLiftClasses_equiv_pairedGraphs_aux
    (hdisc : b ^ 2 + 4 * a < 0) (u : WeilPairWithoutTheta a b sig d n ℂ) : MarkedWeilSchemeLiftGraphComparison u := by
  let A := u.1.val
  let X := Over.mk A.f
  let j : X ⟶ X := Over.homMk (u.2.act ⟨0, 1⟩) (u.2.act_over ⟨0, 1⟩)
  letI : IsProper A.f := A.bundle.proper
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace A.f
  obtain ⟨K, L, ⟨⟨F, R⟩⟩, g, hpol⟩ :=
    exists_framedCechPullbacks X j A.pol A.pol_veryAmple
  exact markedWeilGraphs_of_framedCechPullbacks hdisc u F R g hpol

#print axioms exists_pointedWeilPair_of_schemeLift_aux
#print axioms normalizeMarkedSchemeIso
#print axioms pointedWeilPair_iso_of_schemeLift_iso_aux
#print axioms baseChangeMarkedWeilSchemeLift
#print axioms isomorphic_of_marked_base_change
#print axioms exists_orderedAffineCover_subordinate
#print axioms cechPullbackOfCharts
#print axioms exists_commonCechPullbacks
#print axioms exists_framedCechPullbacks
#print axioms twistClosedFibreOverIdentity
#print axioms markedWeilGraphs_of_closedFibreCoordinates
#print axioms markedWeilGraphs_of_framedCechPullbacks
#print axioms markedWeilSchemeLiftClasses_equiv_pairedGraphs_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift
