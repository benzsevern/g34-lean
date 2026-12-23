module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
import all HodgeLean.Foundations.Library.Hilbert.RelativeHilbertKernelRecoveryProofs
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

open Scheme.Modules MvPolynomial Opposite TopologicalSpace HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem evaluation_on_basis (n d : ℕ) (j : Fin (projectiveDegreeRank n d))
    (U : (degreeProjectiveSpace n).left.Opens) :
    let M := projectiveDegreeTwist n d
    (projectiveDegreeEvaluation n d).app U
        ((SheafOfModules.freeSection j).val (op U)) =
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (ProjSpace.polynomialTwistingSection ℂ n d ((degreeCoordinates n d).symm (Pi.single j 1))) := by
  dsimp only
  let M := projectiveDegreeTwist n d
  let e := projectiveDegreeEvaluation n d
  have h := (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply e j).trans
    (show f5sheaf_ιFree j ≫ e = _ from Cofan.IsColimit.fac _ _ _)
  exact congrArg (fun t : M.sections => t.val (op U)) (M.unitHomEquiv.symm.injective h)

private theorem ratio_smul (n d : ℕ) (i : Fin (n + 1)) (c : ℂ)
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    ProjSpace.homogeneousRatioSection ℂ n d (c • p) i =
      Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i)
        (algebraMap ℂ _ c) * ProjSpace.homogeneousRatioSection ℂ n d p i := by
  unfold ProjSpace.homogeneousRatioSection
  rw [← map_mul]
  apply congrArg (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i)).hom
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, ProjSpace.val_algebraMap, Away.val_mk, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  have hc : (c • p).val = C c * p.val := by
    change c • p.val = C c * p.val
    exact MvPolynomial.smul_eq_C_mul p.val c
  rw [hc]

private def degreeChartInput (n d : ℕ) (i : Fin (n + 1))
    (w : Fin (projectiveDegreeRank n d) → ℂ) :
    Γ(f5sheaf_free (degreeProjectiveSpace n).left (Fin (projectiveDegreeRank n d)),
      ProjSpace.standardOpen ℂ n i) :=
  let Xₚ := (degreeProjectiveSpace n).left
  let U := ProjSpace.standardOpen ℂ n i
  let F := f5sheaf_free Xₚ (Fin (projectiveDegreeRank n d))
  ∑ j, (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i)
    (algebraMap ℂ _ (w j)) : Γ(Xₚ, U)) •
    (show Γ(F, U) from (SheafOfModules.freeSection (R := Xₚ.ringCatSheaf) j).val (op U))

private theorem evaluation_on_chart (n d : ℕ) (i : Fin (n + 1))
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (projectiveDegreeEvaluation n d).app (ProjSpace.standardOpen ℂ n i)
        (degreeChartInput n d i (degreeCoordinates n d p)) =
      ProjSpace.homogeneousTwistingLocalSection ℂ n d p i := by
  classical
  let U := ProjSpace.standardOpen ℂ n i
  let B := Pi.basisFun ℂ (Fin (projectiveDegreeRank n d))
  let q := (degreeCoordinates n d).symm
  let w := degreeCoordinates n d p
  have hw : (∑ j, w j • q (B j)) = p := by
    have h : (∑ j, w j • B j) = w := by
      simpa only [B, Pi.basisFun_repr] using B.sum_repr w
    calc
      (∑ j, w j • q (B j)) = q (∑ j, w j • B j) := by
        rw [map_sum q]
        exact Finset.sum_congr rfl (fun j _ => (q.map_smul (w j) (B j)).symm)
      _ = q w := congrArg q h
      _ = p := (degreeCoordinates n d).symm_apply_apply p
  change ((projectiveDegreeEvaluation n d).app U).hom (degreeChartInput n d i w) = _
  unfold degreeChartInput
  let f := ProjSpace.homogeneousRatioSectionAddHom ℂ n d i
  have hcoeff : ProjSpace.homogeneousRatioSection ℂ n d p i =
      ∑ j, ProjSpace.homogeneousRatioSection ℂ n d (w j • q (B j)) i :=
    (congrArg f hw).symm.trans (map_sum f _ _)
  rw [map_sum, ProjSpace.homogeneousTwistingLocalSection, hcoeff, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  let e := projectiveDegreeEvaluation n d
  let a : Γ((degreeProjectiveSpace n).left, U) :=
    Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i) (algebraMap ℂ _ (w j))
  let b : Γ(f5sheaf_free (degreeProjectiveSpace n).left (Fin (projectiveDegreeRank n d)), U) :=
    (SheafOfModules.freeSection (R := (degreeProjectiveSpace n).left.ringCatSheaf) j).val (op U)
  change e.app U (a • b) = _
  rw [Scheme.Modules.Hom.app_smul, evaluation_on_basis, ProjSpace.polynomialTwistingSection_restrict,
    ProjSpace.homogeneousTwistingLocalSection, smul_smul]
  change _ = ProjSpace.homogeneousRatioSection ℂ n d (w j • q (B j)) i • _
  rw [ratio_smul, show B j = Pi.single j 1 from Pi.basisFun_apply ℂ _ j] <;> rfl

private theorem ambient_evaluation_epi (n d : ℕ) : Epi (projectiveDegreeEvaluation n d) := by
  classical
  let e := projectiveDegreeEvaluation n d
  let Xₚ := (degreeProjectiveSpace n).left
  let F := f5sheaf_free Xₚ (Fin (projectiveDegreeRank n d))
  let M := projectiveDegreeTwist n d
  apply (Scheme.Modules.Hom.epi_iff_locallySurjective e).mpr
  intro U s x hx
  have hc : x ∈ ⨆ i, ProjSpace.twistingCover ℂ n i := by
    rw [ProjSpace.iSup_twistingCover]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hc
  let W := ProjSpace.standardOpen ℂ n i.down
  let V := U ⊓ W
  let j : V ≤ W := inf_le_right
  let p : homogeneousSubmodule (Fin (n + 1)) ℂ d :=
    ⟨MvPolynomial.X i.down ^ d, by
      exact (mem_homogeneousSubmodule d _).mpr (by
        simpa only [one_mul] using (isHomogeneous_X ℂ i.down).pow d)⟩
  let z := degreeChartInput n d i.down (degreeCoordinates n d p)
  have hz := evaluation_on_chart n d i.down p
  have hratio : ProjSpace.homogeneousRatioSection ℂ n d p i.down = 1 := by
    unfold ProjSpace.homogeneousRatioSection
    rw [← map_one (Proj.awayToSection _ _).hom]
    apply congrArg (Proj.awayToSection _ _).hom
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, HomogeneousLocalization.val_one]
    let Xᵢ : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X i.down
    exact Localization.mk_self (⟨Xᵢ ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers Xᵢ)
  rw [ProjSpace.homogeneousTwistingLocalSection, hratio, one_smul] at hz
  let t := tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i.down) d
  have hframe := (ProjSpace.isFrameOn_twistingCoordinateSection ℂ n i.down)
    |>.tensorPowSection_monoidalV2 d
  obtain ⟨a, ha⟩ := (hframe (W := V) le_top j).2
    (M.presheaf.map (homOfLE (inf_le_left : V ≤ U)).op s)
  refine ⟨V, inf_le_left, ⟨hx, hi⟩,
    ⟨a • (F.presheaf.map (homOfLE j).op) z, ?_⟩⟩
  change e.app V (a • (F.presheaf.map (homOfLE j).op) z) = _
  rw [Scheme.Modules.Hom.app_smul, ← ha]
  congr 1
  rw [← f5sheaf_hom_naturality_apply e (homOfLE j), hz]
  change M.presheaf.map (homOfLE j).op
    (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t) = _
  exact (M.val.map_comp_apply (homOfLE (le_top : W ≤ ⊤)).op (homOfLE j).op t).symm

private theorem closed_unit_epi {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    Epi (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  let q := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  apply (Scheme.Modules.Hom.epi_iff_locallySurjective q).mpr
  intro U t x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  exact ⟨V, hVU, hxV, f.app_surjective V hV _⟩

private theorem twist_restriction_epi {n d : ℕ} {T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    Epi (hilbertTwistRestriction J (projectiveDegreeTwist n d)) := by
  let L := projectiveDegreeTwist n d
  let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
  let M := (Scheme.Modules.pullback r).obj L
  let q := hilbertTwistRestriction J L
  let U (i : ULift (Fin (n + 1))) := r ⁻¹ᵁ ProjSpace.twistingCover ℂ n i
  have hU : ∀ x, ∃ i, x ∈ U i := by
    intro x
    apply Opens.mem_iSup.mp
    rw [← r.preimage_iSup, ProjSpace.iSup_twistingCover, Scheme.Hom.preimage_top]
    exact Set.mem_univ x
  apply Preadditive.epi_of_cancel_zero q
  intro N g hg
  apply f5sheaf_eq_zero_of_restrict U hU
  intro i
  let W := ProjSpace.twistingCover ℂ n i
  let u := (U i).ι
  let v := r ∣_ W
  let f := J.subschemeι ∣_ U i
  let A := restrictFunctor u
  obtain ⟨frame⟩ := ((ProjSpace.isFrameOn_twistingCoordinateSection ℂ n i.down)
    |>.tensorPowSection_monoidalV2 d).nonempty_pullback_iso_unit W le_top le_rfl
  haveI : IsIso (f5sheaf_pullbackUnit v) := inferInstanceAs
    (IsIso (SheafOfModules.pullbackObjUnitToUnit v.toRingCatSheafHom))
  let e : M.restrict u ≅ f5sheaf_unit (U i).toScheme :=
    (restrictFunctorIsoPullback u).app M ≪≫
    (Scheme.Modules.pullbackComp u r).app L ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι r W).symm).app L ≪≫
    ((Scheme.Modules.pullbackComp v W.ι).app L).symm ≪≫
    (Scheme.Modules.pullback v).mapIso frame ≪≫
    asIso (f5sheaf_pullbackUnit v)
  obtain ⟨c, hc⟩ := ((restrict_unit_quotIso (isPullback_morphismRestrict J.subschemeι (U i)) M)
    |>.comp_left e.inv).trans (unit_of_trivialization f e)
  haveI : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (J.subschemeι ∣_ U i))
  have hc' : (e.inv ≫ A.map q) ≫ c.hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := hc
  haveI : IsIso c.hom := c.isIso_hom
  have hcomp : Epi ((e.inv ≫ A.map q) ≫ c.hom) := hc'.symm ▸ closed_unit_epi f
  haveI : Epi (e.inv ≫ A.map q) :=
    (epi_comp_iff_of_isIso (e.inv ≫ A.map q) c.hom).mp hcomp
  haveI : Epi (A.map q) := epi_of_epi e.inv (A.map q)
  exact (cancel_epi (A.map q)).mp
    (by rw [← A.map_comp, hg, A.map_zero, CategoryTheory.Limits.comp_zero])

theorem projectiveDegreeRestriction_epi_evaluation_aux
    {n d : ℕ} {T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    Epi (f5sheaf_pb (pullback.fst (degreeProjectiveSpace n).hom T.hom)
      (projectiveDegreeEvaluation n d) ≫
      hilbertTwistRestriction J (projectiveDegreeTwist n d)) := by
  let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
  haveI := ambient_evaluation_epi n d
  haveI : Epi ((Scheme.Modules.pullback r).map (projectiveDegreeEvaluation n d)) :=
    Functor.map_epi _ _
  haveI : Epi (f5sheaf_pb r (projectiveDegreeEvaluation n d)) := by
    unfold f5sheaf_pb
    infer_instance
  haveI := twist_restriction_epi (d := d) J
  exact epi_comp _ _

#print axioms projectiveDegreeRestriction_epi_evaluation_aux

end HodgeLean.Foundations.Library.Hilbert
