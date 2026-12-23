module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransferChecks
public import HodgeLean.Foundations.Library.Hilbert.UniformHilbertDegreeAssemblyDefs

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishing
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal

/-! # Proof targets for the Hilbert field-bound adapter -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)
open HodgeLean.Foundations.Curves.Picard.LineBundles (unit unit_isQuasicoherent)
open HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChange
  (closedImmersion_unit_kernel_flatBaseChange)
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransferChecks (EventualRank DegreeBoundAt)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HilbertFieldBoundAdapterProofs

private theorem twist_isQuasicoherent (n d : ℕ) :
    (projectiveDegreeTwist n d).IsQuasicoherent := by
  let X := (degreeProjectiveSpace n).left
  let L := projectiveDegreeTwist n d
  letI : (unit X).IsQuasicoherent := unit_isQuasicoherent X
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((sheafOfModulesEquivalence X).functor.mapIso (MonoidalCategory.leftUnitor L))
    (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n (unit X) d)

private theorem comapSubscheme_isPullback {X Y : Scheme}
    (J : X.IdealSheafData) (a : Y ⟶ X) :
    let I := J.comap a
    IsPullback I.subschemeι
      (Scheme.IdealSheafData.subschemeMap I J a (J.le_map_comap a)) a J.subschemeι := by
  intro I
  apply isPullback_of_isClosedImmersion I.subschemeι J.subschemeι _ a
  · exact (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm
  · rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]

private theorem fieldPoint_model_square {n : ℕ} {K : Type} [Field K]
    (s : Spec (.of K) ⟶ Spec ↧ℂ)
    (e : Proj (homogeneousSubmodule (Fin (n + 1)) K) ≅
      Product (degreeProjectiveSpace n) (Over.mk s))
    (he : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom s = ProjSpace.π K n) :
    IsPullback e.hom (ProjSpace.π K n) (pullback.snd (degreeProjectiveSpace n).hom s)
      (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  exact IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩

-- choice-def: The rank comparison uses only the existence of an isomorphism between these modules.
private def quotientPullbackIso {X Y : Scheme} (a : Y ⟶ X)
    (J : X.IdealSheafData) (M : X.Modules) (N : Y.Modules) [M.IsQuasicoherent]
    (t : (Scheme.Modules.pullback a).obj M ≅ N) :
    (Scheme.Modules.pullback a).obj
      ((pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)) ≅
      (pushforward (J.comap a).subschemeι).obj
        ((Scheme.Modules.pullback (J.comap a).subschemeι).obj N) := by
  let I := J.comap a
  let c := Scheme.IdealSheafData.subschemeMap I J a (J.le_map_comap a)
  let f := (affineRestriction_pullback_iso J.subschemeι I.subschemeι c a
    (comapSubscheme_isPullback J a) M).choose
  exact f ≪≫ (pushforward I.subschemeι).mapIso ((Scheme.Modules.pullback I.subschemeι).mapIso t)

theorem hilbertFieldPoint_eventualRank_aux {n : ℕ} {P : Polynomial ℚ}
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Spec ↧ℂ)
    (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData)
    (hP : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) (Over.mk s)
      (projectiveDegreeTwist n) P J) :
    ∃ e : Proj (homogeneousSubmodule (Fin (n + 1)) K) ≅
        Product (degreeProjectiveSpace n) (Over.mk s),
      e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom s = ProjSpace.π K n ∧
        (∀ d : ℕ, Nonempty
          ((Scheme.Modules.pullback (e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom s)).obj
            (projectiveDegreeTwist n d) ≅ (ProjSpace.twistingSheaf K n).tensorPow d)) ∧
        EventualRank K (J.comap e.hom) P := by
  let φ : ℂ →+* K := (Spec.preimage s).hom
  letI : Algebra ℂ K := φ.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = s := Spec.map_preimage s
  let X := degreeProjectiveSpace n
  have H : IsPullback (ProjSpace.map ℂ K n) (ProjSpace.π K n) X.hom s :=
    hs ▸ ProjSpace.coefficientExtension_isPullback ℂ K n
  let e := H.isoPullback
  have he : e.hom ≫ pullback.snd X.hom s = ProjSpace.π K n := H.isoPullback_hom_snd
  have ht (d : ℕ) : Nonempty
      ((Scheme.Modules.pullback (e.hom ≫ pullback.fst X.hom s)).obj (projectiveDegreeTwist n d) ≅
        (ProjSpace.twistingSheaf K n).tensorPow d) := by
    rw [H.isoPullback_hom_fst]
    exact projectiveTwist_coefficientExtension ℂ K n d
  refine ⟨e, he, ht, ?_⟩
  let L := AlgebraicClosure K
  let σ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let sL := σ ≫ s
  let τ : Over.mk sL ⟶ Over.mk s := Over.homMk σ rfl
  let a := productMap X τ
  let p := pullback.snd X.hom s
  let pL := pullback.snd X.hom sL
  let r := pullback.fst X.hom s
  let rL := pullback.fst X.hom sL
  have ha : a ≫ r = rL := by simp [a, r, rL, productMap]
  have hL : IsPullback a pL p σ := productMap_isPullback X τ
  letI : IsProper p := inferInstanceAs (IsProper (pullback.snd (ProjSpace.π ℂ n) s))
  obtain ⟨b, hb⟩ := hP L sL τ
  refine ⟨b, fun d hd => ?_⟩
  let T := projectiveDegreeTwist n d
  let M := (Scheme.Modules.pullback r).obj T
  let F := (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
  let J' := J.comap a
  let M' := (Scheme.Modules.pullback rL).obj T
  let F' := (pushforward J'.subschemeι).obj ((Scheme.Modules.pullback J'.subschemeι).obj M')
  letI : T.IsQuasicoherent := twist_isQuasicoherent n d
  letI : M.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent r T
  letI : ((Scheme.Modules.pullback J.subschemeι).obj M).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent J.subschemeι M
  letI : F.IsQuasicoherent := isQuasicoherent_affinePushforward J.subschemeι _
  obtain ⟨u⟩ := ht d
  let f := quotientPullbackIso e.hom J M _ ((Scheme.Modules.pullbackComp e.hom r).app T ≪≫ u)
  have hKrank := globalSectionRank_fieldExtension p (ProjSpace.π K n) e.hom
    (fieldPoint_model_square s e he) F _ f
  let t : (Scheme.Modules.pullback a).obj M ≅ M' :=
    (Scheme.Modules.pullbackComp a r).app T ≪≫ (Scheme.Modules.pullbackCongr ha).app T
  let f' := quotientPullbackIso a J M M' t
  have hLrank := globalSectionRank_fieldExtension p pL a hL F F' f'
  let j := J'.subschemeι
  let U := (Scheme.Modules.pullback j).obj M'
  let v := (pushforwardComp j pL).app U ≪≫
    (pushforward (j ≫ pL)).mapIso ((Scheme.Modules.pullbackComp j rL).app T)
  let ev := (SheafOfModules.evaluation (Spec (.of L)).ringCatSheaf (Opposite.op ⊤)).mapIso
    ((sheafOfModulesEquivalence (Spec (.of L))).functor.mapIso v)
  have hr := hKrank.symm.trans (hLrank.trans ev.toLinearEquiv.finrank_eq)
  exact (congrArg (fun m : ℕ => (m : ℚ)) hr).trans (hb d hd).2

#print axioms hilbertFieldPoint_eventualRank_aux

theorem hilbertFieldPoint_degreeBound_aux {n : ℕ} {P : Polynomial ℚ} {d : ℕ}
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Spec ↧ℂ)
    (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData)
    (e : Proj (homogeneousSubmodule (Fin (n + 1)) K) ≅
      Product (degreeProjectiveSpace n) (Over.mk s))
    (he : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom s = ProjSpace.π K n)
    (twistIso : Nonempty
      ((Scheme.Modules.pullback (e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom s)).obj
        (projectiveDegreeTwist n d) ≅ (ProjSpace.twistingSheaf K n).tensorPow d))
    (h : DegreeBoundAt K (J.comap e.hom) P d) :
    let p := pullback.snd (degreeProjectiveSpace n).hom s
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    let F := (pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj
        ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst (degreeProjectiveSpace n).hom s)).obj
          (projectiveDegreeTwist n d)))
    Epi ((pullbackPushforwardAdjunction p).counit.app (kernel q)) ∧
      (∀ (C : (CategoryTheory.Limits.pullback (degreeProjectiveSpace n).hom s).OrderedAffineCover) (i : ℕ),
        Subsingleton ((toOModulePresheaf (R := K) p (kernel q)).HSucc C i) ∧
        Subsingleton ((toOModulePresheaf (R := K) p F).HSucc C i)) ∧
      Module.finrank Γ(Spec (.of K), ⊤) Γ((pushforward p).obj F, ⊤) =
        ⌊P.eval (d : ℚ)⌋₊ := by
  intro p q F
  let r := pullback.fst (degreeProjectiveSpace n).hom s
  let L := projectiveDegreeTwist n d
  let M := (Scheme.Modules.pullback r).obj L
  let I := J.comap e.hom
  let c := Scheme.IdealSheafData.subschemeMap I J e.hom (J.le_map_comap e.hom)
  let N := (ProjSpace.twistingSheaf K n).tensorPow d
  let g := ProjSpace.π K n
  have H := fieldPoint_model_square s e he
  letI : L.IsQuasicoherent := twist_isQuasicoherent n d
  letI hM : M.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent r L
  letI : ((Scheme.Modules.pullback J.subschemeι).obj M).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent J.subschemeι M
  letI hF : F.IsQuasicoherent := isQuasicoherent_affinePushforward J.subschemeι _
  letI : (kernel q).IsQuasicoherent := isQuasicoherent_kernel (M := M) (N := F) q
  letI : IsProper p := inferInstanceAs (IsProper (pullback.snd (ProjSpace.π ℂ n) s))
  obtain ⟨u⟩ := twistIso
  let t := (Scheme.Modules.pullbackComp e.hom r).app L ≪≫ u
  have hJ := comapSubscheme_isPullback J e.hom
  obtain ⟨f, _⟩ := affineRestriction_pullback_iso J.subschemeι I.subschemeι c e.hom hJ M
  obtain ⟨k⟩ := closedImmersion_unit_kernel_flatBaseChange J.subschemeι I.subschemeι c
    e.hom (inferInstance : Flat e.hom) hJ M
  let T := pullbackPushforwardAdjunction I.subschemeι
  let tF := (pushforward I.subschemeι).mapIso ((Scheme.Modules.pullback I.subschemeι).mapIso t)
  let tG := kernel.mapIso (T.unit.app ((Scheme.Modules.pullback e.hom).obj M)) (T.unit.app N)
    t tF (T.unit_naturality t.hom)
  let f' := f ≪≫ tF
  let k' := k ≪≫ tG
  obtain ⟨hE, hC, hR⟩ := h
  have eR := globalSectionRank_fieldExtension p g e.hom H F _ f'
  refine ⟨?_, fun C i => ?_, eR.trans hR⟩
  · let A := Scheme.Modules.pullback e.hom
    let ε := (pullbackPushforwardAdjunction g).counit
    let G := pushforward g ⋙ Scheme.Modules.pullback g
    let η := (pullbackPushforwardAdjunction p).counit.app (kernel q)
    let Nq := kernel (T.unit.app N)
    obtain ⟨z, hz⟩ := pullback_counit_fieldExtension p g e.hom H (kernel q)
    have hz' : A.map η = z.hom ≫ ε.app (A.obj (kernel q)) := hz
    have hnat : G.map k'.hom ≫ ε.app Nq = ε.app (A.obj (kernel q)) ≫ k'.hom :=
      ε.naturality k'.hom
    have hcomp : A.map η ≫ k'.hom = (z ≪≫ G.mapIso k').hom ≫ ε.app Nq := by
      change A.map η ≫ k'.hom = (z.hom ≫ G.map k'.hom) ≫ ε.app Nq
      calc
        A.map η ≫ k'.hom = (z.hom ≫ ε.app (A.obj (kernel q))) ≫ k'.hom :=
          congrArg (fun m => m ≫ k'.hom) hz'
        _ = z.hom ≫ (ε.app (A.obj (kernel q)) ≫ k'.hom) := Category.assoc _ _ _
        _ = z.hom ≫ (G.map k'.hom ≫ ε.app Nq) := congrArg (z.hom ≫ ·) hnat.symm
        _ = _ := (Category.assoc _ _ _).symm
    letI : Epi (ε.app Nq) := hE
    let eCounit := z ≪≫ G.mapIso k'
    letI : IsIso eCounit.hom := eCounit.isIso_hom
    have hEpi : Epi (eCounit.hom ≫ ε.app Nq) := epi_comp _ _
    letI : Epi (A.map η ≫ k'.hom) := hcomp.symm ▸ hEpi
    letI : IsIso k'.inv := k'.isIso_inv
    have hBack : Epi ((A.map η ≫ k'.hom) ≫ k'.inv) := epi_comp _ _
    have hCancel : (A.map η ≫ k'.hom) ≫ k'.inv = A.map η :=
      (Category.assoc (A.map η) k'.hom k'.inv).trans
        ((congrArg (A.map η ≫ ·) k'.hom_inv_id).trans (Category.comp_id (A.map η)))
    have hMap : Epi (A.map η) := hCancel ▸ hBack
    letI : (pushforward e.hom).IsEquivalence :=
      (CechSchemeIsoTransport.pushforwardEquivalenceOfIso e).isEquivalence_functor
    letI : A.IsEquivalence :=
      (pullbackPushforwardAdjunction e.hom).isEquivalence_left_of_isEquivalence_right
    letI : A.ReflectsEpimorphisms := Functor.reflectsEpimorphisms_of_faithful A
    exact A.epi_of_epi_map (f := η) hMap
  · exact ⟨cech_HSucc_subsingleton_of_pullback_iso p g e (kernel q) _ k' C i
      (hC (C.affinePullback e.hom) i).1,
    cech_HSucc_subsingleton_of_pullback_iso p g e F _ f' C i
      (hC (C.affinePullback e.hom) i).2⟩

#print axioms hilbertFieldPoint_degreeBound_aux

theorem uniformHilbertDegreeFieldBound_of_projective_aux (n : ℕ) (P : Polynomial ℚ) (D : ℕ)
    (hD : ∀ (K : Type) [Field K] [CharZero K]
      (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData),
      EventualRank K J P → ∀ d ≥ D, DegreeBoundAt K J P d) :
    UniformHilbertDegreeFieldBound n P := by
  refine ⟨D, ?_⟩
  intro K _ s J hJ d hd
  let φ : ℂ →+* K := (Spec.preimage s).hom
  letI : CharZero K := (RingHom.charZero_iff φ.injective).mp (inferInstance : CharZero ℂ)
  rcases hJ with ⟨_, _, _, _, hP⟩
  obtain ⟨e, he, ht, hRank⟩ := hilbertFieldPoint_eventualRank_aux s J hP
  exact hilbertFieldPoint_degreeBound_aux s J e he (ht d)
    (hD K (J.comap e.hom) hRank d hd)

#print axioms uniformHilbertDegreeFieldBound_of_projective_aux

end HilbertFieldBoundAdapterProofs
end HodgeLean.Foundations.Library.Hilbert
