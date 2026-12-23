module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs

import HodgeLean.Foundations.Library.Curves.Picard.Families.LinearSurjectivityFibres
import HodgeLean.Foundations.Program.SchoenCycleC2AffinePullbackHelpers
import HodgeLean.Ported.Hironaka.Scheme.Modules.AffineLocal
import Mathlib.Algebra.Field.Equiv
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section

open scoped TensorProduct

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Algebraic.ConstantRank (FiniteLocallyFree fibreLinearMap)

open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)

namespace HodgeLean.Foundations.Library.Hilbert

open Scheme.Modules (pullback pullbackComp pullbackCongr restrictFunctor restrictFunctorIsoPullback)
open HodgeLean.Foundations.Curves.Picard.Families (linear_surjective_iff_residueField_surjective)
open HodgeLean.Foundations.Program (s2e_affine_pullback_tilde_iso)

private theorem epi_map_of_natIso {C D : Type*} [Category C] [Category D]
    {G H : C ⥤ D} (e : G ≅ H) {A B : C} (q : A ⟶ B) (hq : Epi (G.map q)) :
    Epi (H.map q) := by
  letI := hq
  exact epi_of_epi_fac (e.hom.naturality q).symm

private def chartResidueMap {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (x : U) :
    Spec (X.residueField (j x)) ⟶ U :=
  Spec.map (inv (j.residueFieldMap x)) ≫ U.fromSpecResidueField x

private theorem chartResidueMap_comp {X U : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] (x : U) :
    chartResidueMap j x ≫ j = X.fromSpecResidueField (j x) := by
  rw [chartResidueMap, Category.assoc, ← j.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

private def chartResiduePullback {X U : Scheme.{0}} (j : U ⟶ X)
    [IsOpenImmersion j] (x : U) :
    pullback (X.fromSpecResidueField (j x)) ≅
      restrictFunctor j ⋙ pullback (chartResidueMap j x) :=
  pullbackCongr (chartResidueMap_comp j x).symm ≪≫
    (pullbackComp (chartResidueMap j x) j).symm ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoPullback j).symm _

private theorem epi_of_epi_sections {R : CommRingCat.{0}} {E F : (Spec R).Modules}
    (q : E ⟶ F) [IsIso F.fromTildeΓ]
    (hq : Epi (moduleSpecΓFunctor.map q)) : Epi q := by
  letI := hq
  let G := tilde.functor R
  have h := (tilde.adjunction (R := R)).counit.naturality q
  change G.map (moduleSpecΓFunctor.map q) ≫ F.fromTildeΓ = E.fromTildeΓ ≫ q at h
  have hmap : Epi (G.map (moduleSpecΓFunctor.map q)) := Functor.map_epi G _
  have htarget : Epi F.fromTildeΓ := IsIso.epi_of_iso F.fromTildeΓ
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (epi_comp' hmap htarget) h.symm

private theorem epi_affine_chart {Y : Scheme.{0}} {E F : Y.Modules} (q : E ⟶ F)
    [E.IsQuasicoherent] [F.IsQuasicoherent] {U : Y.Opens} (hU : IsAffineOpen U)
    (hfin : Module.Finite Γ(Y, U) Γ(F, U))
    (hfibre : ∀ y : Y, Function.Surjective (fibreLinearMap q y)) :
    Epi ((restrictFunctor hU.fromSpec).map q) := by
  let R : CommRingCat.{0} := Γ(Y, U)
  let j : Spec R ⟶ Y := hU.fromSpec
  letI : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let qU := (restrictFunctor j).map q
  let ΓR := moduleSpecΓFunctor (R := R)
  let φ := ΓR.map qU
  haveI : Module.Finite R (ΓR.obj (F.restrict j)) :=
    Module.Finite.equiv (F.topSectionsEquiv hU)
  apply epi_of_epi_sections qU
  apply (ModuleCat.epi_iff_surjective φ).mpr
  apply (linear_surjective_iff_residueField_surjective φ.hom).mpr
  intro point
  let x : Spec R := point
  -- Separate scalar extension to the affine residue field from the
  -- isomorphism identifying it with the residue field on the ambient scheme.
  let K := CommRingCat.of x.asIdeal.ResidueField
  let k := Y.residueField (j x)
  let α : R ⟶ K := CommRingCat.ofHom (algebraMap R K)
  letI : IsIso (j.residueFieldMap x) :=
    inferInstanceAs (IsIso (hU.fromSpec.residueFieldMap x))
  let residueIso := asIso (j.residueFieldMap x)
  let fieldIso : K ≅ k := (Scheme.Spec.residueFieldIso R x).symm ≪≫ residueIso.symm
  let β := fieldIso.hom
  let γ := fieldIso.inv
  have hmap : chartResidueMap j x = Spec.map (α ≫ β) := by
    change Spec.map residueIso.inv ≫ (Spec R).fromSpecResidueField x =
      Spec.map (α ≫ ((Scheme.Spec.residueFieldIso R x).inv ≫ residueIso.inv))
    rw [Spec.map_comp, Spec.map_comp, Category.assoc]
    exact congrArg (fun g ↦ Spec.map residueIso.inv ≫ g)
      (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R x).symm
  let P := pullback (Spec.map (α ≫ β))
  let T := ModuleCat.extendScalars (α ≫ β).hom
  let c := s2e_affine_pullback_tilde_iso R k (α ≫ β)
  let e := chartResiduePullback j x ≪≫
    Functor.isoWhiskerLeft (restrictFunctor j) (pullbackCongr hmap)
  let η := (tilde.adjunction (R := R)).counit
  haveI : IsIso (η.app (F.restrict j)) := inferInstanceAs (IsIso (F.restrict j).fromTildeΓ)
  haveI : IsIso ((P.obj (F.restrict j)).fromTildeΓ) := by
    apply isIso_fromTildeΓ_iff.mpr
    exact ⟨T.obj (ΓR.obj (F.restrict j)),
      ⟨(c.app _).symm ≪≫ P.mapIso (asIso (η.app (F.restrict j)))⟩⟩
  haveI : IsIso (((pullback (Y.fromSpecResidueField (j x))).obj F).fromTildeΓ) := by
    apply isIso_fromTildeΓ_iff.mpr
    exact Functor.essImage.ofIso (e.app F).symm
      (isIso_fromTildeΓ_iff.mp (inferInstanceAs (IsIso (P.obj (F.restrict j)).fromTildeΓ)))
  have hf : Epi ((pullback (Y.fromSpecResidueField (j x))).map q) :=
    epi_of_epi_sections _ ((ModuleCat.epi_iff_surjective _).mpr (hfibre (j x)))
  have hp : Epi (P.map qU) := epi_map_of_natIso e q hf
  haveI : IsIso (η.app (E.restrict j)) := inferInstanceAs (IsIso (E.restrict j).fromTildeΓ)
  have hη := congrArg P.map (η.naturality qU)
  change P.map ((tilde.functor R).map φ ≫ η.app (F.restrict j)) =
    P.map (η.app (E.restrict j) ≫ qU) at hη
  rw [Functor.map_comp, Functor.map_comp] at hη
  have hP : Epi (P.map ((tilde.functor R).map φ)) :=
    (epi_comp_iff_of_isIso _ _).mp (hη.symm ▸ epi_comp (P.map (η.app (E.restrict j))) (P.map qU))
  have ht : Epi (T.map φ) := (tilde.functor k).epi_of_epi_map (epi_map_of_natIso c φ hP)
  have ht' : Epi ((ModuleCat.extendScalars β.hom).map
      ((ModuleCat.extendScalars α.hom).map φ)) :=
    epi_map_of_natIso (ModuleCat.extendScalarsComp α.hom β.hom) φ ht
  have hβ : γ.hom.comp β.hom = RingHom.id K :=
    congrArg CommRingCat.Hom.hom fieldIso.hom_inv_id
  have hβ' := (ModuleCat.extendScalarsComp β.hom γ.hom).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars hβ) ≪≫ ModuleCat.extendScalarsId K
  have hα : Epi ((ModuleCat.extendScalars α.hom).map φ) :=
    epi_map_of_natIso hβ' ((ModuleCat.extendScalars α.hom).map φ)
      (@Functor.map_epi _ _ _ _ (ModuleCat.extendScalars γ.hom) _ _ _ _ ht')
  let W := (ModuleCat.restrictScalars α.hom).obj (ModuleCat.of K K)
  let i : x.asIdeal.ResidueField ≃ₗ[R] W :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r a ↦ Algebra.smul_def r a }
  let iE := TensorProduct.congr i (LinearEquiv.refl R (ΓR.obj (E.restrict j)))
  let iF := TensorProduct.congr i (LinearEquiv.refl R (ΓR.obj (F.restrict j)))
  let ψ := (ModuleCat.extendScalars α.hom).map φ
  have hs : Function.Surjective ψ.hom := (ModuleCat.epi_iff_surjective ψ).mp hα
  let l := φ.hom.lTensor x.asIdeal.ResidueField
  have hcomm (v : x.asIdeal.ResidueField ⊗[R] ΓR.obj (E.restrict j)) :
      iF (l v) = ψ.hom (iE v) := by
    induction v using TensorProduct.inductionOn with
    | tmul r m =>
      change iF (φ.hom.lTensor x.asIdeal.ResidueField (r ⊗ₜ m)) = ψ.hom (iE (r ⊗ₜ m))
      rw [LinearMap.lTensor_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul]
      exact (ModuleCat.ExtendScalars.map_tmul α.hom φ (i r) m).symm
    | add u v hu hv =>
      let D := (ModuleCat.extendScalars α.hom).obj (ΓR.obj (F.restrict j))
      have hleft := (congrArg iF (l.map_add u v)).trans (iF.map_add (l u) (l v))
      have hright := (congrArg ψ.hom (iE.map_add u v)).trans (ψ.hom.map_add (iE u) (iE v))
      have hsum := congrArg₂ (fun a b : D ↦ a + b) hu hv
      exact hleft.trans (hsum.trans hright.symm)
  intro v
  obtain ⟨w, hw⟩ := hs (iF v)
  obtain ⟨u, hu⟩ := iE.surjective w
  exact ⟨u, iF.injective ((hcomm u).trans (congrArg ψ.hom hu |>.trans hw))⟩

theorem epi_of_surjective_residue_sections_aux
    {Y : Scheme.{0}} {E F : Y.Modules} (q : E ⟶ F)
    (hE : E.IsQuasicoherent) (hF : F.IsQuasicoherent) (hfin : F.IsFiniteType)
    (hfibre : ∀ y : Y, Function.Surjective (fibreLinearMap q y)) :
    Epi q := by
  classical
  letI := hE
  letI := hF
  letI := hfin
  choose U hU hx hfinite using F.exists_isAffineOpen_finite_sections
  apply Preadditive.epi_of_cancel_zero q
  intro G g hg
  apply f5sheaf_eq_zero_of_restrict U (fun y ↦ ⟨y, hx y⟩)
  intro y
  let J := restrictFunctor (hU y).fromSpec
  let A := restrictFunctor (U y).ι
  let B := restrictFunctor (hU y).isoSpec.hom
  haveI : Epi (J.map q) := epi_affine_chart q (hU y) (hfinite y) hfibre
  let e : J ⋙ B ≅ A :=
    (Scheme.Modules.restrictFunctorComp (hU y).isoSpec.hom (hU y).fromSpec).symm ≪≫
      Scheme.Modules.restrictFunctorCongr (hU y).isoSpec_hom_fromSpec
  haveI : Epi (A.map q) := epi_map_of_natIso e q (Functor.map_epi B (J.map q))
  exact (cancel_epi (A.map q)).mp (by rw [← A.map_comp, hg, A.map_zero, CategoryTheory.Limits.comp_zero])

private abbrev topSections (X : Scheme.{0}) :=
  SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)

private def freeTopEquiv (X : Scheme.{0}) (n : ℕ) :
    (topSections X).obj (f5sheaf_free X (Fin n)) ≃ₗ[Γ(X, ⊤)] (Fin n → Γ(X, ⊤)) := by
  classical
  let G := topSections X
  letI : G.Additive := by
    dsimp only [G, topSections, SheafOfModules.evaluation]
    infer_instance
  let p (i : Fin n) := (G.map (f5sheaf_freeProj (X := X) i)).hom
  let j (i : Fin n) := (G.map (f5sheaf_ιFree (X := X) i)).hom
  refine LinearEquiv.ofLinearMap (LinearMap.pi p) (∑ i, (j i).comp (LinearMap.proj i)) ?_ ?_
  · apply LinearMap.ext
    intro v
    funext l
    change p l ((∑ i, (j i).comp (LinearMap.proj i)) v) = v l
    have hs : (∑ i, (j i).comp (LinearMap.proj i)) v = ∑ i, j i (v i) :=
      LinearMap.sum_apply _ _ _
    rw [hs, map_sum, Finset.sum_eq_single l]
    · have h : G.map (f5sheaf_ιFree (X := X) l) ≫ G.map (f5sheaf_freeProj l) = 𝟙 _ :=
        (G.map_comp _ _).symm.trans
          ((congrArg G.map ((f5sheaf_ιFree_freeProj l l).trans (if_pos rfl))).trans (G.map_id _))
      exact congrArg (fun g => g.hom (v l)) h
    · intro i _ hi
      have h : G.map (f5sheaf_ιFree (X := X) i) ≫ G.map (f5sheaf_freeProj l) = 0 :=
        (G.map_comp _ _).symm.trans
          ((congrArg G.map ((f5sheaf_ιFree_freeProj i l).trans (if_neg hi))).trans (G.map_zero _ _))
      have hh : (p l).comp (j i) = 0 := congrArg (fun g => g.hom) h
      exact LinearMap.congr_fun hh (v i)
    · exact fun h => (h (Finset.mem_univ l)).elim
  · apply LinearMap.ext
    intro v
    have h : ∑ i : Fin n, G.map (f5sheaf_freeProj (X := X) i ≫ f5sheaf_ιFree i) = 𝟙 _ :=
      (G.map_sum _ _).symm.trans ((congrArg G.map f5sheaf_sum_freeProj).trans (G.map_id _))
    have hh : ∑ i : Fin n, G.map (f5sheaf_freeProj (X := X) i) ≫ G.map (f5sheaf_ιFree i) =
        𝟙 _ := (Finset.sum_congr rfl fun _ _ => (G.map_comp _ _).symm).trans h
    have hlin : ∑ i, (j i).comp (p i) = LinearMap.id := by
      have hv := congrArg (fun g => g.hom) hh
      rw [ModuleCat.hom_sum, ModuleCat.hom_id] at hv
      exact hv
    change (∑ i, (j i).comp (LinearMap.proj i)) (fun i => p i v) = v
    have hv := LinearMap.congr_fun hlin v
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.id_apply] using hv

theorem locallyFreeOfRank_of_residue_finrank_aux
    {Y : Scheme.{0}} (F : Y.Modules) (k : ℕ) (hfree : FiniteLocallyFree F)
    (hrank : ∀ y : Y, Module.finrank (Γ(Spec (Y.residueField y), ⊤))
      Γ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).obj F, ⊤) = k) :
    f5_IsLocallyFreeOfRank k F := by
  intro y
  obtain ⟨U, n, hy, ⟨e⟩⟩ := hfree y
  let x : U.toScheme := ⟨y, hy⟩
  let K := Spec (Y.residueField y)
  let P := pullback (chartResidueMap U.ι x)
  let Fₓ : K.Modules := (pullback (Y.fromSpecResidueField y)).obj F
  let f : Fₓ ≅ f5sheaf_free K (Fin n) :=
    (chartResiduePullback U.ι x).app F ≪≫ P.mapIso e ≪≫
      f5sheaf_pullbackFreeIso (chartResidueMap U.ι x) (Fin n)
  let G : K.Modules ⥤ ModuleCat Γ(K, ⊤) := topSections K
  let i : Γ(Fₓ, ⊤) ≃ₗ[Γ(K, ⊤)] (Fin n → Γ(K, ⊤)) :=
    (Iso.toLinearEquiv (G.mapIso f)).trans (freeTopEquiv K n)
  letI : Field Γ(K, ⊤) :=
    (MulEquiv.isField (Field.toIsField (Y.residueField y))
      (Scheme.ΓSpecIso (Y.residueField y)).commRingCatIsoToRingEquiv.toMulEquiv).toField
  have hd := i.finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin, hrank y] at hd
  exact ⟨U, hy, ⟨hd.symm ▸ e⟩⟩

theorem pushforwardQuotient_baseChange_aux
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) {M N : X.Modules} (q : M ⟶ N)
    (hN : IsIso (pushforwardBaseChangeMap p p' a b w N)) :
    f5sheaf_QuotIso
      ((Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward p).map q))
      (pushforwardBaseChangeMap p p' a b w M ≫
        (Scheme.Modules.pushforward p').map ((Scheme.Modules.pullback a).map q)) := by
  letI := hN
  refine ⟨asIso (pushforwardBaseChangeMap p p' a b w N), ?_⟩
  change _ ≫ pushforwardBaseChangeMap p p' a b w N = _
  let P := Scheme.Modules.pushforward p
  let A := pullback a
  let e := pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p'
  let ε := (Scheme.Modules.pullbackPushforwardAdjunction p).counit
  unfold pushforwardBaseChangeMap
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
  congr 1
  change (((pullback b) ⋙ (pullback p')).map (P.map q)) ≫ e.hom.app (P.obj N) ≫ A.map (ε.app N) =
    (e.hom.app (P.obj M) ≫ A.map (ε.app M)) ≫ A.map q
  have hn := e.hom.naturality (P.map q)
  change (((pullback b) ⋙ (pullback p')).map (P.map q)) ≫ e.hom.app (P.obj N) =
    e.hom.app (P.obj M) ≫ A.map ((pullback p).map (P.map q)) at hn
  have hε := ε.naturality q
  change (pullback p).map (P.map q) ≫ ε.app N = ε.app M ≫ q at hε
  calc
    _ = (e.hom.app (P.obj M) ≫ A.map ((pullback p).map (P.map q))) ≫ A.map (ε.app N) := by
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun v ↦ v ≫ A.map (ε.app N)) hn)
    _ = e.hom.app (P.obj M) ≫ A.map ((pullback p).map (P.map q) ≫ ε.app N) := by
      rw [Category.assoc, A.map_comp]
    _ = _ := by rw [hε, A.map_comp, Category.assoc]

end HodgeLean.Foundations.Library.Hilbert
