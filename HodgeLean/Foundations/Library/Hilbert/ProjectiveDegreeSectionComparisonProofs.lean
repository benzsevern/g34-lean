module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
import HodgeLean.Foundations.Library.BaseChange.FieldExtensionCounit
import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensor
import HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChange
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.BaseChange.SectionUnitSquare
import HodgeLean.Foundations.Library.BaseChange.OpenSectionUnit

/-! # Proof bodies for the degree-section comparison on `ℙⁿ × T`

The comparison over an arbitrary base `T` is the base change of the comparison over the point
`Spec ℂ` followed by the flat base-change map of the pushforward along `T ⟶ Spec ℂ`.
Over the point, global sections of the free sheaf go to the degree-`d` forms, which is the
section equivalence `projectiveTwistSectionEquiv`. Flat base change follows chart by chart
from the flat qcqs section comparison, with the chart transport of
`ProjectiveChartTensorProofs`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveDegreeSectionComparisonProofs

open HodgeLean.Foundations.Algebraic

private theorem pullbackCongr_freeIso {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (I : Type) :
    (Scheme.Modules.pullbackCongr h).hom.app (f5sheaf_free Y I) ≫
        (f5sheaf_pullbackFreeIso g I).hom =
      (f5sheaf_pullbackFreeIso f I).hom := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- The adjoint of a pulled-back evaluation of free generators, for a projection `p` and a
second projection `r`.
Source: Mathlib `Scheme.Modules.pullbackPushforwardAdjunction` (pullback is left adjoint to
pushforward); this is the adjoint of the pulled-back evaluation, the shape of
`projectiveDegreeSectionComparison`. -/
noncomputable def sectionComparison {Y S X : Scheme.{0}} (p : Y ⟶ S) (r : Y ⟶ X) {I : Type} {L : X.Modules}
    (ev : f5sheaf_free X I ⟶ L) :
    f5sheaf_free S I ⟶ (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback r).obj L) :=
  (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
    ((f5sheaf_pullbackFreeIso p I).hom ≫ f5sheaf_pb r ev)

private theorem freeIso_square₀ {Y S Y' S' : Scheme.{0}} (p : Y ⟶ S)
    (p' : Y' ⟶ S') (a : Y' ⟶ Y) (b : S' ⟶ S) (w : p' ≫ b = a ≫ p) (I : Type) :
    (Scheme.Modules.pullback p').map (f5sheaf_pullbackFreeIso b I).inv ≫
        (Scheme.Modules.pullbackComp p' b ≪≫ Scheme.Modules.pullbackCongr w ≪≫
          (Scheme.Modules.pullbackComp a p).symm).hom.app (f5sheaf_free S I) ≫
        (Scheme.Modules.pullback a).map (f5sheaf_pullbackFreeIso p I).hom =
      (f5sheaf_pullbackFreeIso p' I).hom ≫ (f5sheaf_pullbackFreeIso a I).inv := by
  have h2 : (Scheme.Modules.pullback p').map (f5sheaf_pullbackFreeIso b I).inv ≫
      (Scheme.Modules.pullback p').map (f5sheaf_pullbackFreeIso b I).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, (Scheme.Modules.pullback p').map_id]
  rw [← cancel_mono (f5sheaf_pullbackFreeIso a I).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← f5sheaf_pullbackComp_free a p I]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [pullbackCongr_freeIso w I, f5sheaf_pullbackComp_free p' b I, reassoc_of% h2]

/-- The adjoint of the evaluation of free generators along a projection `p`.
Source: Mathlib `Scheme.Modules.pullbackPushforwardAdjunction` (pullback is left adjoint to
pushforward); this is the adjoint of the evaluation itself, with no second projection. -/
noncomputable def sectionComparison₀ {Y S : Scheme.{0}} (p : Y ⟶ S) {I : Type} {L : Y.Modules}
    (ev : f5sheaf_free Y I ⟶ L) : f5sheaf_free S I ⟶ (Scheme.Modules.pushforward p).obj L :=
  (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
    ((f5sheaf_pullbackFreeIso p I).hom ≫ ev)

/-- Under the adjunction, `sectionComparison` corresponds to the pulled-back evaluation. -/
example {Y S X : Scheme.{0}} (p : Y ⟶ S) (r : Y ⟶ X) {I : Type} {L : X.Modules}
    (ev : f5sheaf_free X I ⟶ L) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm
        (sectionComparison p r ev) =
      (f5sheaf_pullbackFreeIso p I).hom ≫ f5sheaf_pb r ev :=
  Equiv.symm_apply_apply _ _

/-- Under the adjunction, `sectionComparison₀` corresponds to the evaluation. -/
example {Y S : Scheme.{0}} (p : Y ⟶ S) {I : Type} {L : Y.Modules}
    (ev : f5sheaf_free Y I ⟶ L) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm
        (sectionComparison₀ p ev) =
      (f5sheaf_pullbackFreeIso p I).hom ≫ ev :=
  Equiv.symm_apply_apply _ _

private theorem sectionComparison₀_baseChange {Y S Y' S' : Scheme.{0}} (p : Y ⟶ S)
    (p' : Y' ⟶ S') (a : Y' ⟶ Y) (b : S' ⟶ S) (w : p' ≫ b = a ≫ p) {I : Type}
    {L : Y.Modules} (ev : f5sheaf_free Y I ⟶ L) :
    sectionComparison p' a ev =
      (f5sheaf_pullbackFreeIso b I).inv ≫
        (Scheme.Modules.pullback b).map (sectionComparison₀ p ev) ≫
        pushforwardBaseChangeMap p p' a b w L := by
  have hmate : (Scheme.Modules.pullback p').map (pushforwardBaseChangeMap p p' a b w L) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction p').counit.app
        ((Scheme.Modules.pullback a).obj L) =
      (Scheme.Modules.pullbackComp p' b ≪≫ Scheme.Modules.pullbackCongr w ≪≫
          (Scheme.Modules.pullbackComp a p).symm).hom.app
          ((Scheme.Modules.pushforward p).obj L) ≫
        (Scheme.Modules.pullback a).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app L) := by
    rw [Scheme.Modules.pullback_counit_eq_baseChange p p' a b w L]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  have hφ : (Scheme.Modules.pullback p).map (sectionComparison₀ p ev) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app L =
      (f5sheaf_pullbackFreeIso p I).hom ≫ ev := by
    have h := Adjunction.homEquiv_counit (Scheme.Modules.pullbackPushforwardAdjunction p) _ _
      (sectionComparison₀ p ev)
    rw [← h]
    exact Equiv.symm_apply_apply _ _
  apply ((Scheme.Modules.pullbackPushforwardAdjunction p').homEquiv _ _).symm.injective
  rw [show ((Scheme.Modules.pullbackPushforwardAdjunction p').homEquiv _ _).symm
      (sectionComparison p' a ev) =
      (f5sheaf_pullbackFreeIso p' I).hom ≫ f5sheaf_pb a ev from Equiv.symm_apply_apply _ _,
    Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [hmate]
  have hnat := (Scheme.Modules.pullbackComp p' b ≪≫ Scheme.Modules.pullbackCongr w ≪≫
    (Scheme.Modules.pullbackComp a p).symm).hom.naturality (sectionComparison₀ p ev)
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, ← Functor.map_comp, hφ]
  simp only [f5sheaf_pb, Functor.map_comp, Category.assoc]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  exact (freeIso_square₀ p p' a b w I).symm

theorem sectionComparison_isIso_of_baseChange₀ {Y S Y' S' : Scheme.{0}} (p : Y ⟶ S)
    (p' : Y' ⟶ S') (a : Y' ⟶ Y) (b : S' ⟶ S) (w : p' ≫ b = a ≫ p) {I : Type}
    {L : Y.Modules} (ev : f5sheaf_free Y I ⟶ L)
    (hc : IsIso (sectionComparison₀ p ev))
    (hbc : IsIso (pushforwardBaseChangeMap p p' a b w L)) :
    IsIso (sectionComparison p' a ev) := by
  rw [sectionComparison₀_baseChange p p' a b w ev]
  infer_instance

/-- Sections over the whole scheme, as a functor on sheaves of modules.
Source: Mathlib `SheafOfModules.evaluation`, at the top open. -/
abbrev topSections (X : Scheme.{0}) :=
  SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)

/-- Sections over the whole scheme of the free sheaf of rank `n` are `n`-tuples of
functions (the inverse sends a tuple to the sum of the generators it weights).
Source: Mathlib `SheafOfModules.free` (the coproduct of copies of the unit sheaf, with the
injections `ιFree` and projections `freeProj` of `f5sheaf_free`); sections over the top open of
a finite biproduct are the finite product of the sections. -/
noncomputable def freeTopEquiv (X : Scheme.{0}) (n : ℕ) :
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
          ((congrArg G.map ((f5sheaf_ιFree_freeProj i l).trans (if_neg hi))).trans
            (G.map_zero _ _))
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

private theorem freeTopEquiv_symm_apply (X : Scheme.{0}) (n : ℕ) (v : Fin n → Γ(X, ⊤)) :
    (freeTopEquiv X n).symm v =
      ∑ i, ((topSections X).map (f5sheaf_ιFree (X := X) i)).hom (v i) := by
  change (∑ i, (((topSections X).map (f5sheaf_ιFree (X := X) i)).hom.comp
    (LinearMap.proj i))) v = _
  exact LinearMap.sum_apply _ _ _

/-- On a morphism, `topSections` is the component of the sheaf map at the top open. -/
example (X : Scheme.{0}) {M N : X.Modules} (f : M ⟶ N) (x : (topSections X).obj M) :
    ((topSections X).map f).hom x = (f.val.app (Opposite.op ⊤)).hom x :=
  rfl

/-- The inverse of `freeTopEquiv` sends a tuple to the weighted sum of the free generators. -/
example (X : Scheme.{0}) (n : ℕ) (v : Fin n → Γ(X, ⊤)) :
    (freeTopEquiv X n).symm v =
      ∑ i, ((topSections X).map (f5sheaf_ιFree (X := X) i)).hom (v i) :=
  freeTopEquiv_symm_apply X n v

private theorem isIso_of_top_bijective_of_subsingleton {Z : Scheme.{0}} [Subsingleton Z]
    {P Q : Z.Modules} (m : P ⟶ Q)
    (h : Function.Bijective (m.val.app (Opposite.op ⊤)).hom) : IsIso m := by
  let B : Unit → Z.Opens := fun _ => ⊤
  have hB : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    apply TopologicalSpace.Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    exact ⟨⊤, ⟨(), rfl⟩, TopologicalSpace.Opens.mem_top x,
      fun z _ => (Subsingleton.elim x z) ▸ hx⟩
  haveI : IsIso ((SheafOfModules.toSheaf Z.ringCatSheaf).map m) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := B) hB
    intro _
    exact (ConcreteCategory.isIso_iff_bijective _).mpr h
  haveI : IsIso ((Scheme.Modules.toPresheaf Z).map m) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf Z.ringCatSheaf).map m)))
  exact isIso_of_reflects_iso m (Scheme.Modules.toPresheaf _)

/-- The degree-`d` basis form of index `j`, as a global section of `𝒪(d)`. -/
private noncomputable abbrev basisSection (n d : ℕ) (j : Fin (projectiveDegreeRank n d)) :
    Γ(projectiveDegreeTwist n d, ⊤) :=
  ProjSpace.polynomialTwistingSection ℂ n d ((degreeCoordinates n d).symm (Pi.single j 1))

private theorem point_generator (n d : ℕ) (j : Fin (projectiveDegreeRank n d)) :
    f5sheaf_ιFree j ≫ sectionComparison₀ (ProjSpace.π ℂ n) (projectiveDegreeEvaluation n d) =
      SheafOfModules.unitToPushforwardObjUnit (ProjSpace.π ℂ n).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (ProjSpace.π ℂ n)).map
          ((projectiveDegreeTwist n d).unitHomEquiv.symm
            ((projectiveDegreeTwist n d).topSection (basisSection n d j))) := by
  unfold sectionComparison₀
  rw [← Adjunction.homEquiv_naturality_left, f5sheaf_pullback_ιFree_freeIso_assoc]
  have hfac : f5sheaf_ιFree j ≫ projectiveDegreeEvaluation n d =
      (projectiveDegreeTwist n d).unitHomEquiv.symm
        ((projectiveDegreeTwist n d).topSection (basisSection n d j)) :=
    Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan _) _ j
  rw [hfac]
  refine ((Scheme.Modules.pullbackPushforwardAdjunction (ProjSpace.π ℂ n)).homEquiv_naturality_right
    (f5sheaf_pullbackUnit (ProjSpace.π ℂ n)) _).trans ?_
  rw [f5sheaf_homEquiv_pullbackUnit]
  rfl

private theorem point_top_apply (n d : ℕ) (j : Fin (projectiveDegreeRank n d))
    (x : Γ(Spec ↧ℂ, ⊤)) :
    ((topSections _).map (f5sheaf_ιFree j ≫
        sectionComparison₀ (ProjSpace.π ℂ n) (projectiveDegreeEvaluation n d))).hom x =
      ((ProjSpace.π ℂ n).appTop x • basisSection n d j : Γ(projectiveDegreeTwist n d, ⊤)) := by
  refine (congrArg (fun (m : f5sheaf_unit (Spec ↧ℂ) ⟶
      (Scheme.Modules.pushforward (ProjSpace.π ℂ n)).obj (projectiveDegreeTwist n d)) =>
        ((topSections (Spec ↧ℂ)).map m).hom x)
    (point_generator n d j)).trans ?_
  exact congrArg (fun (s : Γ(projectiveDegreeTwist n d, ⊤)) => (ProjSpace.π ℂ n).appTop x • s)
    (SheafOfModules.topSection_top _ (basisSection n d j))

private theorem const_top_apply (n : ℕ) (c : ℂ) :
    ((ProjSpace.π ℂ n).constToPresheaf.app (Opposite.op ⊤)).hom c =
      (ProjSpace.π ℂ n).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) := by
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (ProjSpace.π ℂ n).appLE ⊤ ⊤ le_top).hom c =
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (ProjSpace.π ℂ n).app ⊤).hom c
  rw [Scheme.Hom.app_eq_appLE]
  rfl

private theorem coords_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {N : ℕ}
    (e : V ≃ₗ[ℂ] (Fin N → ℂ)) (x : V) :
    x = ∑ j, e x j • e.symm (Pi.single j 1) := by
  apply e.injective
  rw [map_sum]
  simp only [map_smul, LinearEquiv.apply_symm_apply]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Over the point, the comparison sends the global section of the free sheaf with
coordinates `c` to the degree-`d` form with coordinates `c`. -/
theorem point_top_formula (n d : ℕ) (c : Fin (projectiveDegreeRank n d) → ℂ) :
    ((sectionComparison₀ (ProjSpace.π ℂ n) (projectiveDegreeEvaluation n d)).val.app
        (Opposite.op ⊤)).hom
        ((freeTopEquiv (Spec ↧ℂ) (projectiveDegreeRank n d)).symm
          (fun j => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (c j))) =
      (ProjSpace.polynomialTwistingSection ℂ n d ((degreeCoordinates n d).symm c) :
        Γ(projectiveDegreeTwist n d, ⊤)) := by
  have hR : (ProjSpace.polynomialTwistingSection ℂ n d ((degreeCoordinates n d).symm c) :
        Γ(projectiveDegreeTwist n d, ⊤)) =
      ∑ j, ((ProjSpace.π ℂ n).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (c j)) •
        basisSection n d j : Γ(projectiveDegreeTwist n d, ⊤)) := by
    rw [coords_sum (degreeCoordinates n d) ((degreeCoordinates n d).symm c),
      LinearEquiv.apply_symm_apply]
    have h := map_sum (ProjectiveTwistSections.polynomialTwistingSectionLinear ℂ n d)
      (fun j => c j • (degreeCoordinates n d).symm (Pi.single j 1)) Finset.univ
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul]
    change ((ProjSpace.π ℂ n).constToPresheaf.app (Opposite.op ⊤)).hom (c j) •
      basisSection n d j = _
    rw [const_top_apply]
  have hgen : ∀ (j : Fin (projectiveDegreeRank n d)) (y : Γ(Spec ↧ℂ, ⊤)),
      ((sectionComparison₀ (ProjSpace.π ℂ n) (projectiveDegreeEvaluation n d)).val.app
          (Opposite.op ⊤)).hom (((topSections _).map (f5sheaf_ιFree j)).hom y) =
        ((ProjSpace.π ℂ n).appTop y • basisSection n d j : Γ(projectiveDegreeTwist n d, ⊤)) :=
    fun j y => by
      refine Eq.trans ?_ (point_top_apply n d j y)
      rfl
  rw [hR, freeTopEquiv_symm_apply]
  refine (map_sum ((sectionComparison₀ (ProjSpace.π ℂ n) (projectiveDegreeEvaluation n d)).val.app
    (Opposite.op ⊤)).hom _ _).trans ?_
  exact Finset.sum_congr rfl fun j _ => hgen j _

private theorem point_top_bijective (n d : ℕ) :
    Function.Bijective ((sectionComparison₀ (ProjSpace.π ℂ n)
      (projectiveDegreeEvaluation n d)).val.app (Opposite.op ⊤)).hom := by
  let eΓ : ℂ ≃ Γ(Spec ↧ℂ, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.toEquiv
  let g : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d →
      (topSections (Spec ↧ℂ)).obj (f5sheaf_free (Spec ↧ℂ) (Fin (projectiveDegreeRank n d))) :=
    fun P => (freeTopEquiv (Spec ↧ℂ) (projectiveDegreeRank n d)).symm
      (fun j => eΓ (degreeCoordinates n d P j))
  have hg : Function.Bijective g :=
    (freeTopEquiv (Spec ↧ℂ) (projectiveDegreeRank n d)).symm.bijective.comp
      ((Equiv.piCongrRight fun _ => eΓ).bijective.comp (degreeCoordinates n d).bijective)
  refine (Function.Bijective.of_comp_iff _ hg).mp ?_
  have hcomp : (((sectionComparison₀ (ProjSpace.π ℂ n)
      (projectiveDegreeEvaluation n d)).val.app (Opposite.op ⊤)).hom ∘ g) =
      fun P => (ProjSpace.polynomialTwistingSection ℂ n d P :
        Γ(projectiveDegreeTwist n d, ⊤)) := by
    funext P
    have h := point_top_formula n d (degreeCoordinates n d P)
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  exact (congrArg Function.Bijective hcomp).mpr (projectiveTwistSectionEquiv ℂ n d).bijective

section FlatBaseChange

open Opposite
open AlgebraicGeometry.Scheme.Modules hiding pullback
open AlgebraicGeometry.Scheme.Modules (pushforward)
open HodgeLean.Foundations.Library.BaseChange
open scoped TensorProduct

private theorem chartTopCoefficients {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have hid : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE e).op =
      𝟙 (op (⊤ : (Spec Γ(X, U)).Opens)) := Subsingleton.elim _ _
  change (Scheme.ΓSpecIso Γ(X, U)).inv ≫
    (Spec Γ(X, U)).presheaf.map ((eqToHom hU.fromSpec_preimage_self).op ≫
      (homOfLE e).op) = _
  rw [hid, (Spec Γ(X, U)).presheaf.map_id, Category.comp_id]

private noncomputable def chartSectionCoordinates {X Y Z : Scheme.{0}} (p : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U)
    (j : Z ⟶ X) [IsOpenImmersion j] (f : Z ⟶ Spec Γ(Y, U))
    (comm : j ≫ p = f ≫ hU.fromSpec) (range : j.opensRange = p ⁻¹ᵁ U)
    (M : X.Modules) (W : Z.Opens) (hW : W = ⊤) :
    Γ((pushforward p).obj M, U) ≃ₗ[Γ(Y, U)]
      sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W := by
  have pre : j ⁻¹ᵁ (p ⁻¹ᵁ U) = ⊤ := by
    rw [← range, Scheme.Hom.preimage_opensRange]
  let le : W ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U) := (hW.trans pre.symm).le
  let η := sectionUnitOn j M (p ⁻¹ᵁ U) W le
  have appCongr {i i' : Z ⟶ Y} (he : i = i')
      (hi : W ≤ i ⁻¹ᵁ U) (hi' : W ≤ i' ⁻¹ᵁ U) :
      i.appLE U W hi = i'.appLE U W hi' := by
    subst i'
    rfl
  have coeff : p.app U ≫ j.appLE (p ⁻¹ᵁ U) W le =
      f.constToPresheaf.app (op W) := by
    calc
      _ = (j ≫ p).appLE U W _ := by
        rw [p.app_eq_appLE]
        exact Scheme.Hom.appLE_comp_appLE j p U _ W le_rfl le
      _ = (f ≫ hU.fromSpec).appLE U W _ := appCongr comm _ _
      _ = hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge ≫ f.appLE ⊤ W le_top :=
        (Scheme.Hom.appLE_comp_appLE f hU.fromSpec U ⊤ W
          hU.fromSpec_preimage_self.ge (by simp)).symm
      _ = _ := by rw [chartTopCoefficients]; rfl
  let linear : Γ((pushforward p).obj M, U) →ₗ[Γ(Y, U)]
      sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W :=
    { toFun := fun s => (show sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W
          from η (show Γ(M, p ⁻¹ᵁ U) from s))
      map_add' := fun s t => η.map_add s t
      map_smul' := fun r s => by
        let x : Γ(M, p ⁻¹ᵁ U) := s
        let r₀ := p.app U r
        let r₁ := (f.constToPresheaf.app (op W)).hom r
        change η (r₀ • x) = r₁ • η x
        let unit := (pullbackPushforwardAdjunction j).unit.app M
        have hu := Scheme.Modules.Hom.app_smul unit r₀ x
        change unit.app (p ⁻¹ᵁ U) (r₀ • x) =
          j.app (p ⁻¹ᵁ U) r₀ • (show Γ((Scheme.Modules.pullback j).obj M,
            j ⁻¹ᵁ (p ⁻¹ᵁ U)) from unit.app (p ⁻¹ᵁ U) x) at hu
        change ((Scheme.Modules.pullback j).obj M).presheaf.map (homOfLE le).op
            (unit.app (p ⁻¹ᵁ U) (r₀ • x)) = _
        rw [hu, Scheme.Modules.map_smul]
        exact congrArg (fun k : Γ(Y, U) ⟶ Γ(Z, W) => k.hom r • η x) coeff }
  refine LinearEquiv.ofBijective linear ?_
  haveI : IsIso (homOfLE le) := by
    rw [show homOfLE le = eqToHom (hW.trans pre.symm) from Subsingleton.elim _ _]
    infer_instance
  change Function.Bijective η
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback j).obj M).presheaf.map (homOfLE le).op)).comp
    (openImmersion_sectionUnit_bijective j M (p ⁻¹ᵁ U) range.ge)

private theorem chartSectionCoordinates_apply {X Y Z : Scheme.{0}} (p : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U)
    (j : Z ⟶ X) [IsOpenImmersion j] (f : Z ⟶ Spec Γ(Y, U))
    (comm : j ≫ p = f ≫ hU.fromSpec) (range : j.opensRange = p ⁻¹ᵁ U)
    (M : X.Modules) (W : Z.Opens) (hW : W = ⊤)
    (le : W ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U)) (s : Γ((pushforward p).obj M, U)) :
    chartSectionCoordinates p hU j f comm range M W hW s =
      (show sectionModuleOverBase f ((Scheme.Modules.pullback j).obj M) W from
        sectionUnitOn j M (p ⁻¹ᵁ U) W le s) := rfl

set_option maxHeartbeats 400000 in
/-- The chart tensor comparison of a cartesian square is bijective when the base chart
algebra is flat and the morphism is quasi-compact and quasi-separated. -/
private theorem flatChartTensor_bijective
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (cart : IsPullback p' a b p) (N : X.Modules) [N.IsQuasicoherent]
    [QuasiCompact p] [QuasiSeparated p]
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1)
    (hflat : letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
      Module.Flat Γ(Y, U.1) Γ(Y', V.1)) :
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    ∃ t : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((pushforward p).obj N, U.1) →ₗ[Γ(Y', V.1)]
        Γ((pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1),
      IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t ∧ Function.Bijective t := by
  let R := Γ(Y, U.1)
  let A := Γ(Y', V.1)
  letI : Algebra R A := (b.appLE U.1 V.1 h).hom.toAlgebra
  let j := pullback.fst p U.2.fromSpec
  let f := pullback.snd p U.2.fromSpec
  let L := (Scheme.Modules.pullback j).obj N
  let d : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let q := pullback.fst f d
  let g := pullback.snd f d
  have hj : j ≫ p = f ≫ U.2.fromSpec := pullback.condition
  have hd : d ≫ U.2.fromSpec = V.2.fromSpec ≫ b :=
    IsAffineOpen.SpecMap_appLE_fromSpec b U.2 V.2 h
  have outer : IsPullback g (q ≫ j) (V.2.fromSpec ≫ b) p := by
    rw [← hd]
    exact (IsPullback.of_hasPullback f d).flip.paste_vert
      (IsPullback.of_hasPullback p U.2.fromSpec).flip
  let k := cart.lift (g ≫ V.2.fromSpec) (q ≫ j)
    (by rw [Category.assoc, outer.w])
  have hk : k ≫ p' = g ≫ V.2.fromSpec := cart.lift_fst _ _ _
  have hka : k ≫ a = q ≫ j := cart.lift_snd _ _ _
  have targetSquare : IsPullback g k V.2.fromSpec p' := by
    apply IsPullback.of_bot _ hk.symm cart
    simpa only [hka] using outer
  letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (pullback.fst p U.2.fromSpec))
  letI : IsOpenImmersion k := MorphismProperty.of_isPullback targetSquare (show IsOpenImmersion V.2.fromSpec from inferInstance)
  have jr : Scheme.Hom.opensRange j = p ⁻¹ᵁ U.1 := by
    rw [Scheme.Hom.opensRange_pullbackFst, U.2.opensRange_fromSpec]
  have kr : Scheme.Hom.opensRange k = p' ⁻¹ᵁ V.1 := by
    let e := targetSquare.flip.isoPullback
    have he : e.hom ≫ pullback.fst p' V.2.fromSpec = k :=
      targetSquare.flip.isoPullback_hom_fst
    calc
      k.opensRange = (e.hom ≫ pullback.fst p' V.2.fromSpec).opensRange :=
        TopologicalSpace.Opens.ext
          (congrArg (fun m : Limits.pullback f d ⟶ X' => Set.range m) he.symm)
      _ = _ := by rw [Scheme.Hom.opensRange_comp_of_isIso,
        Scheme.Hom.opensRange_pullbackFst, V.2.opensRange_fromSpec]
  let W := q ⁻¹ᵁ (⊤ : (Limits.pullback p U.2.fromSpec).Opens)
  have wt : W = ⊤ := Scheme.Hom.preimage_top q
  let src := chartSectionCoordinates p U.2 j f hj jr N ⊤ rfl
  let dst := chartSectionCoordinates p' V.2 k g hk kr
    ((Scheme.Modules.pullback a).obj N) W wt
  let iso := (Scheme.Modules.pullbackComp k a).app N ≪≫
    (Scheme.Modules.pullbackCongr hka).app N ≪≫
    ((Scheme.Modules.pullbackComp q j).app N).symm
  let φ : sectionModuleOverBase g ((Scheme.Modules.pullback k).obj
        ((Scheme.Modules.pullback a).obj N)) W →ₗ[A]
      sectionModuleOverBase g ((Scheme.Modules.pullback q).obj L) W :=
    { toFun := iso.hom.app W
      map_add' := (iso.hom.app W).hom.map_add
      map_smul' := fun r s => Scheme.Modules.Hom.app_smul iso.hom
        ((g.constToPresheaf.app (op W)).hom r) s }
  let target := dst.trans (LinearEquiv.ofBijective φ
    (ConcreteCategory.bijective_of_isIso (iso.hom.app W)))
  haveI : Module.Flat R A := hflat
  haveI : L.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent j N
  have hb : Function.Bijective (geometricSectionComparison f g q pullback.condition L ⊤) :=
    qcqsSections_flatBaseChange_bijective f g q (IsPullback.of_hasPullback f d) L ⊤
      (isCompact_top_of_quasiCompact f) (isQuasiSeparated_top_of_quasiSeparated f)
  let t := target.symm.toLinearMap.comp
    ((geometricSectionComparison f g q pullback.condition L ⊤).comp
      (src.baseChange R A).toLinearMap)
  refine ⟨t, ?_, target.symm.bijective.comp (hb.comp (src.baseChange R A).bijective)⟩
  change IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t
  intro r s
  have hsrc : (⊤ : (Limits.pullback p U.2.fromSpec).Opens) ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U.1) :=
    (by rw [← jr, Scheme.Hom.preimage_opensRange])
  have hdst : W ≤ k ⁻¹ᵁ (p' ⁻¹ᵁ V.1) := by
    simpa only [← kr, Scheme.Hom.preimage_opensRange] using (le_top : W ≤ ⊤)
  apply target.injective
  let z : Γ((pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1) :=
    sectionUnitOn a N (p ⁻¹ᵁ U.1) (p' ⁻¹ᵁ V.1)
      (pushforwardBaseChange_preimage_le p p' a b w U.1 V.1 h) s
  let unit := (pullbackPushforwardAdjunction q).unit.app L
  have hu : (show sectionModuleOverBase g ((Scheme.Modules.pullback q).obj L) W from
      unit.app ⊤ (src s)) = target z := by
    change unit.app ⊤ (src s) = iso.hom.app W (dst z)
    show unit.app ⊤ (chartSectionCoordinates p U.2 j f hj jr N ⊤ rfl s) =
      iso.hom.app W (chartSectionCoordinates p' V.2 k g hk kr
        ((Scheme.Modules.pullback a).obj N) W wt z)
    rw [chartSectionCoordinates_apply p' V.2 k g hk kr _ W wt hdst,
      chartSectionCoordinates_apply p U.2 j f hj jr N ⊤ rfl hsrc]
    have hs := sectionUnitOn_square a k j q hka N (p ⁻¹ᵁ U.1) (p' ⁻¹ᵁ V.1)
      ⊤ W (pushforwardBaseChange_preimage_le p p' a b w U.1 V.1 h) hsrc hdst le_rfl s
    let τ := (Scheme.Modules.pullbackComp q j).app N
    have cancel (x : Γ((Scheme.Modules.pullback (q ≫ j)).obj N, W)) :
        τ.hom.app W (τ.inv.app W x) = x := by
      have he := congrArg (fun m : (Scheme.Modules.pullback (q ≫ j)).obj N ⟶
          (Scheme.Modules.pullback (q ≫ j)).obj N => m.app W x) τ.inv_hom_id
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using he
    apply (ConcreteCategory.bijective_of_isIso (τ.hom.app W)).injective
    have hunit (x : Γ(L, ⊤)) :
        sectionUnitOn q L ⊤ W le_rfl x = unit.app ⊤ x := by
      change ((Scheme.Modules.pullback q).obj L).presheaf.map
        (homOfLE (le_rfl : W ≤ W)).op (unit.app ⊤ x) = _
      let F := ((Scheme.Modules.pullback q).obj L).presheaf
      have hi : (homOfLE (le_rfl : W ≤ W)).op = 𝟙 (op W) := Subsingleton.elim _ _
      exact (congrArg (fun i : op W ⟶ op W => F.map i (unit.app ⊤ x)) hi).trans
        (congrArg (fun m => m (unit.app ⊤ x)) (F.map_id (op W)))
    exact ((congrArg (fun x => τ.hom.app W x) (hunit _).symm).trans hs.symm).trans
      (cancel _).symm
  change target (target.symm (geometricSectionComparison f g q pullback.condition L ⊤
    ((src.baseChange R A) (r ⊗ₜ[R] s)))) = target (r • z)
  rw [target.apply_symm_apply, LinearEquiv.baseChange_tmul, geometricSectionComparison_tmul]
  exact (congrArg (fun x : sectionModuleOverBase g ((Scheme.Modules.pullback q).obj L) W =>
    r • x) hu).trans (target.map_smul r z).symm


/-- Every algebra over the sections of an affine open of `Spec ℂ` is flat. -/
private theorem flat_over_complexPoint (U : (Spec ↧ℂ).affineOpens) (A : Type) [CommRing A]
    [Algebra Γ(Spec ↧ℂ, U.1) A] : Module.Flat Γ(Spec ↧ℂ, U.1) A := by
  haveI : Subsingleton (Spec ↧ℂ) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  by_cases hU : U.1 = ⊤
  · have hF : IsField Γ(Spec ↧ℂ, U.1) := MulEquiv.isField (Field.toIsField ℂ)
      (((Spec ↧ℂ).presheaf.mapIso (eqToIso hU).op).symm ≪≫
        Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv
    letI : Field Γ(Spec ↧ℂ, U.1) := hF.toField
    infer_instance
  · have hbot : U.1 = ⊥ := by
      refine TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun x hx => hU ?_)
      refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y => ?_)
      rwa [Subsingleton.elim y x]
    haveI : Subsingleton Γ(Spec ↧ℂ, U.1) := by rw [hbot]; infer_instance
    haveI : Module.Free Γ(Spec ↧ℂ, U.1) A := Module.Free.of_subsingleton' _ _
    infer_instance

end FlatBaseChange

end ProjectiveDegreeSectionComparisonProofs

private theorem ProjectiveDegreeSectionComparisonProofs.point_isIso (n d : ℕ) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (ProjSpace.π ℂ n)).homEquiv _ _
      ((f5sheaf_pullbackFreeIso (ProjSpace.π ℂ n) (Fin (projectiveDegreeRank n d))).hom ≫
        projectiveDegreeEvaluation n d)) := by
  haveI : Subsingleton (Spec ↧ℂ) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  exact ProjectiveDegreeSectionComparisonProofs.isIso_of_top_bijective_of_subsingleton _
    (ProjectiveDegreeSectionComparisonProofs.point_top_bijective n d)

private theorem ProjectiveDegreeSectionComparisonProofs.pushforwardBaseChangeMap_isIso_complexPoint
    {X X' T : Scheme.{0}} (p : X ⟶ Spec ↧ℂ) [QuasiCompact p] [QuasiSeparated p] (p' : X' ⟶ T) (a : X' ⟶ X)
    (b : T ⟶ Spec ↧ℂ) (h : IsPullback a p' p b) (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (pushforwardBaseChangeMap p p' a b h.w.symm M) := by
  have hqc := Scheme.Modules.pushforward_isQuasicoherent_of_qcqs p M
  refine
    HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChangeMap_isIso_of_affineChartTensor
    p p' a b h.w.symm M (fun U V hUV => ?_) (fun U V hUV => ?_)
  · obtain ⟨e, -, he⟩ :=
      HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChangeMap_affineChartTensor
        p p' a b h.w.symm M hqc U V hUV
    exact ⟨e, he⟩
  · letI : Algebra Γ(Spec ↧ℂ, U.1) Γ(T, V.1) := (b.appLE U.1 V.1 hUV).hom.toAlgebra
    exact ProjectiveDegreeSectionComparisonProofs.flatChartTensor_bijective p p' a b h.w.symm
      h.flip M U V hUV (ProjectiveDegreeSectionComparisonProofs.flat_over_complexPoint U _)

/-- Over the point, the named comparison vanishes only if the auxiliary comparison
`sectionComparison₀` over `ℙⁿ_ℂ ⟶ Spec ℂ` vanishes: the first is the pullback of the second
along `𝟙 (Spec ℂ)` followed by the base-change isomorphism. -/
theorem ProjectiveDegreeSectionComparisonProofs.sectionComparison₀_eq_zero_of_point (n d : ℕ)
    (h : projectiveDegreeSectionComparison n d (Over.mk (𝟙 (Spec ↧ℂ))) = 0) :
    ProjectiveDegreeSectionComparisonProofs.sectionComparison₀ (ProjSpace.π ℂ n)
      (projectiveDegreeEvaluation n d) = 0 := by
  let L := projectiveDegreeTwist n d
  let X := (degreeProjectiveSpace n).left
  let O : X.Modules := 𝟙_ X.Modules
  haveI : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs ((SheafOfModules.free (R := X.ringCatSheaf) (Fin 1)).IsQuasicoherent))
  haveI : L.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.sheafOfModulesEquivalence X).functor.mapIso (λ_ L))
      (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n O d)
  haveI : QuasiCompact (degreeProjectiveSpace n).hom :=
    inferInstanceAs (QuasiCompact (ProjSpace.π ℂ n))
  haveI : QuasiSeparated (degreeProjectiveSpace n).hom :=
    inferInstanceAs (QuasiSeparated (ProjSpace.π ℂ n))
  have hbc := ProjectiveDegreeSectionComparisonProofs.sectionComparison₀_baseChange
    (degreeProjectiveSpace n).hom (pullback.snd (degreeProjectiveSpace n).hom (𝟙 (Spec ↧ℂ)))
    (pullback.fst (degreeProjectiveSpace n).hom (𝟙 (Spec ↧ℂ))) (𝟙 (Spec ↧ℂ))
    pullback.condition.symm (projectiveDegreeEvaluation n d)
  haveI hY := ProjectiveDegreeSectionComparisonProofs.pushforwardBaseChangeMap_isIso_complexPoint
    (degreeProjectiveSpace n).hom _ _ (𝟙 (Spec ↧ℂ))
    (IsPullback.of_hasPullback (degreeProjectiveSpace n).hom (𝟙 (Spec ↧ℂ))) L
  have h' : ProjectiveDegreeSectionComparisonProofs.sectionComparison
      (pullback.snd (degreeProjectiveSpace n).hom (𝟙 (Spec ↧ℂ)))
      (pullback.fst (degreeProjectiveSpace n).hom (𝟙 (Spec ↧ℂ)))
      (projectiveDegreeEvaluation n d) = 0 := h
  rw [hbc] at h'
  have hF : (Scheme.Modules.pullback (𝟙 (Spec ↧ℂ))).map
      (ProjectiveDegreeSectionComparisonProofs.sectionComparison₀ (degreeProjectiveSpace n).hom
        (projectiveDegreeEvaluation n d)) = 0 := by
    have h₂ := congrArg (fun m => (f5sheaf_pullbackFreeIso (𝟙 (Spec ↧ℂ))
      (Fin (projectiveDegreeRank n d))).hom ≫ m ≫
        inv (pushforwardBaseChangeMap (degreeProjectiveSpace n).hom
          (pullback.snd (degreeProjectiveSpace n).hom (𝟙 (Spec ↧ℂ)))
          (pullback.fst (degreeProjectiveSpace n).hom (𝟙 (Spec ↧ℂ))) (𝟙 (Spec ↧ℂ))
          pullback.condition.symm (projectiveDegreeTwist n d))) h'
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id,
      zero_comp, comp_zero] using h₂
  have hnat := (Scheme.Modules.pullbackId (Spec ↧ℂ)).hom.naturality
    (ProjectiveDegreeSectionComparisonProofs.sectionComparison₀ (degreeProjectiveSpace n).hom
      (projectiveDegreeEvaluation n d))
  rw [hF, zero_comp, Functor.id_map] at hnat
  show ProjectiveDegreeSectionComparisonProofs.sectionComparison₀ (degreeProjectiveSpace n).hom
    (projectiveDegreeEvaluation n d) = 0
  exact (cancel_epi ((Scheme.Modules.pullbackId (Spec ↧ℂ)).hom.app _)).mp
    (hnat.symm.trans comp_zero.symm)

theorem projectiveDegreeSectionComparison_isIso_aux (n d : ℕ) (T : Over (Spec ↧ℂ)) :
    IsIso (projectiveDegreeSectionComparison n d T) := by
  let L := projectiveDegreeTwist n d
  let X := (degreeProjectiveSpace n).left
  let O : X.Modules := 𝟙_ X.Modules
  haveI : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs ((SheafOfModules.free (R := X.ringCatSheaf) (Fin 1)).IsQuasicoherent))
  haveI : L.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.sheafOfModulesEquivalence X).functor.mapIso (λ_ L))
      (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n O d)
  haveI hqc : QuasiCompact (degreeProjectiveSpace n).hom :=
    inferInstanceAs (QuasiCompact (ProjSpace.π ℂ n))
  haveI hqs : QuasiSeparated (degreeProjectiveSpace n).hom :=
    inferInstanceAs (QuasiSeparated (ProjSpace.π ℂ n))
  exact ProjectiveDegreeSectionComparisonProofs.sectionComparison_isIso_of_baseChange₀
    (degreeProjectiveSpace n).hom (pullback.snd (degreeProjectiveSpace n).hom T.hom)
    (pullback.fst (degreeProjectiveSpace n).hom T.hom) T.hom pullback.condition.symm
    (projectiveDegreeEvaluation n d)
    (ProjectiveDegreeSectionComparisonProofs.point_isIso n d)
    (ProjectiveDegreeSectionComparisonProofs.pushforwardBaseChangeMap_isIso_complexPoint
      (degreeProjectiveSpace n).hom _ _ T.hom
      (IsPullback.of_hasPullback (degreeProjectiveSpace n).hom T.hom) L)

end HodgeLean.Foundations.Library.Hilbert
