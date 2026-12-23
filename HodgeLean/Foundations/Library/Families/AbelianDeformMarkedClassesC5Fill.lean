module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesStepsDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
import HodgeLean.Ported.Hironaka.Scheme.Smooth.StandardChart

/-!
# Helpers for the base-change steps C5a–C5c of the marked classes

Support for the bodies of `exists_atlasBaseChange_aux`, `exists_realizes_baseChange_aux` and
`homologyπ_baseChange_aux` in `AbelianDeformMarkedClassesStepsProofs`:

* `exists_chartLift_baseChange`: a chart lift over `π[k, I]` has a base change along
  `SquareZero.specMap k φ`, a chart lift over `π[k, J]` on the same open (C5a);
* `exists_transitions_of_embeddings`: open embeddings of the charts of a lift atlas into a
  marked lift, over the base and compatible with the marks, give a cocycle whose overlap maps
  are those of the embeddings (C5b);
* `homologyπ_baseChange_of_relates`: the change class of base-changed transitions is the image
  of the change class under `id ⊗ φ` (C5c). The proof pushes cycles forward componentwise:
  multiplication by a coefficient `a ∈ I` and the push-forward of the ideal coefficient along
  `φ` are additive maps of the coefficient modules, compatible with restriction, so they act on
  Čech cycles and classes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC5Fill

open HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

/-- A chart lift over `π[k, I]` on an open `U` has a base change along `SquareZero.specMap k φ`: a
chart lift over `π[k, J]` on `U` with a chart morphism whose square is a pullback, which respects
the marks and pulls the lifted opens back. Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150,
checked against source); charts `pullback g (specMap k φ)`. -/
private theorem exists_chartLift_baseChange
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    (C : ChartLift f π[k, I] U) :
    ∃ (C' : ChartLift f π[k, J] U) (m : C'.lift.Y ⟶ C.lift.Y),
      IsPullback m C'.lift.g C.lift.g (SquareZero.specMap k φ) ∧
      C'.lift.reduction ≫ m = C.lift.reduction ∧
      ∀ (W : X.Opens) (h : W ≤ U), C'.liftOpen ⟨W, h⟩ = m ⁻¹ᵁ C.liftOpen ⟨W, h⟩ := by
  let g := C.lift.g
  let s := SquareZero.specMap k φ
  have hb : Spec.map (CommRingCat.ofHom π[k, J]) ≫ s = Spec.map (CommRingCat.ofHom π[k, I]) :=
    SquareZero.basePoint_specMap k φ
  have hsq : C.lift.reduction ≫ g = ((U.ι ≫ f) ≫ Spec.map (CommRingCat.ofHom π[k, J])) ≫ s := by
    rw [C.lift.pullback.w]
    simp only [Category.assoc, hb]
  let red : U.toScheme ⟶ pullback g s :=
    pullback.lift C.lift.reduction ((U.ι ≫ f) ≫ Spec.map (CommRingCat.ofHom π[k, J])) hsq
  have hred : red ≫ pullback.fst g s = C.lift.reduction := pullback.lift_fst _ _ _
  have hpb : IsPullback red (U.ι ≫ f) (pullback.snd g s)
      (Spec.map (CommRingCat.ofHom π[k, J])) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback g s)
    rw [hred, hb]
    exact C.lift.pullback
  have : Smooth (pullback.snd g s) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback g s) C.lift.smooth
  have : IsAffine C.lift.Y := C.affine
  let L : MarkedSmoothLift (U.ι ≫ f) π[k, J] :=
    { Y := pullback g s
      g := pullback.snd g s
      reduction := red
      pullback := hpb
      smooth := inferInstance }
  let lo : {W : X.Opens // W ≤ U} →o (pullback g s).Opens :=
    ⟨fun W => pullback.fst g s ⁻¹ᵁ C.liftOpen W,
      fun _ _ h => Scheme.Hom.preimage_mono _ (C.liftOpen.monotone h)⟩
  refine ⟨{ lift := L
            affine := inferInstanceAs (IsAffine (pullback g s))
            liftOpen := lo
            liftOpen_top := ?_
            liftOpen_reduce := ?_ }, pullback.fst g s, IsPullback.of_hasPullback g s, hred,
    fun W h => rfl⟩
  · change pullback.fst g s ⁻¹ᵁ C.liftOpen ⟨U, le_rfl⟩ = ⊤
    rw [C.liftOpen_top, Scheme.Hom.preimage_top]
  · intro W h
    change red ⁻¹ᵁ (pullback.fst g s ⁻¹ᵁ C.liftOpen ⟨W, h⟩) = U.ι ⁻¹ᵁ W
    rw [← Scheme.Hom.comp_preimage, hred, C.liftOpen_reduce]

/-- Open embeddings `j i` of the charts of a lift atlas into a marked lift `L`, over the base and
compatible with the marks, give a cocycle on the atlas whose overlap maps are those of the
embeddings: on each common open the images of the two lifted opens agree, and the transition is the
overlap map of the two embeddings there. Source: Stacks Project (2026), Tag 01JA (gluing of schemes
along open immersions), as cited for the descent data in `AbelianDeformGluingDefs`; overlap maps of
the embeddings `j'_i` define `e'`. -/
private theorem exists_transitions_of_embeddings
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (L : MarkedSmoothLift f π)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (j : ∀ i, (A.chart i).lift.Y ⟶ L.Y) [∀ i, IsOpenImmersion (j i)]
    (hbase : ∀ i, j i ≫ L.g = (A.chart i).lift.g)
    (hred : ∀ i, (A.chart i).lift.reduction ≫ j i = (K.U i).ι ≫ L.reduction) :
    ∃ e : A.Transitions, e.IsCocycle ∧ ∀ i k W hi hk,
      ∃ h : (j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩ = (j k) ''ᵁ (A.chart k).liftOpen ⟨W, hk⟩,
        (j k).appLE ((j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
            ((A.chart k).liftOpen ⟨W, hk⟩) (by rw [h, (j k).preimage_image_eq]) ≫
            (e.app i k W hi hk).hom =
          (j i).appLE ((j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
            ((A.chart i).liftOpen ⟨W, hi⟩) (by rw [(j i).preimage_image_eq]) := by
  have appLE_eq : ∀ {Y Z : Scheme.{u}} (a b : Y ⟶ Z), a = b → ∀ (V : Z.Opens) (W : Y.Opens)
      (ha : W ≤ a ⁻¹ᵁ V) (hb : W ≤ b ⁻¹ᵁ V), a.appLE V W ha = b.appLE V W hb := by
    rintro _ _ a _ rfl V W ha hb
    rfl
  have isIso_appLE : ∀ {Y Z : Scheme.{u}} (a : Y ⟶ Z) [IsOpenImmersion a] {W : Y.Opens}
      {V : Z.Opens} (h : a ''ᵁ W = V) (hle : W ≤ a ⁻¹ᵁ V), IsIso (a.appLE V W hle) := by
    intro Y Z a _ W V h hle
    subst V
    rw [← a.appIso_hom' W]
    infer_instance
  have hn : IsNilpotent (RingHom.ker π) :=
    ⟨2, by simpa only [pow_two, Ideal.zero_eq_bot] using hI⟩
  have hHome := (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    π hπ hn L.g f L.reduction L.pullback).2.2
  let home : X ≃ₜ L.Y := hHome.homeomorph L.reduction.base
  let V := home.opensCongr
  have hV (W : X.Opens) : L.reduction ⁻¹ᵁ V W = W := V.symm_apply_apply W
  let lift (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) := (A.chart i).liftOpen ⟨W, hi⟩
  have himage (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) : j i ''ᵁ lift i W hi = V W := by
    let C := A.chart i
    have hSurj : Function.Surjective C.lift.reduction :=
      (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
        π hπ hn C.lift.g ((K.U i).ι ≫ f) C.lift.reduction C.lift.pullback).2.2.surjective
    have hcomm : j i ∘ C.lift.reduction = L.reduction ∘ (K.U i).ι := by
      funext x
      change (C.lift.reduction ≫ j i) x = ((K.U i).ι ≫ L.reduction) x
      rw [hred i]
    have hsub : (K.U i).ι ''ᵁ (C.lift.reduction ⁻¹ᵁ lift i W hi) = W := by
      rw [C.liftOpen_reduce, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    apply TopologicalSpace.Opens.ext
    change j i '' (lift i W hi : Set C.lift.Y) = (V W : Set L.Y)
    calc
      _ = j i '' (C.lift.reduction '' (C.lift.reduction ⁻¹ᵁ lift i W hi : Set (K.U i))) :=
        congrArg (fun S : Set C.lift.Y => j i '' S)
          (Set.image_preimage_eq (lift i W hi : Set C.lift.Y) hSurj).symm
      _ = L.reduction '' ((K.U i).ι '' (C.lift.reduction ⁻¹ᵁ lift i W hi : Set (K.U i))) := by
        rw [← Set.image_comp, hcomm, Set.image_comp]
      _ = L.reduction '' (W : Set X) :=
        congrArg (fun O : X.Opens => L.reduction '' (O : Set X)) hsub
      _ = _ := (congrArg (fun O : X.Opens => L.reduction '' (O : Set X)) (hV W).symm).trans
        (Set.image_preimage_eq _ hHome.surjective)
  have hle (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) : lift i W hi ≤ j i ⁻¹ᵁ V W := by
    rw [← himage i hi, (j i).preimage_image_eq]
  have (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      IsIso ((j i).appLE (V W) (lift i W hi) (hle i hi)) :=
    isIso_appLE (j i) (himage i hi) (hle i hi)
  let s (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) : Γ(L.Y, V W) ≅ A.ring i hi :=
    asIso ((j i).appLE (V W) (lift i W hi) (hle i hi))
  have s_base (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      L.g.appLE ⊤ (V W) le_top ≫ (s i W hi).hom =
        (A.chart i).lift.g.appLE ⊤ (lift i W hi) le_top :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans
      (appLE_eq _ _ (hbase i) _ _ _ _)
  have s_reduce (i : K.ι) (W : X.Opens) (hi : W ≤ K.U i) :
      (s i W hi).hom ≫ (A.chart i).reduce hi = L.reduction.appLE (V W) W (hV W).ge := by
    let d := X.homOfLE hi ≫ (A.chart i).lift.reduction
    have hd : d ≫ j i = W.ι ≫ L.reduction := by
      rw [Category.assoc, hred i, ← Category.assoc, Scheme.homOfLE_ι]
    have hdle : ⊤ ≤ d ⁻¹ᵁ lift i W hi := by
      rw [Scheme.Hom.comp_preimage, (A.chart i).liftOpen_reduce, ← Scheme.Hom.comp_preimage,
        Scheme.homOfLE_ι, W.ι_preimage_self]
    change (j i).appLE (V W) (lift i W hi) (hle i hi) ≫
        (d.appLE (lift i W hi) ⊤ hdle ≫ W.topIso.hom) = _
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE,
      appLE_eq _ _ hd (V W) ⊤ _
        (by rw [Scheme.Hom.comp_preimage, hV W, W.ι_preimage_self]),
      ← Scheme.Hom.appLE_comp_appLE W.ι L.reduction (V W) W ⊤ (hV W).ge W.ι_preimage_self.ge,
      Category.assoc, ι_appLE_top_eq_topIso_inv, Iso.inv_hom_id, Category.comp_id]
  have s_res (i : K.ι) {T W : X.Opens} (l : T ≤ W) (hi : W ≤ K.U i) :
      (s i W hi).hom ≫ A.res i l hi =
        L.Y.presheaf.map (homOfLE (V.monotone l)).op ≫ (s i T (l.trans hi)).hom := by
    change (j i).appLE _ _ _ ≫ _ = _ ≫ (j i).appLE _ _ _
    rw [LiftAtlas.res, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  let t (i k : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hk : W ≤ K.U k) :=
    (s k W hk).symm ≪≫ s i W hi
  have s_trans (i k : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hk : W ≤ K.U k) :
      (s k W hk).hom ≫ (t i k W hi hk).hom = (s i W hi).hom :=
    Iso.hom_inv_id_assoc _ _
  let e : A.Transitions := {
    app := t
    overBase i k W hi hk := by
      change _ ≫ (t i k W hi hk).hom = _
      rw [← s_base k W hk, Category.assoc, s_trans, s_base]
    reduce i k W hi hk := by
      rw [← cancel_epi (s k W hk).hom, ← Category.assoc, s_trans, s_reduce, s_reduce]
    restrict i k T W l hi hk := by
      rw [← cancel_epi (s k W hk).hom, ← Category.assoc, s_trans, s_res,
        ← Category.assoc, s_res, Category.assoc, s_trans] }
  refine ⟨e, ?_, ?_⟩
  · intro i k m W hi hk hm
    change (t k m W hk hm).hom ≫ (t i k W hi hk).hom = (t i m W hi hm).hom
    rw [← cancel_epi (s m W hm).hom, ← Category.assoc, s_trans, s_trans, s_trans]
  · intro i k W hi hk
    refine ⟨(himage i hi).trans (himage k hk).symm, ?_⟩
    have hreal (O : L.Y.Opens) (hO : O = V W) (hki : lift k W hk ≤ j k ⁻¹ᵁ O)
        (hii : lift i W hi ≤ j i ⁻¹ᵁ O) :
        (j k).appLE O (lift k W hk) hki ≫ (t i k W hi hk).hom =
          (j i).appLE O (lift i W hi) hii := by
      subst O
      exact s_trans i k W hi hk
    exact hreal _ (himage i hi) _ _

/-! ### C5c: componentwise maps of Čech complexes and the base change of classes -/

section C5c

open Opposite
open Stacks.CategoryTheory.CechComplex (inter interMap interπ)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

section CechMap

variable {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens) {R₁ R₂ : Type u} [CommRing R₁]
  [CommRing R₂] {P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} R₁} {Q : Y.Opensᵒᵖ ⥤ ModuleCat.{u} R₂}
  (m : ∀ V : Y.Opens, P.obj (op V) →+ Q.obj (op V))

/-- The componentwise image of a Čech cochain under additive maps of the coefficients. -/
private noncomputable def cechAddMap (n : ℕ) :
    ((cechComplexFunctor U).obj P).X n →+ ((cechComplexFunctor U).obj Q).X n :=
  (ModuleCat.piIsoPi
      (fun t : Fin (n + 1) → ι => Q.obj (op (inter U t)))).inv.hom.toAddMonoidHom.comp
    (AddMonoidHom.pi fun t => (m _).comp (cechπ U P n t).hom.toAddMonoidHom)

private theorem cechAddMap_π (n : ℕ) (x : ((cechComplexFunctor U).obj P).X n)
    (t : Fin (n + 1) → ι) :
    (cechπ U Q n t).hom (cechAddMap U m n x) = m _ ((cechπ U P n t).hom x) :=
  ConcreteCategory.congr_hom
    (ModuleCat.piIsoPi_inv_kernel_ι.{u, u, u} (fun t : Fin (n + 1) → ι => Q.obj (op (inter U t))) t)
    (fun t => m _ ((cechπ U P n t).hom x))

/-- Two cycles of a Čech complex with the same components are equal. -/
private theorem cycles_eq_of_π {S : Type u} [CommRing S] {T : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S}
    {n : ℕ} {z₁ z₂ : ((cechComplexFunctor U).obj T).cycles n}
    (h : ∀ t, (cechπ U T n t).hom ((((cechComplexFunctor U).obj T).iCycles n).hom z₁) =
      (cechπ U T n t).hom ((((cechComplexFunctor U).obj T).iCycles n).hom z₂)) :
    z₁ = z₂ := by
  apply (ModuleCat.mono_iff_injective (((cechComplexFunctor U).obj T).iCycles n)).mp
    inferInstance
  let Z := fun t : Fin (n + 1) → ι => T.obj (op (inter U t))
  have hc (w : ((cechComplexFunctor U).obj T).X n) (t : Fin (n + 1) → ι) :
      ((ModuleCat.piIsoPi.{u, u, u} Z).hom.hom w) t = (cechπ U T n t).hom w :=
    ConcreteCategory.congr_hom (ModuleCat.piIsoPi_hom_ker_subtype.{u, u, u} Z t) w
  apply (ModuleCat.mono_iff_injective (ModuleCat.piIsoPi.{u, u, u} Z).hom).mp inferInstance
  funext t
  rw [hc, hc, h]

private theorem cech_d_π {S : Type u} [CommRing S] (T : Y.Opensᵒᵖ ⥤ ModuleCat.{u} S) (n : ℕ)
    (x : ((cechComplexFunctor U).obj T).X n) (t : Fin (n + 1 + 1) → ι) :
    (cechπ U T (n + 1) t).hom ((((cechComplexFunctor U).obj T).d n (n + 1)).hom x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (T.map (interMap U t i.succAbove).op).hom ((cechπ U T n (t ∘ i.succAbove)).hom x) := by
  have h := congrArg (fun g => g.hom x) (Stacks.CategoryTheory.CechComplex.d_comp_π U T n t)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply] using h

variable (hm : ∀ (V V' : Y.Opens) (g : V' ⟶ V) (x : P.obj (op V)),
  m V' ((P.map g.op).hom x) = (Q.map g.op).hom (m V x))

include hm in
private theorem cechAddMap_d (n : ℕ) (x : ((cechComplexFunctor U).obj P).X n) :
    cechAddMap U m (n + 1) ((((cechComplexFunctor U).obj P).d n (n + 1)).hom x) =
      (((cechComplexFunctor U).obj Q).d n (n + 1)).hom (cechAddMap U m n x) := by
  let Z := fun t : Fin (n + 1 + 1) → ι => Q.obj (op (inter U t))
  have hc (w : ((cechComplexFunctor U).obj Q).X (n + 1)) (t : Fin (n + 1 + 1) → ι) :
      ((ModuleCat.piIsoPi.{u, u, u} Z).hom.hom w) t = (cechπ U Q (n + 1) t).hom w :=
    ConcreteCategory.congr_hom (ModuleCat.piIsoPi_hom_ker_subtype.{u, u, u} Z t) w
  apply (ModuleCat.mono_iff_injective (ModuleCat.piIsoPi.{u, u, u} Z).hom).mp inferInstance
  funext t
  rw [hc, hc, cechAddMap_π, cech_d_π, cech_d_π, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hm, cechAddMap_π]

/-- The degree-one cycle with the componentwise image of a cycle. -/
private noncomputable def cyclesAddMap (z : ((cechComplexFunctor U).obj P).cycles 1) :
    ((cechComplexFunctor U).obj Q).cycles 1 :=
  ((cechComplexFunctor U).obj Q).cyclesMk
    (cechAddMap U m 1 ((((cechComplexFunctor U).obj P).iCycles 1).hom z)) 2
    (CochainComplex.next ℕ 1) (by
      have h0 : (((cechComplexFunctor U).obj P).d 1 (1 + 1)).hom
          ((((cechComplexFunctor U).obj P).iCycles 1).hom z) = 0 := by
        have h := congrArg (fun g => g.hom z)
          (((cechComplexFunctor U).obj P).iCycles_d 1 (1 + 1))
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] using h
      change (((cechComplexFunctor U).obj Q).d 1 (1 + 1)).hom
        (cechAddMap U m 1 ((((cechComplexFunctor U).obj P).iCycles 1).hom z)) = 0
      rw [← cechAddMap_d U m hm 1, h0, map_zero])

private theorem iCycles_cyclesAddMap (z : ((cechComplexFunctor U).obj P).cycles 1) :
    (((cechComplexFunctor U).obj Q).iCycles 1).hom (cyclesAddMap U m hm z) =
      cechAddMap U m 1 ((((cechComplexFunctor U).obj P).iCycles 1).hom z) :=
  ((cechComplexFunctor U).obj Q).i_cyclesMk _ 2 (CochainComplex.next ℕ 1) _

private theorem cyclesAddMap_add (z₁ z₂ : ((cechComplexFunctor U).obj P).cycles 1) :
    cyclesAddMap U m hm (z₁ + z₂) = cyclesAddMap U m hm z₁ + cyclesAddMap U m hm z₂ := by
  apply (ModuleCat.mono_iff_injective (((cechComplexFunctor U).obj Q).iCycles 1)).mp
    inferInstance
  rw [map_add, iCycles_cyclesAddMap, iCycles_cyclesAddMap, iCycles_cyclesAddMap, map_add,
    map_add]

/-- Componentwise images of cycles with equal classes have equal classes. -/
private theorem π_iCycles_cyclesAddMap (z : ((cechComplexFunctor U).obj P).cycles 1)
    (t : Fin (1 + 1) → ι) :
    (cechπ U Q 1 t).hom ((((cechComplexFunctor U).obj Q).iCycles 1).hom (cyclesAddMap U m hm z)) =
      m _ ((cechπ U P 1 t).hom ((((cechComplexFunctor U).obj P).iCycles 1).hom z)) := by
  rw [iCycles_cyclesAddMap, cechAddMap_π]

private theorem homologyπ_cyclesAddMap_eq {z₁ z₂ : ((cechComplexFunctor U).obj P).cycles 1}
    (h : (((cechComplexFunctor U).obj P).homologyπ 1).hom z₁ =
      (((cechComplexFunctor U).obj P).homologyπ 1).hom z₂) :
    (((cechComplexFunctor U).obj Q).homologyπ 1).hom (cyclesAddMap U m hm z₁) =
      (((cechComplexFunctor U).obj Q).homologyπ 1).hom (cyclesAddMap U m hm z₂) := by
  let CP := (cechComplexFunctor U).obj P
  let CQ := (cechComplexFunctor U).obj Q
  have h0 : (CP.homologyπ 1).hom (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
  have hex : (ShortComplex.mk (CP.toCycles 0 1) (CP.homologyπ 1)
      (CP.toCycles_comp_homologyπ 0 1)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (CP.homologyIsCokernel 0 1 (CochainComplex.prev_nat_succ 0))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (z₁ - z₂) h0
  change (CP.toCycles 0 1).hom b = z₁ - z₂ at hb
  have key : cyclesAddMap U m hm z₁ - cyclesAddMap U m hm z₂ =
      (CQ.toCycles 0 1).hom (cechAddMap U m 0 b) := by
    apply (ModuleCat.mono_iff_injective (CQ.iCycles 1)).mp inferInstance
    have hP : (CP.iCycles 1).hom ((CP.toCycles 0 1).hom b) = (CP.d 0 1).hom b :=
      ConcreteCategory.congr_hom (CP.toCycles_i 0 1) b
    have hQ : (CQ.iCycles 1).hom ((CQ.toCycles 0 1).hom (cechAddMap U m 0 b)) =
        (CQ.d 0 1).hom (cechAddMap U m 0 b) :=
      ConcreteCategory.congr_hom (CQ.toCycles_i 0 1) _
    rw [map_sub, iCycles_cyclesAddMap, iCycles_cyclesAddMap, ← map_sub, ← map_sub, ← hb, hP,
      hQ]
    exact cechAddMap_d U m hm 0 b
  rw [← sub_eq_zero, ← map_sub, key]
  exact ConcreteCategory.congr_hom (CQ.toCycles_comp_homologyπ 0 1) _

end CechMap

local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

section Coefficients

/-- The structure map of a composite with `Spec.map π` is the structure map after `π`. -/
private theorem algebraMap_comp_spec {R' R : Type u} [CommRing R'] [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (π : R' →+* R) (W : X.Opens) (r : R') :
    @algebraMap R' Γ(X, W) _ _ (sectionAlg (f ≫ σ[π]) W) r =
      @algebraMap R Γ(X, W) _ _ (sectionAlg f W) (π r) := by
  have h3 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom π)
  have h4 : (σ[π]).appLE ⊤ ⊤ le_top = (σ[π]).appTop := Scheme.Hom.appLE_eq_app _
  have key : (Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ (f ≫ σ[π]).appLE ⊤ W le_top =
      CommRingCat.ofHom π ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ W le_top := by
    rw [← Scheme.Hom.appLE_comp_appLE f σ[π] ⊤ ⊤ W le_top le_top, h4, ← Category.assoc, ← h3,
      Category.assoc]
  exact congrArg (fun F => F.hom r) key

/-- A morphism over `Spec.map ψ` carries structure maps to structure maps after `ψ`. -/
private theorem appLE_algebraMap {Y Y' : Scheme.{u}} {R₁ R₂ : Type u} [CommRing R₁]
    [CommRing R₂] (g : Y ⟶ Spec (CommRingCat.of R₁)) (g' : Y' ⟶ Spec (CommRingCat.of R₂))
    (m : Y' ⟶ Y) (ψ : R₁ →+* R₂) (hw : m ≫ g = g' ≫ σ[ψ]) (L : Y.Opens) (L' : Y'.Opens)
    (hL : L' ≤ m ⁻¹ᵁ L) (r : R₁) :
    (m.appLE L L' hL).hom (@algebraMap R₁ Γ(Y, L) _ _ (sectionAlg g L) r) =
      @algebraMap R₂ Γ(Y', L') _ _ (sectionAlg g' L') (ψ r) := by
  have appLE_eq : ∀ (a b : Y' ⟶ Spec (CommRingCat.of R₁)), a = b →
      ∀ (ha : L' ≤ a ⁻¹ᵁ ⊤) (hb : L' ≤ b ⁻¹ᵁ ⊤), a.appLE ⊤ L' ha = b.appLE ⊤ L' hb := by
    rintro a _ rfl ha hb
    rfl
  have h3 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)
  have h4 : (σ[ψ]).appLE ⊤ ⊤ le_top = (σ[ψ]).appTop := Scheme.Hom.appLE_eq_app _
  have k1 : g.appLE ⊤ L le_top ≫ m.appLE L L' hL = (m ≫ g).appLE ⊤ L' le_top :=
    Scheme.Hom.appLE_comp_appLE m g ⊤ L L' le_top hL
  have k2 : (m ≫ g).appLE ⊤ L' le_top = (g' ≫ σ[ψ]).appLE ⊤ L' le_top :=
    appLE_eq _ _ hw _ _
  have k3 : (σ[ψ]).appLE ⊤ ⊤ le_top ≫ g'.appLE ⊤ L' le_top = (g' ≫ σ[ψ]).appLE ⊤ L' le_top :=
    Scheme.Hom.appLE_comp_appLE g' σ[ψ] ⊤ ⊤ L' le_top le_top
  have k4 : g.appLE ⊤ L le_top ≫ m.appLE L L' hL = (σ[ψ]).appTop ≫ g'.appLE ⊤ L' le_top :=
    k1.trans (k2.trans (k3.symm.trans (congrArg (· ≫ g'.appLE ⊤ L' le_top) h4)))
  have key : (Scheme.ΓSpecIso (CommRingCat.of R₁)).inv ≫ g.appLE ⊤ L le_top ≫ m.appLE L L' hL =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of R₂)).inv ≫
        g'.appLE ⊤ L' le_top :=
    (congrArg ((Scheme.ΓSpecIso (CommRingCat.of R₁)).inv ≫ ·) k4).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g'.appLE ⊤ L' le_top) h3.symm).trans (Category.assoc _ _ _)))
  exact congrArg (fun F => F.hom r) key

variable {X : Scheme.{u}} {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
  (p₁ : X ⟶ Spec (CommRingCat.of R₁)) (p₂ : X ⟶ Spec (CommRingCat.of R₂))
  (I₁ I₂ : Type u) [AddCommGroup I₁] [Module R₁ I₁] [AddCommGroup I₂] [Module R₂ I₂]

/-- Additive maps of the coefficient modules on every open, linear over the sections,
compatible with the base rings and with restriction. -/
private structure CoeffMap where
  map : ∀ W : X.Opens, (letI := sectionAlg p₁ W; Γ(X, W) ⊗[R₁] I₁) →+
    (letI := sectionAlg p₂ W; Γ(X, W) ⊗[R₂] I₂)
  map_smul : ∀ (W : X.Opens) (a : Γ(X, W)) (t : letI := sectionAlg p₁ W; Γ(X, W) ⊗[R₁] I₁),
    letI := sectionAlg p₁ W
    letI := sectionAlg p₂ W
    map W (a • t) = a • map W t
  scalars : ∀ (W : X.Opens) (r : R₂), ∃ r' : R₁,
    @algebraMap R₂ Γ(X, W) _ _ (sectionAlg p₂ W) r =
      @algebraMap R₁ Γ(X, W) _ _ (sectionAlg p₁ W) r'
  restrict : ∀ {V W : X.Opens} (e : V ≤ W) (t : letI := sectionAlg p₁ W; Γ(X, W) ⊗[R₁] I₁),
    map V (restrictIdealCoefficient p₁ I₁ e t) = restrictIdealCoefficient p₂ I₂ e (map W t)

variable {p₁ p₂ I₁ I₂}

/-- A coefficient map carries derivations to derivations. -/
private noncomputable def CoeffMap.derivation (L : CoeffMap p₁ p₂ I₁ I₂) (W : X.Opens)
    (D : derivationsAt p₁ I₁ W) : derivationsAt p₂ I₂ W :=
  letI := sectionAlg p₁ W
  letI := sectionAlg p₂ W
  have hs : ∀ (a : Γ(X, W)) (t : Γ(X, W) ⊗[R₁] I₁), L.map W (a • t) = a • L.map W t :=
    L.map_smul W
  { toFun := fun x => L.map W (D x)
    map_add' := fun x y => by simp only [map_add]
    map_smul' := fun r x => by
      obtain ⟨r', hr⟩ := L.scalars W r
      have hr' : algebraMap R₂ Γ(X, W) r = algebraMap R₁ Γ(X, W) r' := hr
      have hx : r • x = r' • x := by rw [Algebra.smul_def, Algebra.smul_def, hr']
      change L.map W (D (r • x)) = r • L.map W (D x)
      rw [hx, D.map_smul, ← algebraMap_smul Γ(X, W) r' (D x), hs, ← hr', algebraMap_smul]
    map_one_eq_zero' := by
      change L.map W (D 1) = 0
      rw [D.map_one_eq_zero, map_zero]
    leibniz' := fun a b => by
      change L.map W (D (a * b)) = a • L.map W (D b) + b • L.map W (D a)
      rw [D.leibniz, map_add, hs, hs] }

/-- A coefficient map carries compatible derivations to compatible derivations. -/
private noncomputable def CoeffMap.on (L : CoeffMap p₁ p₂ I₁ I₂) (V : X.Opens) :
    derivationsOn p₁ I₁ V →+ derivationsOn p₂ I₂ V where
  toFun D := ⟨fun W => L.derivation W.val (D.val W), fun V' W e x => by
    change restrictIdealCoefficient p₂ I₂ e (L.map W.val (D.val W x)) =
      L.map V'.val (D.val V' (sectionRes p₂ e x))
    rw [← L.restrict e]
    exact congrArg (L.map V'.val) (D.property V' W e x)⟩
  map_zero' := Subtype.ext (funext fun W => by
    let := sectionAlg p₂ W.val
    exact Derivation.ext fun _ => map_zero (L.map W.val))
  map_add' D E := Subtype.ext (funext fun W => by
    let := sectionAlg p₂ W.val
    exact Derivation.ext fun _ => map_add (L.map W.val) _ _)

end Coefficients

section Split

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J]

/-- Multiplication by a coefficient as an additive map. -/
private noncomputable def muMap (a : I) (W : X.Opens) :
    (letI := sectionAlg f W; Γ(X, W) ⊗[k] k) →+
      (letI := sectionAlg (f ≫ σ[π[k, I]]) W;
        Γ(X, W) ⊗[TrivSqZeroExt k I] RingHom.ker π[k, I]) where
  toFun := idealTensorCoeff f I a W
  map_zero' := by simp only [idealTensorCoeff, map_zero, TensorProduct.zero_tmul]
  map_add' t t' := by simp only [idealTensorCoeff, map_add, TensorProduct.add_tmul]

/-- Multiplication by a coefficient as a coefficient map. -/
private noncomputable def muCoeff (a : I) :
    CoeffMap f (f ≫ σ[π[k, I]]) k (RingHom.ker π[k, I]) where
  map := muMap f a
  map_smul W x t := by
    let := sectionAlg f W
    let := sectionAlg (f ≫ σ[π[k, I]]) W
    show muMap f a W (x • t) = x • muMap f a W t
    induction t using TensorProduct.inductionOn with
    | tmul g c =>
      rw [TensorProduct.smul_tmul']
      show (TensorProduct.rid k Γ(X, W) ((x • g) ⊗ₜ[k] c)) ⊗ₜ[TrivSqZeroExt k I] _ =
        x • ((TensorProduct.rid k Γ(X, W) (g ⊗ₜ[k] c)) ⊗ₜ[TrivSqZeroExt k I] _)
      rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, mul_smul_comm]
    | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', smul_add]
  scalars W r := ⟨π[k, I] r, algebraMap_comp_spec f π[k, I] W r⟩
  restrict {V W} e t := by
    let := sectionAlg f V
    let := sectionAlg f W
    let := sectionAlg (f ≫ σ[π[k, I]]) V
    let := sectionAlg (f ≫ σ[π[k, I]]) W
    induction t using TensorProduct.inductionOn with
    | tmul g c =>
      show (TensorProduct.rid k Γ(X, V) (TensorProduct.map (sectionRes f e).toLinearMap
          LinearMap.id (g ⊗ₜ[k] c))) ⊗ₜ[TrivSqZeroExt k I] _ =
        TensorProduct.map (sectionRes (f ≫ σ[π[k, I]]) e).toLinearMap LinearMap.id
          ((TensorProduct.rid k Γ(X, W) (g ⊗ₜ[k] c)) ⊗ₜ[TrivSqZeroExt k I] _)
      rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
      congr 1
      exact (map_smul (sectionRes f e) c g).symm
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

variable {f}

/-- The coefficient map `ker π[k, I] → ker π[k, J]` induced by `φ`. -/
private noncomputable def psiMap (φ : I →ₗ[k] J) : RingHom.ker π[k, I] →+ RingHom.ker π[k, J] where
  toFun m := ⟨TrivSqZeroExt.map φ m.val,
    RingHom.mem_ker.mpr ((TrivSqZeroExt.fst_map φ m.val).trans (RingHom.mem_ker.mp m.2))⟩
  map_zero' := Subtype.ext (map_zero (TrivSqZeroExt.map φ))
  map_add' m m' := Subtype.ext (map_add (TrivSqZeroExt.map φ) m.val m'.val)

variable (f) in
/-- Pushing the ideal coefficient forward along `φ` on one open. -/
private noncomputable def betaMap (φ : I →ₗ[k] J) (W : X.Opens) :
    (letI := sectionAlg (f ≫ σ[π[k, I]]) W;
      Γ(X, W) ⊗[TrivSqZeroExt k I] RingHom.ker π[k, I]) →+
    (letI := sectionAlg (f ≫ σ[π[k, J]]) W;
      Γ(X, W) ⊗[TrivSqZeroExt k J] RingHom.ker π[k, J]) :=
  letI := sectionAlg f W
  letI := sectionAlg (f ≫ σ[π[k, I]]) W
  letI := sectionAlg (f ≫ σ[π[k, J]]) W
  TensorProduct.liftAddHom
    { toFun := fun g =>
        { toFun := fun m => g ⊗ₜ[TrivSqZeroExt k J] psiMap φ m
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun m m' => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun m => TensorProduct.zero_tmul _ _
      map_add' := fun g g' => AddMonoidHom.ext fun m => TensorProduct.add_tmul _ _ _ }
    (fun r g m => by
      have hpsi : psiMap φ (r • m) = TrivSqZeroExt.map φ r • psiMap φ m :=
        Subtype.ext (map_mul (TrivSqZeroExt.map φ) r m.val)
      have hg : r • g = TrivSqZeroExt.map φ r • g := by
        rw [Algebra.smul_def, Algebra.smul_def, algebraMap_comp_spec f π[k, I] W r,
          algebraMap_comp_spec f π[k, J] W (TrivSqZeroExt.map φ r)]
        exact congrArg (fun c => @algebraMap k Γ(X, W) _ _ (sectionAlg f W) c * g)
          (TrivSqZeroExt.fst_map φ r).symm
      change (r • g) ⊗ₜ[TrivSqZeroExt k J] psiMap φ m =
        g ⊗ₜ[TrivSqZeroExt k J] psiMap φ (r • m)
      rw [hpsi, ← TensorProduct.smul_tmul, hg])

private theorem betaMap_tmul (φ : I →ₗ[k] J) (W : X.Opens) (g : Γ(X, W))
    (m : RingHom.ker π[k, I]) :
    betaMap f φ W (letI := sectionAlg (f ≫ σ[π[k, I]]) W; g ⊗ₜ[TrivSqZeroExt k I] m) =
      (letI := sectionAlg (f ≫ σ[π[k, J]]) W; g ⊗ₜ[TrivSqZeroExt k J] psiMap φ m) :=
  rfl

/-- Pushing the ideal coefficient forward along `φ` as a coefficient map. -/
private noncomputable def betaCoeff (φ : I →ₗ[k] J) :
    CoeffMap (f ≫ σ[π[k, I]]) (f ≫ σ[π[k, J]]) (RingHom.ker π[k, I]) (RingHom.ker π[k, J]) where
  map := betaMap f φ
  map_smul W x t := by
    let := sectionAlg (f ≫ σ[π[k, I]]) W
    let := sectionAlg (f ≫ σ[π[k, J]]) W
    show betaMap f φ W (x • t) = x • betaMap f φ W t
    induction t using TensorProduct.inductionOn with
    | tmul g m =>
      rw [TensorProduct.smul_tmul']
      show (x • g) ⊗ₜ[TrivSqZeroExt k J] psiMap φ m = x • (g ⊗ₜ[TrivSqZeroExt k J] psiMap φ m)
      rw [TensorProduct.smul_tmul']
    | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', smul_add]
  scalars W r := ⟨TrivSqZeroExt.inl (π[k, J] r), by
    rw [algebraMap_comp_spec, algebraMap_comp_spec]
    rfl⟩
  restrict {V W} e t := by
    let := sectionAlg (f ≫ σ[π[k, I]]) V
    let := sectionAlg (f ≫ σ[π[k, I]]) W
    let := sectionAlg (f ≫ σ[π[k, J]]) V
    let := sectionAlg (f ≫ σ[π[k, J]]) W
    induction t using TensorProduct.inductionOn with
    | tmul g m =>
      show betaMap f φ V (TensorProduct.map (sectionRes (f ≫ σ[π[k, I]]) e).toLinearMap
          LinearMap.id (g ⊗ₜ[TrivSqZeroExt k I] m)) =
        TensorProduct.map (sectionRes (f ≫ σ[π[k, J]]) e).toLinearMap LinearMap.id
          (betaMap f φ W (g ⊗ₜ[TrivSqZeroExt k I] m))
      rw [TensorProduct.map_tmul, betaMap_tmul, betaMap_tmul, TensorProduct.map_tmul]
      rfl
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

private theorem betaMap_idealTensorCoeff (φ : I →ₗ[k] J) (a : I) (W : X.Opens)
    (t : letI := sectionAlg f W; Γ(X, W) ⊗[k] k) :
    betaMap f φ W (idealTensorCoeff f I a W t) = idealTensorCoeff f J (φ a) W t := by
  have hpsi : psiMap φ (⟨TrivSqZeroExt.inr a, RingHom.mem_ker.mpr (TrivSqZeroExt.fst_inr k a)⟩ :
      RingHom.ker π[k, I]) =
      ⟨TrivSqZeroExt.inr (φ a), RingHom.mem_ker.mpr (TrivSqZeroExt.fst_inr k (φ a))⟩ :=
    Subtype.ext (TrivSqZeroExt.map_inr φ a)
  exact congrArg (fun m => (letI := sectionAlg (f ≫ σ[π[k, J]]) W;
    (letI := sectionAlg f W; TensorProduct.rid k Γ(X, W) t) ⊗ₜ[TrivSqZeroExt k J] m)) hpsi

variable {K : X.OrderedAffineCover} {φ : I →ₗ[k] J} {A : LiftAtlas π[k, I] f K}
  {A' : LiftAtlas π[k, J] f K}

private theorem sectionMap_reduce (B : AtlasBaseChange φ A A') (i : K.ι) {W : X.Opens}
    (h : W ≤ K.U i) : B.sectionMap i h ≫ (A'.chart i).reduce h = (A.chart i).reduce h := by
  have appLE_eq : ∀ (a b : W.toScheme ⟶ (A.chart i).lift.Y), a = b →
      ∀ (ha : ⊤ ≤ a ⁻¹ᵁ (A.chart i).liftOpen ⟨W, h⟩) (hb : ⊤ ≤ b ⁻¹ᵁ (A.chart i).liftOpen ⟨W, h⟩),
        a.appLE ((A.chart i).liftOpen ⟨W, h⟩) ⊤ ha = b.appLE ((A.chart i).liftOpen ⟨W, h⟩) ⊤ hb := by
    rintro a _ rfl ha hb
    rfl
  have gen : ∀ (p' : ⊤ ≤ (X.homOfLE h ≫ (A'.chart i).lift.reduction) ⁻¹ᵁ
        (A'.chart i).liftOpen ⟨W, h⟩)
      (p : ⊤ ≤ (X.homOfLE h ≫ (A.chart i).lift.reduction) ⁻¹ᵁ (A.chart i).liftOpen ⟨W, h⟩)
      {Z : CommRingCat.{u}} (q : Γ(W.toScheme, ⊤) ⟶ Z),
      B.sectionMap i h ≫ (X.homOfLE h ≫ (A'.chart i).lift.reduction).appLE
          ((A'.chart i).liftOpen ⟨W, h⟩) ⊤ p' ≫ q =
        (X.homOfLE h ≫ (A.chart i).lift.reduction).appLE ((A.chart i).liftOpen ⟨W, h⟩) ⊤ p ≫
          q := by
    intro p' p Z q
    unfold AtlasBaseChange.sectionMap
    rw [Scheme.Hom.appLE_comp_appLE_assoc]
    congr 1
    exact appLE_eq _ _ (by rw [Category.assoc, B.reduction i]) _ _
  exact gen _ _ _

private theorem sectionMap_algebraMap (B : AtlasBaseChange φ A A') (i : K.ι) {W : X.Opens}
    (h : W ≤ K.U i) (r : TrivSqZeroExt k I) :
    (B.sectionMap i h).hom (@algebraMap _ _ _ _
        (sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, h⟩)) r) =
      @algebraMap _ _ _ _ (sectionAlg (A'.chart i).lift.g ((A'.chart i).liftOpen ⟨W, h⟩))
        (TrivSqZeroExt.map φ r) :=
  appLE_algebraMap _ _ (B.chartMap i) (TrivSqZeroExt.map φ).toRingHom (B.isPullback i).w _ _ _ r

private theorem coeff_betaMap (B : AtlasBaseChange φ A A') (i : K.ι) {W : X.Opens}
    (h : W ≤ K.U i) (hW : IsAffineOpen W)
    (t : letI := sectionAlg (f ≫ σ[π[k, I]]) W;
      Γ(X, W) ⊗[TrivSqZeroExt k I] RingHom.ker π[k, I]) :
    (A'.idealSections i W h hW).coeff (betaMap f φ W t) =
      (B.sectionMap i h).hom ((A.idealSections i W h hW).coeff t) := by
  let := sectionAlg (f ≫ σ[π[k, I]]) W
  let := sectionAlg (f ≫ σ[π[k, J]]) W
  induction t using TensorProduct.inductionOn with
  | tmul g m =>
    obtain ⟨x, rfl⟩ := (A.idealSections i W h hW).surj g
    have h1 := (A.idealSections i W h hW).coeff_tmul x m
    have h2 := (A'.idealSections i W h hW).coeff_tmul ((B.sectionMap i h).hom x) (psiMap φ m)
    have h3 : ((A'.chart i).reduce h).hom ((B.sectionMap i h).hom x) =
        ((A.chart i).reduce h).hom x :=
      ConcreteCategory.congr_hom (sectionMap_reduce B i h) x
    rw [h3] at h2
    rw [betaMap_tmul, h2, h1, map_mul, sectionMap_algebraMap]
    rfl
  | add t t' ht ht' =>
    exact Eq.trans (congrArg (A'.idealSections i W h hW).coeff (map_add (betaMap f φ W) t t'))
      (Eq.trans (map_add (A'.idealSections i W h hW).coeff _ _)
        (Eq.trans (congrArg₂ (· + ·) ht ht')
          (Eq.trans (map_add (B.sectionMap i h).hom _ _).symm
            (congrArg (B.sectionMap i h).hom
              (map_add (A.idealSections i W h hW).coeff t t').symm))))

private theorem changesBy_component (B : AtlasBaseChange φ A A') {e₀ e : A.Transitions}
    {e₀' e' : A'.Transitions} (h₀ : B.Relates e₀ e₀') (h : B.Relates e e')
    {z : (derivationCech (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I]) K).cycles 1}
    {z' : (derivationCech (f ≫ σ[π[k, J]]) (RingHom.ker π[k, J]) K).cycles 1}
    (hz : e₀.ChangesBy e z) (hz' : e₀'.ChangesBy e' z') (s : Fin 2 → K.ι) (W : X.Opens)
    (hs : W ≤ inter K.U s) (hW : IsAffineOpen W) (g : Γ(X, W)) :
    ((cechπ K.U (derivationPresheaf (f ≫ σ[π[k, J]]) (RingHom.ker π[k, J])) 1 s).hom
        (((derivationCech (f ≫ σ[π[k, J]]) (RingHom.ker π[k, J]) K).iCycles 1).hom z')).val
        ⟨W, hs, hW⟩ g =
      betaMap f φ W (((cechπ K.U (derivationPresheaf (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I])) 1
        s).hom (((derivationCech (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I]) K).iCycles 1).hom
          z)).val ⟨W, hs, hW⟩ g) := by
  have hi : W ≤ K.U (s 0) := hs.trans (leOfHom (interπ K.U s 0))
  have hj : W ≤ K.U (s 1) := hs.trans (leOfHom (interπ K.U s 1))
  obtain ⟨x, rfl⟩ := (A.idealSections (s 1) W hj hW).surj g
  apply (A'.idealSections (s 0) W hi hW).injective
  rw [coeff_betaMap B (s 0) hi hW]
  have e1 := hz s W hs hW hi hj x
  have e2 := hz' s W hs hW hi hj ((B.sectionMap (s 1) hj).hom x)
  have hr : ((A'.chart (s 1)).reduce hj).hom ((B.sectionMap (s 1) hj).hom x) =
      ((A.chart (s 1)).reduce hj).hom x :=
    ConcreteCategory.congr_hom (sectionMap_reduce B (s 1) hj) x
  dsimp only at e1 e2
  rw [hr] at e2
  rw [← e2, ← e1, map_sub]
  have r1 : (B.sectionMap (s 0) hi).hom ((e.app (s 0) (s 1) W hi hj).hom.hom x) =
      (e'.app (s 0) (s 1) W hi hj).hom.hom ((B.sectionMap (s 1) hj).hom x) :=
    ConcreteCategory.congr_hom (h (s 0) (s 1) W hi hj) x
  have r0 : (B.sectionMap (s 0) hi).hom ((e₀.app (s 0) (s 1) W hi hj).hom.hom x) =
      (e₀'.app (s 0) (s 1) W hi hj).hom.hom ((B.sectionMap (s 1) hj).hom x) :=
    ConcreteCategory.congr_hom (h₀ (s 0) (s 1) W hi hj) x
  rw [r1, r0]

end Split

end C5c

/-- Pushing the ideal coefficient forward along `φ`, typed on the derivation presheaves. -/
private noncomputable def betaCech
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    (V : X.Opens) :
    (derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])).obj
        (Opposite.op V) →+
      (derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J])).obj
        (Opposite.op V) :=
  (betaCoeff (f := f) φ).on V

/-- Multiplication by a coefficient `a ∈ I`, typed on the derivation presheaves. -/
private noncomputable def muCech
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] (a : I)
    (V : X.Opens) :
    (derivationPresheaf f k).obj (Opposite.op V) →+
      (derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])).obj
        (Opposite.op V) :=
  (muCoeff f a).on V

/-- On classes, pushing forward along `φ` a cycle that lifts `compareI t` gives a cycle
that lifts `compareJ ((id ⊗ φ) t)`. -/
private theorem exists_cycle_compare_baseChange
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    {compareI : (derivationCech f k K).homology 1 ⊗[k] I ≃+
      (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
        K).homology 1}
    {compareJ : (derivationCech f k K).homology 1 ⊗[k] J ≃+
      (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J])
        K).homology 1}
    (hcI : IsIdealTensorComparison f K I compareI) (hcJ : IsIdealTensorComparison f K J compareJ)
    (t : (derivationCech f k K).homology 1 ⊗[k] I) :
    ∃ w : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
        K).cycles 1,
      ((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
          K).homologyπ 1).hom w = compareI t ∧
      ((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J])
          K).homologyπ 1).hom (cyclesAddMap K.U (betaCech f φ)
            (fun _ _ _ _ => rfl) w) =
        compareJ (TensorProduct.map LinearMap.id φ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul c a =>
    obtain ⟨D, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((derivationCech f k K).homologyπ 1)).1 inferInstance c
    refine ⟨cyclesAddMap K.U (muCech f a) (fun _ _ _ _ => rfl) D, (hcI D a _ ?_).symm, ?_⟩
    · intro s W hs hW x
      exact congrArg (fun y : (derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π[k, I]))
          (RingHom.ker π[k, I])).obj
            (Opposite.op (Stacks.CategoryTheory.CechComplex.inter K.U s)) => y.val ⟨W, hs, hW⟩ x)
        (π_iCycles_cyclesAddMap K.U (muCech f a) (fun _ _ _ _ => rfl) D s)
    · rw [TensorProduct.map_tmul, LinearMap.id_apply]
      refine (hcJ D (φ a) _ ?_).symm
      intro s W hs hW x
      refine Eq.trans (congrArg (fun y : (derivationPresheaf
          (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J])).obj
            (Opposite.op (Stacks.CategoryTheory.CechComplex.inter K.U s)) => y.val ⟨W, hs, hW⟩ x)
        (π_iCycles_cyclesAddMap K.U (betaCech f φ) (fun _ _ _ _ => rfl)
          (cyclesAddMap K.U (muCech f a) (fun _ _ _ _ => rfl) D) s)) ?_
      rw [π_iCycles_cyclesAddMap K.U (muCech f a) (fun _ _ _ _ => rfl) D s]
      exact betaMap_idealTensorCoeff φ a W _
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨w₁, hw₁, hw₁'⟩ := h₁
    obtain ⟨w₂, hw₂, hw₂'⟩ := h₂
    refine ⟨w₁ + w₂, Eq.trans (map_add ((derivationCech
        (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I]) K).homologyπ 1).hom
          w₁ w₂)
      (Eq.trans (congrArg₂ (· + ·) hw₁ hw₂) (map_add compareI t₁ t₂).symm), ?_⟩
    exact Eq.trans (congrArg ((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J]))
        (RingHom.ker π[k, J]) K).homologyπ 1).hom (cyclesAddMap_add K.U _ _ w₁ w₂))
      (Eq.trans (map_add ((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J]))
          (RingHom.ker π[k, J]) K).homologyπ 1).hom _ _)
        (Eq.trans (congrArg₂ (· + ·) hw₁' hw₂')
          (Eq.trans (map_add compareJ _ _).symm
            (congrArg compareJ (map_add (TensorProduct.map LinearMap.id φ) t₁ t₂).symm))))

/-- Base change of the change class along `φ` (step C5c): if the transitions `e₀', e'` of
`A'` are the base change of `e₀, e` along an atlas base change, the class of the change cycle
of `e₀', e'` is the image under `id ⊗ φ` of the class of the change cycle of `e₀, e`, through
any two ideal-tensor comparisons.
Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150, checked against source). -/
private theorem homologyπ_baseChange_of_relates
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] {φ : I →ₗ[k] J}
    {A : LiftAtlas π[k, I] f K} {A' : LiftAtlas π[k, J] f K} (B : AtlasBaseChange φ A A')
    {compareI : (derivationCech f k K).homology 1 ⊗[k] I ≃+
      (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
        K).homology 1}
    {compareJ : (derivationCech f k K).homology 1 ⊗[k] J ≃+
      (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J])
        K).homology 1}
    (hcI : IsIdealTensorComparison f K I compareI) (hcJ : IsIdealTensorComparison f K J compareJ)
    {e₀ e : A.Transitions} {e₀' e' : A'.Transitions}
    (h₀ : B.Relates e₀ e₀') (h : B.Relates e e')
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
      K).cycles 1)
    (z' : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J])
      K).cycles 1)
    (hz : e₀.ChangesBy e z) (hz' : e₀'.ChangesBy e' z') :
    compareJ.symm (((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J]))
        (RingHom.ker π[k, J]) K).homologyπ 1).hom z') =
      TensorProduct.map LinearMap.id φ (compareI.symm (((derivationCech
        (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I]) K).homologyπ 1).hom
          z)) := by
  obtain ⟨w, hw, hw'⟩ := exists_cycle_compare_baseChange φ hcI hcJ (compareI.symm
    (((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
      K).homologyπ 1).hom z))
  rw [AddEquiv.apply_symm_apply] at hw
  have hzz : z' = cyclesAddMap K.U (betaCech f φ) (fun _ _ _ _ => rfl) z := by
    apply cycles_eq_of_π K.U
    intro s
    refine Eq.trans ?_ (π_iCycles_cyclesAddMap K.U (betaCech f φ) (fun _ _ _ _ => rfl) z s).symm
    apply Subtype.ext
    funext W'
    obtain ⟨W, hs, hW⟩ := W'
    let := Scheme.TwoAffineOpenCover.algebraOfHom
      (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) W
    apply Derivation.ext
    intro g
    exact changesBy_component B h₀ h hz hz' s W hs hW g
  subst hzz
  exact Eq.trans (congrArg compareJ.symm
      (Eq.trans (homologyπ_cyclesAddMap_eq K.U _ _ hw).symm hw'))
    (compareJ.symm_apply_apply _)

end HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC5Fill
