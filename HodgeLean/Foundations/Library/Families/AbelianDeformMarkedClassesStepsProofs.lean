module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesStepsDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC3Fill
import HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC2Fill
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC4Fill
import all HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesC5Fill

/-! # Proof targets for the marked-class steps (units C1–C5) -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

theorem exists_split_markedSmoothLift_aux
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    ∃ (x₀ : MarkedSmoothLift f π[k, I]) (p : x₀.Y ⟶ X),
      IsPullback p x₀.g f (SquareZero.toBase k I) ∧ x₀.reduction ≫ p = 𝟙 X := by
  let s := SquareZero.toBase k I
  let b := SquareZero.basePoint k I
  have hbs : b ≫ s = 𝟙 _ := SquareZero.basePoint_toBase k I
  let p := pullback.fst f s
  let g := pullback.snd f s
  have hp : IsPullback p g f s := IsPullback.of_hasPullback f s
  have hw : 𝟙 X ≫ f = (f ≫ b) ≫ s := by
    simp only [Category.id_comp, Category.assoc, hbs, Category.comp_id]
  let r := hp.lift (𝟙 X) (f ≫ b) hw
  have hrp : r ≫ p = 𝟙 X := hp.lift_fst _ _ hw
  have hrg : r ≫ g = f ≫ b := hp.lift_snd _ _ hw
  have hr : IsPullback r f g b := by
    refine IsPullback.of_right ?_ hrg hp
    simpa only [hrp, hbs] using IsPullback.id_horiz f
  have hg : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) hp ‹Smooth f›
  exact ⟨⟨pullback f s, g, r, hr, hg⟩, p, hp, hrp⟩

theorem exists_baseChange_of_split_markedSmoothLift_aux
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    (x₀ : MarkedSmoothLift f π[k, I]) (p : x₀.Y ⟶ X)
    (hp : IsPullback p x₀.g f (SquareZero.toBase k I)) (hpr : x₀.reduction ≫ p = 𝟙 X)
    (y₀ : MarkedSmoothLift f π[k, J]) (q : y₀.Y ⟶ X)
    (hq : IsPullback q y₀.g f (SquareZero.toBase k J)) (hqr : y₀.reduction ≫ q = 𝟙 X) :
    ∃ c : y₀.Y ⟶ x₀.Y,
      IsPullback c y₀.g x₀.g (SquareZero.specMap k φ) ∧ y₀.reduction ≫ c = x₀.reduction := by
  let s := SquareZero.specMap k φ
  have hs : s ≫ SquareZero.toBase k I = SquareZero.toBase k J :=
    SquareZero.specMap_toBase k φ
  have hw : q ≫ f = (y₀.g ≫ s) ≫ SquareZero.toBase k I := by
    rw [Category.assoc, hs]
    exact hq.w
  let c := hp.lift q (y₀.g ≫ s) hw
  have hcp : c ≫ p = q := hp.lift_fst _ _ hw
  have hcg : c ≫ x₀.g = y₀.g ≫ s := hp.lift_snd _ _ hw
  refine ⟨c, IsPullback.of_right ?_ hcg hp, ?_⟩
  · change IsPullback (c ≫ p) y₀.g f (SquareZero.specMap k φ ≫ SquareZero.toBase k I)
    rw [hcp, SquareZero.specMap_toBase]
    exact hq
  · apply hp.hom_ext
    · simpa only [Category.assoc, hcp, hpr] using hqr
    · have hx : x₀.reduction ≫ x₀.g = f ≫ SquareZero.basePoint k I := x₀.pullback.w
      have hy : y₀.reduction ≫ y₀.g = f ≫ SquareZero.basePoint k J := y₀.pullback.w
      rw [Category.assoc, hcg, ← Category.assoc, hy, Category.assoc, hx]
      exact congrArg (f ≫ ·) (SquareZero.basePoint_specMap k φ)

theorem nonempty_liftAtlas_split_aux
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (K : X.OrderedAffineCover) :
    Nonempty (LiftAtlas π[k, I] f K) := by
  have hπ : Function.Surjective π[k, I] := TrivSqZeroExt.fst_surjective
  have hI : RingHom.ker π[k, I] * RingHom.ker π[k, I] = ⊥ := by
    change TrivSqZeroExt.kerIdeal k I * TrivSqZeroExt.kerIdeal k I = ⊥
    rw [← pow_two]
    exact TrivSqZeroExt.kerIdeal_sq k I
  have hchart (i : K.ι) : Nonempty (ChartLift f π[k, I] (K.U i)) := by
    let U := K.U i
    letI : IsAffine U := K.isAffineOpen i
    obtain ⟨L, p, hp, hpr⟩ := exists_split_markedSmoothLift_aux (U.ι ≫ f) I
    refine ⟨{
      lift := L
      affine := IsAffine.of_isIso hp.isoPullback.hom
      liftOpen := ⟨fun W => p ⁻¹ᵁ (U.ι ⁻¹ᵁ W.val),
        fun _ _ h => p.preimage_mono (U.ι.preimage_mono h)⟩
      liftOpen_top := by
        change p ⁻¹ᵁ (U.ι ⁻¹ᵁ U) = ⊤
        rw [U.ι_preimage_self, Scheme.Hom.preimage_top]
      liftOpen_reduce := fun W _ => by
        change L.reduction ⁻¹ᵁ (p ⁻¹ᵁ (U.ι ⁻¹ᵁ W)) = U.ι ⁻¹ᵁ W
        rw [← Scheme.Hom.comp_preimage, hpr, Scheme.Hom.id_preimage] }⟩
  let chart (i : K.ι) := (hchart i).some
  refine ⟨{ chart := chart, idealSections := fun i W h hW => ?_ }⟩
  have hV := AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (chart i) h hπ hI hW
  exact (AbelianDeformAtlas.nonempty_idealSections_of_affine_liftOpen
    (chart i) h hπ hI hV).some

theorem exists_isCocycle_realizes_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (L : MarkedSmoothLift f π) :
    ∃ e : A.Transitions, e.IsCocycle ∧ e.Realizes L := by
  exact AbelianDeformMarkedClassesC2Fill.realizes_on_atlas hπ hI A L

theorem exists_changesBy_of_isCocycle_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e e' : A.Transitions} (he : e.IsCocycle) (he' : e'.IsCocycle) :
    ∃ z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1,
      e.ChangesBy e' z := by
  exact AbelianDeformMarkedClassesC2Fill.change_cycle hπ hI he he'

theorem realizes_of_markedIso_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e : A.Transitions} {x y : MarkedSmoothLift f π}
    (hx : e.Realizes x) (ψ : x.Y ≅ y.Y) (hψg : ψ.hom ≫ y.g = x.g)
    (hψr : x.reduction ≫ ψ.hom = y.reduction) :
    e.Realizes y := by
  obtain ⟨j, hj, hbase, hred, hcomp⟩ := hx
  have hj' : ∀ i, IsOpenImmersion (j i ≫ ψ.hom) := fun i => by
    have := hj i
    infer_instance
  refine ⟨fun i => j i ≫ ψ.hom, hj', fun i => ?_, fun i => ?_, fun i k W hi hk => ?_⟩
  · rw [Category.assoc, hψg, hbase i]
  · rw [← Category.assoc, hred i, Category.assoc, hψr]
  · have := hj i
    have := hj k
    obtain ⟨h, hc⟩ := hcomp i k W hi hk
    have himg : (j i ≫ ψ.hom) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩ =
        (j k ≫ ψ.hom) ''ᵁ (A.chart k).liftOpen ⟨W, hk⟩ := by
      rw [Scheme.Hom.comp_image, Scheme.Hom.comp_image, h]
    have hpre : ψ.hom ⁻¹ᵁ ((j i ≫ ψ.hom) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) =
        (j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩ := by
      rw [Scheme.Hom.comp_image, Scheme.Hom.preimage_image_eq]
    have key : ∀ (V : x.Y.Opens) (_ : V = (j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
        (p₁ : (A.chart k).liftOpen ⟨W, hk⟩ ≤ j k ⁻¹ᵁ V)
        (p₂ : (A.chart i).liftOpen ⟨W, hi⟩ ≤ j i ⁻¹ᵁ V),
        (j k).appLE V _ p₁ ≫ (e.app i k W hi hk).hom = (j i).appLE V _ p₂ := by
      rintro V rfl p₁ p₂
      exact hc
    refine ⟨himg, ?_⟩
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.comp_appLE, Category.assoc]
    exact congrArg (ψ.hom.app _ ≫ ·) (key _ hpre _ _)

theorem exists_markedIso_of_realizes_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e : A.Transitions} {x y : MarkedSmoothLift f π}
    (hx : e.Realizes x) (hy : e.Realizes y) :
    ∃ ψ : x.Y ≅ y.Y, ψ.hom ≫ y.g = x.g ∧ x.reduction ≫ ψ.hom = y.reduction :=
  MarkedClassesC3Fill.exists_iso_of_realizes hπ hI hx hy

theorem homologyπ_eq_iff_realizes_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e e₁ e₂ : A.Transitions} {L : MarkedSmoothLift f π}
    (hL : e₁.Realizes L) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∀ z₁ z₂ : C.cycles 1, e.ChangesBy e₁ z₁ → e.ChangesBy e₂ z₂ →
      ((C.homologyπ 1).hom z₁ = (C.homologyπ 1).hom z₂ ↔ e₂.Realizes L) := by
  intro C z₁ z₂ hz₁ hz₂
  constructor
  · intro heq
    obtain ⟨γ, hγ⟩ := MarkedClassesC3Fill.exists_components_of_homologyπ_eq _ _ z₂ z₁ heq.symm
    exact MarkedClassesC3Fill.realizes_of_components hπ hI hL hz₁ hz₂ γ hγ
  · intro h₂
    obtain ⟨P, hP⟩ := MarkedClassesC3Fill.exists_sectionMap_of_realizes hπ hI hL h₂
    exact MarkedClassesC3Fill.homologyπ_eq_of_sectionMaps hπ hI P
      (MarkedClassesC3Fill.SectionMap.id A) hP (MarkedClassesC3Fill.SectionMap.id_intertwines A e)
      z₁ z₂ hz₁ hz₂

theorem homologyπ_eq_of_realizes_two_atlases_aux
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A A' : LiftAtlas π f K} {e₀ e : A.Transitions} {e₀' e' : A'.Transitions}
    {L₀ L : MarkedSmoothLift f π}
    (h₀ : e₀.Realizes L₀) (h : e.Realizes L) (h₀' : e₀'.Realizes L₀) (h' : e'.Realizes L) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∀ z z' : C.cycles 1, e₀.ChangesBy e z → e₀'.ChangesBy e' z' →
      (C.homologyπ 1).hom z = (C.homologyπ 1).hom z' := by
  intro C z z' hz hz'
  obtain ⟨P₀, hP₀⟩ := MarkedClassesC3Fill.exists_sectionMap_of_realizes hπ hI h₀ h₀'
  obtain ⟨P, hP⟩ := MarkedClassesC3Fill.exists_sectionMap_of_realizes hπ hI h h'
  exact MarkedClassesC3Fill.homologyπ_eq_of_sectionMaps hπ hI P P₀ hP hP₀ z z' hz hz'

theorem derivationsOn_tensorEquiv_aux
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I] [Module kᵐᵒᵖ I]
    [IsCentralScalar k I] (U : X.Opens) :
    ∃ Θ : derivationsOn f k U ⊗[k] I ≃+
        derivationsOn (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I]) U,
      ∀ (D : derivationsOn f k U) (a : I) (W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W})
        (x : Γ(X, W.val)),
        (Θ (D ⊗ₜ[k] a)).val W x = idealTensorCoeff f I a W.val (D.val W x) := by
  exact AbelianDeformMarkedClassesC4Fill.localComparison f U

theorem exists_isIdealTensorComparison_aux
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (K : X.OrderedAffineCover)
    (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I] [Module kᵐᵒᵖ I]
    [IsCentralScalar k I] :
    ∃ compare : (derivationCech f k K).homology 1 ⊗[k] I ≃+
        (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
          K).homology 1,
      IsIdealTensorComparison f K I compare := by
  exact AbelianDeformMarkedClassesC4Fill.homologyComparison f K

theorem exists_atlasBaseChange_aux
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    (A : LiftAtlas π[k, I] f K) :
    ∃ A' : LiftAtlas π[k, J] f K, Nonempty (AtlasBaseChange φ A A') := by
  have hπ : Function.Surjective π[k, J] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hI : RingHom.ker π[k, J] * RingHom.ker π[k, J] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k J)
  choose C' m hm hmr hml using fun i =>
    AbelianDeformMarkedClassesC5Fill.exists_chartLift_baseChange φ (A.chart i)
  exact ⟨⟨C', fun i W h hW =>
      (AbelianDeformAtlas.nonempty_idealSections_of_affine_liftOpen (C' i) h hπ hI
        (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (C' i) h hπ hI hW)).some⟩,
    ⟨⟨m, hm, hmr, hml⟩⟩⟩

theorem exists_realizes_baseChange_aux
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] {φ : I →ₗ[k] J}
    {A : LiftAtlas π[k, I] f K} {A' : LiftAtlas π[k, J] f K} (B : AtlasBaseChange φ A A')
    {e : A.Transitions} {x : MarkedSmoothLift f π[k, I]} (hx : e.Realizes x)
    (y : MarkedSmoothLift f π[k, J]) (c : y.Y ⟶ x.Y)
    (hc : IsPullback c y.g x.g (SquareZero.specMap k φ)) (hcr : y.reduction ≫ c = x.reduction) :
    ∃ e' : A'.Transitions, e'.IsCocycle ∧ e'.Realizes y ∧ B.Relates e e' := by
  have hπ : Function.Surjective π[k, J] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hI : RingHom.ker π[k, J] * RingHom.ker π[k, J] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k J)
  obtain ⟨j, hj, hjbase, hjred, hjover⟩ := hx
  have (i : K.ι) : IsOpenImmersion (j i) := hj i
  have hw (i : K.ι) :
      (B.chartMap i ≫ j i) ≫ x.g = (A'.chart i).lift.g ≫ SquareZero.specMap k φ := by
    rw [Category.assoc, hjbase i, (B.isPullback i).w]
  let j' (i : K.ι) : (A'.chart i).lift.Y ⟶ y.Y :=
    hc.lift (B.chartMap i ≫ j i) (A'.chart i).lift.g (hw i)
  have hj'c (i : K.ι) : j' i ≫ c = B.chartMap i ≫ j i := hc.lift_fst _ _ _
  have hj'base (i : K.ι) : j' i ≫ y.g = (A'.chart i).lift.g := hc.lift_snd _ _ _
  have hsq (i : K.ι) : IsPullback (B.chartMap i) (j' i) (j i) c := by
    refine IsPullback.of_bot ?_ (hj'c i).symm hc
    rw [hj'base i, hjbase i]
    exact B.isPullback i
  have (i : K.ι) : IsOpenImmersion (j' i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) (hsq i)
      (hj i)
  have hred' (i : K.ι) :
      (A'.chart i).lift.reduction ≫ j' i = (K.U i).ι ≫ y.reduction := by
    apply hc.hom_ext
    · simp only [Category.assoc, hj'c, hcr]
      rw [← Category.assoc, B.reduction i, hjred i]
    · simp only [Category.assoc, hj'base, y.pullback.w]
      rw [(A'.chart i).lift.pullback.w, Category.assoc]
  obtain ⟨e', he', hover'⟩ :=
    AbelianDeformMarkedClassesC5Fill.exists_transitions_of_embeddings A' y hπ hI j' hj'base hred'
  refine ⟨e', he', ⟨j', fun i => inferInstance, hj'base, hred', hover'⟩, ?_⟩
  intro i k W hi hk
  obtain ⟨hx_eq, hxe⟩ := hjover i k W hi hk
  obtain ⟨_, hye⟩ := hover' i k W hi hk
  have key : ∀ (Vx : x.Y.Opens) (Vy : y.Y.Opens) (hVle : Vy ≤ c ⁻¹ᵁ Vx)
      (hk1 : (A.chart k).liftOpen ⟨W, hk⟩ ≤ j k ⁻¹ᵁ Vx)
      (hi1 : (A.chart i).liftOpen ⟨W, hi⟩ ≤ j i ⁻¹ᵁ Vx)
      (hk2 : (A'.chart k).liftOpen ⟨W, hk⟩ ≤ j' k ⁻¹ᵁ Vy)
      (hi2 : (A'.chart i).liftOpen ⟨W, hi⟩ ≤ j' i ⁻¹ᵁ Vy),
      IsIso ((j k).appLE Vx ((A.chart k).liftOpen ⟨W, hk⟩) hk1) →
      (j k).appLE Vx ((A.chart k).liftOpen ⟨W, hk⟩) hk1 ≫ (e.app i k W hi hk).hom =
        (j i).appLE Vx ((A.chart i).liftOpen ⟨W, hi⟩) hi1 →
      (j' k).appLE Vy ((A'.chart k).liftOpen ⟨W, hk⟩) hk2 ≫ (e'.app i k W hi hk).hom =
        (j' i).appLE Vy ((A'.chart i).liftOpen ⟨W, hi⟩) hi2 →
      (e.app i k W hi hk).hom ≫ B.sectionMap i hi =
        B.sectionMap k hk ≫ (e'.app i k W hi hk).hom := by
    intro Vx Vy hVle hk1 hi1 hk2 hi2 hiso hxe hye
    rw [← cancel_epi ((j k).appLE Vx ((A.chart k).liftOpen ⟨W, hk⟩) hk1), reassoc_of% hxe]
    unfold AtlasBaseChange.sectionMap
    rw [Scheme.Hom.appLE_comp_appLE, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
    simp only [← hj'c]
    rw [← Scheme.Hom.appLE_comp_appLE (j' i) c Vx Vy _ hVle hi2,
      ← Scheme.Hom.appLE_comp_appLE (j' k) c Vx Vy _ hVle hk2, Category.assoc, hye]
  refine key _ _ ?_ _ _ _ _ ?_ hxe hye
  · rw [B.liftOpen i W hi]
    exact (Scheme.image_preimage_eq_of_isPullback (hsq i)
      ((A.chart i).liftOpen ⟨W, hi⟩ : Set (A.chart i).lift.Y)).le
  · have h : ∀ (V : x.Y.Opens) (hV : j k ''ᵁ (A.chart k).liftOpen ⟨W, hk⟩ = V)
        (hle : (A.chart k).liftOpen ⟨W, hk⟩ ≤ j k ⁻¹ᵁ V),
        IsIso ((j k).appLE V ((A.chart k).liftOpen ⟨W, hk⟩) hle) := by
      rintro V rfl hle
      rw [← (j k).appIso_hom' _]
      infer_instance
    exact h _ hx_eq.symm _

theorem homologyπ_baseChange_aux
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
    (h₀ : B.Relates e₀ e₀') (h : B.Relates e e') :
    let CI := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I]) K
    let CJ := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J]) K
    ∀ (z : CI.cycles 1) (z' : CJ.cycles 1), e₀.ChangesBy e z → e₀'.ChangesBy e' z' →
      compareJ.symm ((CJ.homologyπ 1).hom z') =
        TensorProduct.map LinearMap.id φ (compareI.symm ((CI.homologyπ 1).hom z)) := by
  intro CI CJ z z' hz hz'
  exact AbelianDeformMarkedClassesC5Fill.homologyπ_baseChange_of_relates B hcI hcJ h₀ h z z' hz hz'

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
