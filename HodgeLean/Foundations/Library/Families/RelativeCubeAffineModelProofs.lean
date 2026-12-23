module

public import HodgeLean.Foundations.Library.Families.RelativeCubeTrivializationDefs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_fg_subalgebra_abelianSchemePropertyBundle_isPullback_of_isNoetherianRing
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_abelianSchemePropertyBundle_fibreStr

/-! # Proof targets for the affine Noetherian cube model

`exists_fg_abelian_line_model_aux` follows the finite-stage route: FLT's Noetherian descent of
the abelian scheme and its group law to a finitely generated stage `T`, then FLT's descent of
an invertible module along the direct system of finitely generated stages above `T`, and the
FLT base change of the group law from `T` to that later stage. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeCubeAffineModel

set_option maxHeartbeats 400000 in
public theorem exists_fg_abelian_line_model_aux {K R : Type u} [CommRing K] [IsNoetherianRing K]
    [CommRing R] [Algebra K R] (A : RelativeAbelianScheme (Spec (CommRingCat.of R)))
    {L : A.total.left.Modules} (hL : L.IsInvertible) :
    ∃ (R₀ : Subalgebra K R) (_ : R₀.FG),
      let δ := Spec.map (CommRingCat.ofHom R₀.val.toRingHom)
      ∃ (A₀ : RelativeAbelianScheme (Spec (CommRingCat.of ↥R₀)))
        (L₀ : A₀.total.left.Modules) (_ : L₀.IsInvertible) (q : A.total.left ⟶ A₀.total.left),
        IsPullback q A.total.hom A₀.total.hom δ ∧
        Nonempty ((Scheme.Modules.pullback q).obj L₀ ≅ L) ∧
        ∃ push : ∀ Y : Over (Spec (CommRingCat.of R)),
            (Y ⟶ A.total) →* ((Over.map δ).obj Y ⟶ A₀.total),
          ∀ (Y : Over (Spec (CommRingCat.of R))) (b : Y ⟶ A.total),
            (push Y b).left = b.left ≫ q := by
  -- The FLT group law of `A` and its abelian-scheme bundle.
  letI : GrpObj (Over.mk A.total.hom) := A.group
  let G := GoodReductionJacobian.relativeGroupLawOfGrpObj R A.total.hom
  have hGc : G.IsCommutative := fun t x y =>
    GoodReductionJacobian.relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj
      (A.commutative : IsCommMonObj (Over.mk A.total.hom)) t x y
  haveI : GeometricallyConnected A.total.hom := by
    refine ⟨fun K _ y W fst snd h ↦ ?_⟩
    haveI : IrreducibleSpace W :=
      GeometricallyIrreducible.geometrically_irreducibleSpace (f := A.total.hom) y fst snd h
    infer_instance
  have hA : GoodReductionJacobian.AbelianSchemePropertyBundle R A.total.hom :=
    ⟨A.smooth, A.proper, fun s => A.total.hom.isConnected_preimage_singleton s, ⟨G⟩⟩
  -- Finite-type descent of the abelian scheme and its group law to a stage `T`.
  obtain ⟨T, hT, -, X₀, f₀, L₀, π, hπ, hb₀, -, hcomm, hmul⟩ :=
    G.exists_fg_subalgebra_abelianSchemePropertyBundle_isPullback_of_isNoetherianRing
      (A₀ := K) hA ∅
  have hL₀c : L₀.IsCommutative := hcomm hGc
  haveI : IsProper f₀ := hb₀.proper
  haveI : Smooth f₀ := hb₀.smooth
  haveI : GeometricallyIntegral f₀ := by
    rw [GeometricallyIntegral.iff_geometricallyIntegral_fiber]
    intro s
    exact (GoodReductionJacobian.abelianSchemePropertyBundle_fibreStr hb₀ s).geometricallyIntegral
  -- The direct system of finitely generated stages above `T`.
  have hdir : IsDirected {T' : Subalgebra K R // T'.FG ∧ T ≤ T'} (· ≤ ·) :=
    ⟨fun i j => ⟨⟨i.1 ⊔ j.1, i.2.1.sup j.2.1, le_sup_of_le_left i.2.2⟩,
      show i.1 ≤ i.1 ⊔ j.1 from le_sup_left, show j.1 ≤ i.1 ⊔ j.1 from le_sup_right⟩⟩
  let i₀ : {T' : Subalgebra K R // T'.FG ∧ T ≤ T'} := ⟨T, hT, le_rfl⟩
  haveI : Nonempty {T' : Subalgebra K R // T'.FG ∧ T ≤ T'} := ⟨i₀⟩
  let φ : ∀ i j : {T' : Subalgebra K R // T'.FG ∧ T ≤ T'}, i ≤ j → ↥i.1 →+* ↥j.1 :=
    fun i j h => (Subalgebra.inclusion (show i.1 ≤ j.1 from h)).toRingHom
  let gst : ∀ i : {T' : Subalgebra K R // T'.FG ∧ T ≤ T'}, ↥i.1 →+* R :=
    fun i => i.1.val.toRingHom
  haveI : DirectedSystem (fun i : {T' : Subalgebra K R // T'.FG ∧ T ≤ T'} => ↥i.1)
      (fun i j h => ⇑(φ i j h)) := ⟨by intros; rfl, by intros; rfl⟩
  have hlim : IsDirectLimit (fun i j h => ⇑(φ i j h)) (fun i => ⇑(gst i)) := by
    refine ⟨fun m => ?_, fun i j mi mj h => ?_, fun i j hij x => rfl⟩
    · refine ⟨⟨T ⊔ Algebra.adjoin K {m}, hT.sup ⟨{m}, by rw [Finset.coe_singleton]⟩,
        le_sup_left⟩, ⟨m, ?_⟩, rfl⟩
      exact (le_sup_right : Algebra.adjoin K {m} ≤ T ⊔ Algebra.adjoin K {m})
        (Algebra.subset_adjoin (Set.mem_singleton m))
    · exact ⟨⟨i.1 ⊔ j.1, i.2.1.sup j.2.1, le_sup_of_le_left i.2.2⟩,
        show i.1 ≤ i.1 ⊔ j.1 from le_sup_left, show j.1 ≤ i.1 ⊔ j.1 from le_sup_right,
        Subtype.ext h⟩
  -- Descent of the invertible module to a later stage `j`.
  have hπ' : IsPullback π A.total.hom f₀ (Spec.map (CommRingCat.ofHom (gst i₀))) := hπ
  let e := hπ'.isoPullback
  obtain ⟨j, hij, 𝓛j, h𝓛j, hiso⟩ :=
    Scheme.Modules.exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit
      φ gst hlim i₀ f₀ ((Scheme.Modules.pullback e.inv).obj L) (hL.pullback e.inv)
  refine ⟨j.1, j.2.1, ?_⟩
  intro δ
  let gT : Spec (CommRingCat.of ↥j.1) ⟶ Spec (CommRingCat.of ↥T) :=
    Spec.map (CommRingCat.ofHom (φ i₀ j hij))
  have hδgT : δ ≫ gT = Spec.map (CommRingCat.ofHom (gst i₀)) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  -- The abelian scheme at stage `j`: FLT base change of the descended group law.
  let A₀ : RelativeAbelianScheme (Spec (CommRingCat.of ↥j.1)) :=
    { total := Over.mk (pullback.snd f₀ gT)
      smooth := by dsimp; infer_instance
      proper := by dsimp; infer_instance
      group := (L₀.baseChange gT).grpObjOverMk
      commutative := (L₀.baseChange gT).isCommMonObj_grpObjOverMk_iff_mul_comm.mpr
        fun t x y => (hL₀c.baseChange gT) t x y
      geometricallyIntegral := by dsimp; infer_instance }
  letI : GrpObj A₀.total := A₀.group
  have hw : π ≫ f₀ = (A.total.hom ≫ δ) ≫ gT := by
    rw [Category.assoc, hδgT]
    exact hπ'.w
  let q : A.total.left ⟶ pullback f₀ gT := pullback.lift π (A.total.hom ≫ δ) hw
  have h1 : q ≫ pullback.fst f₀ gT = π := pullback.lift_fst _ _ _
  have h2 : q ≫ pullback.snd f₀ gT = A.total.hom ≫ δ := pullback.lift_snd _ _ _
  refine ⟨A₀, 𝓛j, h𝓛j, q, ?_, ?_, ?_⟩
  · -- Pasting the descent square with the pullback square of the stage change.
    have hbig : IsPullback (q ≫ pullback.fst f₀ gT) A.total.hom f₀ (δ ≫ gT) := by
      rw [h1, hδgT]
      exact hπ'
    exact IsPullback.of_right hbig h2 (IsPullback.of_hasPullback f₀ gT)
  · -- The module comparison, transported along `e`.
    have hc1 : (e.inv ≫ q) ≫ pullback.fst f₀ gT =
        pullback.fst f₀ (Spec.map (CommRingCat.ofHom (gst i₀))) := by
      rw [Category.assoc, h1]
      exact hπ'.isoPullback_inv_fst
    have hc2 : (e.inv ≫ q) ≫ pullback.snd f₀ gT =
        pullback.snd f₀ (Spec.map (CommRingCat.ofHom (gst i₀))) ≫ δ := by
      rw [Category.assoc, h2, ← Category.assoc, hπ'.isoPullback_inv_snd]
    obtain ⟨iso⟩ := hiso (e.inv ≫ q) hc1 hc2
    exact ⟨(Scheme.Modules.pullbackCongr (show q = e.hom ≫ e.inv ≫ q by simp)).app 𝓛j ≪≫
      ((Scheme.Modules.pullbackComp e.hom (e.inv ≫ q)).app 𝓛j).symm ≪≫
      (Scheme.Modules.pullback e.hom).mapIso iso ≪≫
      (Scheme.Modules.pullbackComp e.hom e.inv).app L ≪≫
      (Scheme.Modules.pullbackCongr e.hom_inv_id).app L ≪≫
      (Scheme.Modules.pullbackId _).app L⟩
  · -- The stage projection on points, multiplicative by the group-law descent equality.
    have hmulcongr : ∀ {W : Scheme.{u}} {t₁ t₂ : W ⟶ Spec (CommRingCat.of ↥T)} (_ : t₁ = t₂)
        (x y : NeronModelInfra.SchemeHomOver t₁ f₀) (x' y' : NeronModelInfra.SchemeHomOver t₂ f₀),
        x.1 = x'.1 → y.1 = y'.1 → (L₀.mul t₁ x y).1 = (L₀.mul t₂ x' y').1 := by
      intro W t₁ t₂ ht x y x' y' hx hy
      subst ht
      rw [Subtype.ext hx, Subtype.ext hy]
    let push₀ : ∀ Y : Over (Spec (CommRingCat.of R)),
        (Y ⟶ A.total) → ((Over.map δ).obj Y ⟶ A₀.total) := fun Y b =>
      Over.homMk (b.left ≫ q) (by
        change (b.left ≫ q) ≫ pullback.snd f₀ gT = Y.hom ≫ δ
        rw [Category.assoc, h2, ← Category.assoc, Over.w b])
    have hpush_mul : ∀ (Y : Over (Spec (CommRingCat.of R))) (b₁ b₂ : Y ⟶ A.total),
        push₀ Y (b₁ * b₂) = push₀ Y b₁ * push₀ Y b₂ := by
      intro Y b₁ b₂
      apply Over.OverMorphism.ext
      change (b₁ * b₂).left ≫ q = (push₀ Y b₁ * push₀ Y b₂).left
      apply pullback.hom_ext
      · have hR := (L₀.baseChange gT).overHomEquivSchemeHomOver_mul ((Over.map δ).obj Y)
          (push₀ Y b₁) (push₀ Y b₂)
        have hR2 := congrArg Subtype.val
          (GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_mul gT L₀
            ((Over.map δ).obj Y).hom
            (GoodReductionJacobian.overHomEquivSchemeHomOver ((Over.map δ).obj Y)
              (pullback.snd f₀ gT) (push₀ Y b₁))
            (GoodReductionJacobian.overHomEquivSchemeHomOver ((Over.map δ).obj Y)
              (pullback.snd f₀ gT) (push₀ Y b₂)))
        refine Eq.trans ?_
          ((congrArg (fun x => x.1 ≫ pullback.fst f₀ gT) hR).trans hR2).symm
        rw [Category.assoc (b₁ * b₂).left q, h1]
        refine (hmul Y.hom ⟨b₁.left, Over.w b₁⟩ ⟨b₂.left, Over.w b₂⟩).trans
          (hmulcongr ?_ _ _ _ _ ?_ ?_)
        · exact (congrArg (Y.hom ≫ ·) hδgT.symm).trans (Category.assoc _ _ _).symm
        · exact ((Category.assoc b₁.left q (pullback.fst f₀ gT)).trans
            (congrArg (b₁.left ≫ ·) h1)).symm
        · exact ((Category.assoc b₂.left q (pullback.fst f₀ gT)).trans
            (congrArg (b₂.left ≫ ·) h1)).symm
      · rw [Category.assoc (b₁ * b₂).left q, h2, ← Category.assoc, Over.w (b₁ * b₂)]
        exact (Over.w (push₀ Y b₁ * push₀ Y b₂)).symm
    exact ⟨fun Y => MonoidHom.mk' (push₀ Y) (hpush_mul Y), fun Y b => rfl⟩

set_option maxHeartbeats 400000 in
public theorem exists_baseChange_pointMonoidHom_aux {S T : Scheme.{u}} (g : T ⟶ S)
    (A : RelativeAbelianScheme S) {U : Over S} {W : Over T} (i : W.left ⟶ U.left)
    (hi : i ≫ U.hom = W.hom ≫ g) :
    ∃ point : (U ⟶ A.total) →* (W ⟶ (b1_baseChange A g).total),
      ∀ a : U ⟶ A.total, (point a).left ≫ pullback.fst A.total.hom g = i ≫ a.left := by
  -- Lift `i` to the pullback of `U` along `g`, then apply the monoidal functor `Over.pullback g`.
  let lft : W ⟶ (Over.pullback g).obj U :=
    Over.homMk (pullback.lift i W.hom hi) (pullback.lift_snd _ _ _)
  refine ⟨{ toFun := fun a => lft ≫ (Over.pullback g).map a
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · open scoped CategoryTheory.Obj in
    exact (congrArg (lft ≫ ·) ((Over.pullback g).map_one (X := U) (M := A.total))).trans
      (MonObj.comp_one lft)
  · intro a b
    open scoped CategoryTheory.Obj in
    exact (congrArg (lft ≫ ·) ((Over.pullback g).map_mul a b)).trans (MonObj.comp_mul lft _ _)
  · intro a
    change (lft ≫ (Over.pullback g).map a).left ≫ pullback.fst A.total.hom g = i ≫ a.left
    simp only [lft, Over.comp_left, Over.homMk_left, Over.pullback_map_left, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]

set_option maxHeartbeats 400000 in
public theorem isPullback_triple_of_cartesian_projections_aux {S T S₀ : Scheme.{u}}
    {g : T ⟶ S} {δ : T ⟶ S₀} {A : Over S} {B W : Over T} {A₀ : Over S₀}
    {q : B.left ⟶ A.left} {q₀ : B.left ⟶ A₀.left}
    (hq : IsPullback q B.hom A.hom g) (hq₀ : IsPullback q₀ B.hom A₀.hom δ)
    {i : W.left ⟶ ((A ⨯ A) ⨯ A).left}
    (hi : IsPullback i W.hom ((A ⨯ A) ⨯ A).hom g)
    (p : (Over.map δ).obj W ⟶ (A₀ ⨯ A₀) ⨯ A₀)
    (b₁ b₂ b₃ : W ⟶ B)
    (h₁ : b₁.left ≫ q = i ≫ (prod.fst ≫ prod.fst : (A ⨯ A) ⨯ A ⟶ A).left)
    (h₂ : b₂.left ≫ q = i ≫ (prod.fst ≫ prod.snd : (A ⨯ A) ⨯ A ⟶ A).left)
    (h₃ : b₃.left ≫ q = i ≫ (prod.snd : (A ⨯ A) ⨯ A ⟶ A).left)
    (h₀₁ : b₁.left ≫ q₀ = (p ≫ (prod.fst ≫ prod.fst)).left)
    (h₀₂ : b₂.left ≫ q₀ = (p ≫ (prod.fst ≫ prod.snd)).left)
    (h₀₃ : b₃.left ≫ q₀ = (p ≫ prod.snd).left) :
    IsPullback p.left W.hom ((A₀ ⨯ A₀) ⨯ A₀).hom δ := by
  -- Maps into a relative triple product agree when their structure maps and coordinates agree.
  have triple_ext : ∀ {R Z : Scheme.{u}} (C : Over R) (u v : Z ⟶ ((C ⨯ C) ⨯ C).left),
      u ≫ ((C ⨯ C) ⨯ C).hom = v ≫ ((C ⨯ C) ⨯ C).hom →
      u ≫ (prod.fst ≫ prod.fst : (C ⨯ C) ⨯ C ⟶ C).left =
        v ≫ (prod.fst ≫ prod.fst : (C ⨯ C) ⨯ C ⟶ C).left →
      u ≫ (prod.fst ≫ prod.snd : (C ⨯ C) ⨯ C ⟶ C).left =
        v ≫ (prod.fst ≫ prod.snd : (C ⨯ C) ⨯ C ⟶ C).left →
      u ≫ (prod.snd : (C ⨯ C) ⨯ C ⟶ C).left = v ≫ (prod.snd : (C ⨯ C) ⨯ C ⟶ C).left →
      u = v := by
    intro R Z C u v hw e₁ e₂ e₃
    let U' : Over.mk (u ≫ ((C ⨯ C) ⨯ C).hom) ⟶ (C ⨯ C) ⨯ C := Over.homMk u rfl
    let V' : Over.mk (u ≫ ((C ⨯ C) ⨯ C).hom) ⟶ (C ⨯ C) ⨯ C := Over.homMk v hw.symm
    have hUV : U' = V' := by
      refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_
      · apply Over.OverMorphism.ext
        simpa only [U', V', Category.assoc, Over.comp_left, Over.homMk_left] using e₁
      · apply Over.OverMorphism.ext
        simpa only [U', V', Category.assoc, Over.comp_left, Over.homMk_left] using e₂
      · apply Over.OverMorphism.ext
        simpa only [U', V', Over.comp_left, Over.homMk_left] using e₃
    exact congrArg CommaMorphism.left hUV
  let p' : W.left ⟶ ((A₀ ⨯ A₀) ⨯ A₀).left := p.left
  have hpw : p' ≫ ((A₀ ⨯ A₀) ⨯ A₀).hom = W.hom ≫ δ := Over.w p
  have h₀₁' : b₁.left ≫ q₀ = p' ≫ (prod.fst ≫ prod.fst : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀).left := h₀₁
  have h₀₂' : b₂.left ≫ q₀ = p' ≫ (prod.fst ≫ prod.snd : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀).left := h₀₂
  have h₀₃' : b₃.left ≫ q₀ = p' ≫ (prod.snd : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀).left := h₀₃
  -- Coordinatewise lifts of a test cone through the common family `B`.
  let c (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) (r₀ : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀) :
      s.pt ⟶ B.left :=
    hq₀.lift (s.fst ≫ r₀.left) s.snd (by rw [Category.assoc, Over.w r₀, s.condition])
  have c_fst : ∀ (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) (r₀ : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀),
      c s r₀ ≫ q₀ = s.fst ≫ r₀.left := fun _ _ => hq₀.lift_fst _ _ _
  have c_snd : ∀ (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) (r₀ : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀),
      c s r₀ ≫ B.hom = s.snd := fun _ _ => hq₀.lift_snd _ _ _
  -- Their projections to `A`, as points over `S`.
  let e (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) (r₀ : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀) :
      Over.mk (s.snd ≫ g) ⟶ A :=
    Over.homMk (c s r₀ ≫ q) (by
      change (c s r₀ ≫ q) ≫ A.hom = s.snd ≫ g
      rw [Category.assoc, hq.w, ← Category.assoc, c_snd])
  let m (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) : Over.mk (s.snd ≫ g) ⟶ (A ⨯ A) ⨯ A :=
    prod.lift (prod.lift (e s (prod.fst ≫ prod.fst)) (e s (prod.fst ≫ prod.snd))) (e s prod.snd)
  have m₁ : ∀ s, m s ≫ (prod.fst ≫ prod.fst : (A ⨯ A) ⨯ A ⟶ A) = e s (prod.fst ≫ prod.fst) :=
    fun s => by simp only [m, prod.lift_fst_assoc, prod.lift_fst]
  have m₂ : ∀ s, m s ≫ (prod.fst ≫ prod.snd : (A ⨯ A) ⨯ A ⟶ A) = e s (prod.fst ≫ prod.snd) :=
    fun s => by simp only [m, prod.lift_fst_assoc, prod.lift_snd]
  have m₃ : ∀ s, m s ≫ (prod.snd : (A ⨯ A) ⨯ A ⟶ A) = e s prod.snd :=
    fun s => by simp only [m, prod.lift_snd]
  -- The combined lift through the cartesian restriction `hi`.
  let l (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) : s.pt ⟶ W.left :=
    hi.lift (m s).left s.snd (Over.w (m s))
  have l_fst : ∀ s, l s ≫ i = (m s).left := fun _ => hi.lift_fst _ _ _
  have l_snd : ∀ s, l s ≫ W.hom = s.snd := fun _ => hi.lift_snd _ _ _
  have coord_l : ∀ (b : W ⟶ B) (r : (A ⨯ A) ⨯ A ⟶ A) (r₀ : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀),
      b.left ≫ q = i ≫ r.left → (∀ s, m s ≫ r = e s r₀) →
      ∀ s, l s ≫ b.left = c s r₀ := by
    intro b r r₀ hb hm s
    apply hq.hom_ext
    · rw [Category.assoc, hb, ← Category.assoc, l_fst]
      exact congrArg CommaMorphism.left (hm s)
    · rw [Category.assoc, Over.w b, l_snd, c_snd]
  have l_b₁ := coord_l b₁ _ (prod.fst ≫ prod.fst) h₁ m₁
  have l_b₂ := coord_l b₂ _ (prod.fst ≫ prod.snd) h₂ m₂
  have l_b₃ := coord_l b₃ _ prod.snd h₃ m₃
  have coord : ∀ (b : W ⟶ B) (r₀ : (A₀ ⨯ A₀) ⨯ A₀ ⟶ A₀), b.left ≫ q₀ = p' ≫ r₀.left →
      ∀ (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) (w : s.pt ⟶ W.left),
        w ≫ p' = s.fst → w ≫ W.hom = s.snd → w ≫ b.left = c s r₀ := by
    intro b r₀ hb₀ s w hwp hwW
    apply hq₀.hom_ext
    · rw [Category.assoc, hb₀, ← Category.assoc, hwp, c_fst]
    · rw [Category.assoc, Over.w b, hwW, c_snd]
  have fac_left : ∀ s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ, l s ≫ p' = s.fst := by
    intro s
    apply triple_ext A₀
    · rw [Category.assoc, hpw, ← Category.assoc, l_snd, s.condition]
    · rw [Category.assoc, ← h₀₁', ← Category.assoc, l_b₁, c_fst]
    · rw [Category.assoc, ← h₀₂', ← Category.assoc, l_b₂, c_fst]
    · rw [Category.assoc, ← h₀₃', ← Category.assoc, l_b₃, c_fst]
  have uniq : ∀ (s : PullbackCone ((A₀ ⨯ A₀) ⨯ A₀).hom δ) (w : s.pt ⟶ W.left),
      w ≫ p' = s.fst → w ≫ W.hom = s.snd → w = l s := by
    intro s w hwp hwW
    apply hi.hom_ext
    · apply triple_ext A
      · rw [Category.assoc, Category.assoc, hi.w, ← Category.assoc, ← Category.assoc, hwW,
          l_snd]
      · rw [Category.assoc, Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc,
          coord b₁ _ h₀₁' s w hwp hwW, l_b₁]
      · rw [Category.assoc, Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc,
          coord b₂ _ h₀₂' s w hwp hwW, l_b₂]
      · rw [Category.assoc, Category.assoc, ← h₃, ← Category.assoc, ← Category.assoc,
          coord b₃ _ h₀₃' s w hwp hwW, l_b₃]
    · rw [hwW, l_snd]
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hpw l fac_left l_snd uniq)

#print axioms exists_fg_abelian_line_model_aux
#print axioms exists_baseChange_pointMonoidHom_aux
#print axioms isPullback_triple_of_cartesian_projections_aux

end HodgeLean.Foundations.Library.Families.RelativeCubeAffineModel
