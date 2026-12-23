module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigidProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import HodgeLean.Ported.Hironaka.Scheme.BlowUp.Transform.StrictTransform

/-!
# Rosati line rigidity over a square-zero extension

The line comparison uses the Čech obstruction for lifting a specified reduced
isomorphism and detection of degree-one classes by the identity axes of an
abelian scheme over an affine open. The comparison is local on the base.

The relative degree-one comparison with coefficients in the square-zero ideal
and the scheme-level gluing argument are the remaining proof obligations.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid

open WeilModuliSmallLiftStructure

private theorem surjective_of_ker_sq_eq_bot {B B₀ : Scheme.{0}} (σ : B₀ ⟶ B)
    [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥) : Function.Surjective σ := by
  have hrange : (σ.ker.support : Set B) = Set.range σ := by
    rw [σ.support_ker]
    exact σ.isClosedEmbedding.isClosed_range.closure_eq
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (show x ∈ (⊤ : B.Opens) from trivial)
  let V : B.affineOpens := ⟨U, hU⟩
  have hI : (σ.ker.ideal V) ^ 2 = ⊥ := by
    calc
      _ = (σ.ker ^ 2).ideal V := rfl
      _ = (⊥ : B.IdealSheafData).ideal V := congrArg (fun I => I.ideal V) hσ
      _ = ⊥ := rfl
  change x ∈ Set.range σ
  rw [← hrange]
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem (I := σ.ker) (U := V) hx).2
  rw [Scheme.mem_zeroLocus_iff]
  intro a ha hxa
  have ha₂ : a ^ 2 = 0 := by
    have hm : a ^ 2 ∈ (σ.ker.ideal V) ^ 2 := Ideal.pow_mem_pow ha 2
    have hzero : a ^ 2 ∈ (⊥ : Ideal Γ(B, V.1)) :=
      (congrArg (fun J : Ideal Γ(B, V.1) => a ^ 2 ∈ J) hI).mp hm
    exact Ideal.mem_bot.mp hzero
  have hxa₂ : x ∈ B.basicOpen (a ^ 2) := by
    rwa [B.basicOpen_pow a (by decide : 0 < 2)]
  rw [ha₂, Scheme.basicOpen_zero] at hxa₂
  exact TopologicalSpace.Opens.mem_bot.mp hxa₂

private noncomputable def restrictLineIso {X P : Scheme.{0}} (i : X ⟶ P)
    {U V : X.Opens} (hUV : U ≤ V) {M N : P.Modules}
    (j : (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback i).obj M) ≅
      (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback i).obj N)) :
    (Scheme.Modules.pullback (U.ι ≫ i)).obj M ≅
      (Scheme.Modules.pullback (U.ι ≫ i)).obj N := by
  let k := X.homOfLE hUV
  have hw : k ≫ V.ι ≫ i = U.ι ≫ i := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  let transport (F : P.Modules) :
      (Scheme.Modules.pullback k).obj
        ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback i).obj F)) ≅
      (Scheme.Modules.pullback (U.ι ≫ i)).obj F :=
    (Scheme.Modules.pullback k).mapIso ((Scheme.Modules.pullbackComp V.ι i).app F) ≪≫
      (Scheme.Modules.pullbackComp k (V.ι ≫ i)).app F ≪≫
      (Scheme.Modules.pullbackCongr hw).app F
  exact (transport M).symm ≪≫ (Scheme.Modules.pullback k).mapIso j ≪≫ transport N

/-- The two axis isomorphisms and the reduced isomorphism can be restricted to the
same affine neighborhood of a base point. -/
private theorem exists_affineOpen_with_line_isos {B B₀ A P Q : Scheme.{0}}
    (σ : B₀ ⟶ B) [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    (f : A ⟶ B) (q : Q ⟶ B₀) (i j : A ⟶ P) (r : Q ⟶ P)
    (M N : P.Modules)
    (hi : LineIsoLocally f ((Scheme.Modules.pullback i).obj M)
      ((Scheme.Modules.pullback i).obj N))
    (hj : LineIsoLocally f ((Scheme.Modules.pullback j).obj M)
      ((Scheme.Modules.pullback j).obj N))
    (hr : LineIsoLocally q ((Scheme.Modules.pullback r).obj M)
      ((Scheme.Modules.pullback r).obj N))
    (x : B) :
    ∃ U : B.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback ((f ⁻¹ᵁ U).ι ≫ i)).obj M ≅
        (Scheme.Modules.pullback ((f ⁻¹ᵁ U).ι ≫ i)).obj N) ∧
      Nonempty ((Scheme.Modules.pullback ((f ⁻¹ᵁ U).ι ≫ j)).obj M ≅
        (Scheme.Modules.pullback ((f ⁻¹ᵁ U).ι ≫ j)).obj N) ∧
      Nonempty ((Scheme.Modules.pullback (((q ≫ σ) ⁻¹ᵁ U).ι ≫ r)).obj M ≅
        (Scheme.Modules.pullback (((q ≫ σ) ⁻¹ᵁ U).ι ≫ r)).obj N) := by
  obtain ⟨x₀, rfl⟩ := surjective_of_ker_sq_eq_bot σ hσ x
  obtain ⟨Uᵢ, hxi, ⟨ei⟩⟩ := hi (σ x₀)
  obtain ⟨Uⱼ, hxj, ⟨ej⟩⟩ := hj (σ x₀)
  obtain ⟨V, hxV, ⟨er⟩⟩ := hr x₀
  obtain ⟨W₀, hW₀, hpre⟩ := σ.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let W : B.Opens := ⟨W₀, hW₀⟩
  have hxW : σ x₀ ∈ W := by
    change x₀ ∈ σ ⁻¹' W₀
    rwa [hpre]
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset
    (show σ x₀ ∈ Uᵢ ⊓ Uⱼ ⊓ W from ⟨⟨hxi, hxj⟩, hxW⟩)
  have hU' : U ≤ Uᵢ ⊓ Uⱼ ⊓ W := hUW
  have hUV : σ ⁻¹ᵁ U ≤ V := by
    intro y hy
    have h : y ∈ σ ⁻¹' W₀ := (hU'.trans inf_le_right) hy
    rwa [hpre] at h
  refine ⟨U, hU, hxU, ?_, ?_, ?_⟩
  · exact ⟨restrictLineIso i (f.preimage_mono (hU'.trans (inf_le_left.trans inf_le_left))) ei⟩
  · exact ⟨restrictLineIso j (f.preimage_mono (hU'.trans (inf_le_left.trans inf_le_right))) ej⟩
  · exact ⟨restrictLineIso r (q.preimage_mono hUV) er⟩

private theorem unitsMap_surjective_of_ker_sq_eq_bot {R S : Type}
    [CommRing R] [CommRing S] (φ : R →+* S) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ ^ 2 = ⊥) : Function.Surjective (Units.map φ.toMonoidHom) := by
  intro u
  obtain ⟨a, ha⟩ := hφ (u : S)
  obtain ⟨b, hb⟩ := hφ (↑(u⁻¹) : S)
  have hd : a * b - 1 ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, ha, hb, Units.mul_inv, sub_self]
  have hsq : (a * b - 1) ^ 2 = 0 := by
    have hm := Ideal.pow_mem_pow hd 2
    simpa only [hker, Ideal.mem_bot] using hm
  let k : R := b * (1 - (a * b - 1))
  have hk : a * k = 1 := by
    dsimp only [k]
    linear_combination -hsq
  let v : Rˣ := ⟨a, k, hk, (mul_comm k a).trans hk⟩
  exact ⟨v, Units.ext ha⟩

/-- Global units on the reduced family lift across a square-zero extension of
the affine base. -/
private theorem unitsAppTop_surjective_of_isPullback {B B₀ A A₀ : Scheme.{0}} [IsAffine B]
    (σ : B₀ ⟶ B) [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    (f₀ : A₀ ⟶ B₀) (c : A₀ ⟶ A) (hc : IsPullback c f₀ f σ) :
    Function.Surjective (Units.map c.appTop.hom.toMonoidHom) := by
  haveI : Smooth f₀ := MorphismProperty.of_isPullback (P := @Smooth) hc inferInstance
  haveI : IsProper f₀ := MorphismProperty.of_isPullback (P := @IsProper) hc inferInstance
  haveI : GeometricallyConnected f₀ :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hc inferInstance
  haveI : GeometricallyIntegral f₀ :=
    geometricallyIntegral_of_smooth_of_geometricallyConnected f₀
  let e : Γ(B₀, ⊤) ≃+* Γ(A₀, ⊤) := RingEquiv.ofBijective f₀.appTop.hom
    (bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected f₀ ⊤)
  have hker : RingHom.ker σ.appTop.hom ^ 2 = ⊥ := by
    let V : B.affineOpens := ⟨⊤, isAffineOpen_top B⟩
    have hV : (σ.ker.ideal V) ^ 2 = ⊥ := calc
      _ = (σ.ker ^ 2).ideal V := rfl
      _ = (⊥ : B.IdealSheafData).ideal V := congrArg (fun I => I.ideal V) hσ
      _ = ⊥ := rfl
    have hEq : σ.ker.ideal V = RingHom.ker σ.appTop.hom := σ.ker_apply V
    exact hEq ▸ hV
  have hsurj := unitsMap_surjective_of_ker_sq_eq_bot σ.appTop.hom
    (σ.app_surjective ⊤ (isAffineOpen_top B)) hker
  intro u
  obtain ⟨v, hv⟩ := hsurj (Units.map e.symm.toMonoidHom u)
  have hv' : σ.appTop.hom ↑v = e.symm (↑u) := congrArg Units.val hv
  have hcomp : f.appTop ≫ c.appTop = σ.appTop ≫ f₀.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using
      congrArg (fun g : A₀ ⟶ B => g.appTop) hc.w
  refine ⟨Units.map f.appTop.hom.toMonoidHom v, Units.ext ?_⟩
  calc
    c.appTop.hom (f.appTop.hom (↑v)) = f₀.appTop.hom (σ.appTop.hom (↑v)) :=
      congrArg (fun g : Γ(B, ⊤) ⟶ Γ(A₀, ⊤) => g.hom ↑v) hcomp
    _ = ↑u := by
      rw [hv']
      exact e.apply_symm_apply ↑u

/-- A specified isomorphism on the reduction gives an additive Čech obstruction.
Its coboundary criterion detects lifts of that isomorphism and is preserved by
pullback to square-zero closed immersions. For such a pullback, an arbitrary
isomorphism upstairs suffices when units on the reduction lift.
Source: Hartshorne, Deformation Theory (2010), §6, Thm. 6.4, and Stacks Project
(2026), Lemma 37.4.1, Tag 0C6R. -/
theorem squareZero_lineIso_obstruction
    {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥)
    (M N : X.Modules) (hM : M.IsInvertible) (hN : N.IsInvertible)
    (ered : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N) :
    ∃ (I : Type u) (U : I → X.Opens) (z : OneCochain U),
      iSup U = ⊤ ∧ IsIdealCocycle r U z ∧
      (IsIdealCoboundary r U z ↔ ∃ j : M ≅ N, (Scheme.Modules.pullback r).mapIso j = ered) ∧
      ∀ {Y Y₀ : Scheme.{u}} (s : Y₀ ⟶ Y) (a : Y ⟶ X) (a₀ : Y₀ ⟶ X₀)
          (h : s ≫ a = a₀ ≫ r),
        IsIdealCocycle s (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z) ∧
        (∀ [IsClosedImmersion s], s.ker ^ 2 = ⊥ →
          Function.Surjective (Units.map s.appTop.hom.toMonoidHom) →
          Nonempty ((Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback a).obj N) →
          IsIdealCoboundary s (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z)) ∧
        (∀ [IsClosedImmersion s], s.ker ^ 2 = ⊥ →
          (IsIdealCoboundary s (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z) ↔
            ∃ j : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback a).obj N,
              (Scheme.Modules.pullback s).mapIso j = pullbackReducedLineIso h ered)) :=
  squareZero_lineIso_obstruction_aux r hr M N hM hN ered

/-- Restriction to both identity axes detects the degree-one class of the
square-zero ideal over an affine base open.
Source: Stacks Project (2026), Lemma 36.23.1, Tag 0FLQ. -/
theorem injective_h1_identityAxis_restrictions
    {B B₀ A A₀ : Scheme.{0}} (σ : B₀ ⟶ B) [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)] (e : B ⟶ A)
    (he : e ≫ f = 𝟙 B) (he_one : e = (η[Over.mk f]).left)
    (f₀ : A₀ ⟶ B₀) (c : A₀ ⟶ A) (hc : IsPullback c f₀ f σ)
    (W : B.Opens) (hW : IsAffineOpen W)
    {I : Type} (U : I → ((pullback.fst f f ≫ f) ⁻¹ᵁ W).toScheme.Opens)
    (hU : iSup U = ⊤) (z : OneCochain U)
    (hz : IsIdealCocycle (restrictOver (productReduction hc) (productReduction_over hc) W) U z)
    (hi : IsIdealCoboundary (restrictOver c hc.w W)
      (fun a => restrictOver (identityLeftAxis f e he) (identityLeftAxis_over f e he) W ⁻¹ᵁ U a)
      (pullbackOneCochain (restrictOver (identityLeftAxis f e he) (identityLeftAxis_over f e he) W) z))
    (hj : IsIdealCoboundary (restrictOver c hc.w W)
      (fun a => restrictOver (identityRightAxis f e he) (identityRightAxis_over f e he) W ⁻¹ᵁ U a)
      (pullbackOneCochain (restrictOver (identityRightAxis f e he) (identityRightAxis_over f e he) W) z)) :
    IsIdealCoboundary (restrictOver (productReduction hc) (productReduction_over hc) W) U z :=
  injective_h1_identityAxis_restrictions_aux σ hσ f e he he_one f₀ c hc W hW U hU z hz hi hj

private theorem isPullback_productReduction {B B₀ A A₀ : Scheme.{0}}
    {σ : B₀ ⟶ B} {f : A ⟶ B} {f₀ : A₀ ⟶ B₀} {c : A₀ ⟶ A}
    (hc : IsPullback c f₀ f σ) :
    IsPullback (productReduction hc) (pullback.fst f₀ f₀ ≫ f₀)
      (pullback.fst f f ≫ f) σ := by
  let p := pullback.fst f f ≫ f
  let liftLeft (s : PullbackCone p σ) :=
    hc.lift (s.fst ≫ pullback.fst f f) s.snd (by
      simpa only [Category.assoc] using s.condition)
  let liftRight (s : PullbackCone p σ) :=
    hc.lift (s.fst ≫ pullback.snd f f) s.snd (by
      simpa only [Category.assoc, ← pullback.condition (f := f) (g := f)] using s.condition)
  let lift (s : PullbackCone p σ) : s.pt ⟶ pullback f₀ f₀ :=
    pullback.lift (liftLeft s) (liftRight s) (by
      simp only [liftLeft, liftRight, hc.lift_snd])
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (productReduction_over hc) lift ?_ ?_ ?_)
  · intro s
    apply pullback.hom_ext
    · simp only [Category.assoc, productReduction_fst, productReduction_fst_assoc, pullback.lift_fst_assoc,
        lift, liftLeft, hc.lift_fst]
    · simp only [Category.assoc, productReduction_snd, productReduction_snd_assoc, pullback.lift_snd_assoc,
        lift, liftRight, hc.lift_fst]
  · intro s
    simp only [Category.assoc, lift, pullback.lift_fst_assoc, liftLeft, hc.lift_snd]
  · intro s m hm hσ
    apply pullback.hom_ext
    · rw [show lift s ≫ pullback.fst f₀ f₀ = liftLeft s from pullback.lift_fst ..]
      apply hc.hom_ext
      · calc
          (m ≫ pullback.fst f₀ f₀) ≫ c = (m ≫ productReduction hc) ≫ pullback.fst f f := by
            simp only [Category.assoc, productReduction_fst, productReduction_fst_assoc]
          _ = liftLeft s ≫ c := by rw [hm, show liftLeft s ≫ c = _ from hc.lift_fst ..]
      · simpa only [Category.assoc, liftLeft, hc.lift_snd] using hσ
    · rw [show lift s ≫ pullback.snd f₀ f₀ = liftRight s from pullback.lift_snd ..]
      apply hc.hom_ext
      · calc
          (m ≫ pullback.snd f₀ f₀) ≫ c = (m ≫ productReduction hc) ≫ pullback.snd f f := by
            simp only [Category.assoc, productReduction_snd, productReduction_snd_assoc]
          _ = liftRight s ≫ c := by rw [hm, show liftRight s ≫ c = _ from hc.lift_fst ..]
      · calc
          (m ≫ pullback.snd f₀ f₀) ≫ f₀ = m ≫ pullback.fst f₀ f₀ ≫ f₀ := by
            rw [Category.assoc, ← pullback.condition (f := f₀) (g := f₀)]
          _ = liftRight s ≫ f₀ := by
            rw [hσ, show liftRight s ≫ f₀ = s.snd from hc.lift_snd ..]

private theorem ker_sq_eq_bot_of_isPullback {X X₀ S S₀ : Scheme.{0}}
    {σ : S₀ ⟶ S} [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    {p : X ⟶ S} {p₀ : X₀ ⟶ S₀} {r : X₀ ⟶ X} (h : IsPullback r p₀ p σ) :
    r.ker ^ 2 = ⊥ := by
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Scheme.IdealSheafData.comap_pow,
    hσ, Scheme.IdealSheafData.comap_bot]

private theorem restrictOver_comp_eq {B X Y Z W : Scheme.{0}}
    {pX : X ⟶ B} {pY : Y ⟶ B} {pZ : Z ⟶ B} {pW : W ⟶ B}
    (a : X ⟶ Y) (ha : a ≫ pY = pX) (b : Y ⟶ W) (hb : b ≫ pW = pY)
    (c : X ⟶ Z) (hc : c ≫ pZ = pX) (d : Z ⟶ W) (hd : d ≫ pW = pZ)
    (h : a ≫ b = c ≫ d) (U : B.Opens) :
    restrictOver a ha U ≫ restrictOver b hb U = restrictOver c hc U ≫ restrictOver d hd U := by
  apply (cancel_mono (pW ⁻¹ᵁ U).ι).mp
  simp only [Category.assoc, restrictOver_ι, restrictOver_ι_assoc, h]

private theorem isPullback_restrictOver {X X₀ S S₀ : Scheme.{0}}
    {σ : S₀ ⟶ S} {p : X ⟶ S} {p₀ : X₀ ⟶ S₀} {r : X₀ ⟶ X}
    (h : IsPullback r p₀ p σ) (U : S.Opens) :
    IsPullback (restrictOver r h.w U) (p₀ ∣_ (σ ⁻¹ᵁ U)) (p ∣_ U) (σ ∣_ U) := by
  let a : (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ U)).toScheme ⟶ (p ⁻¹ᵁ U).toScheme := restrictOver r h.w U
  have ha : a ≫ (p ⁻¹ᵁ U).ι = (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ U)).ι ≫ r := restrictOver_ι r h.w U
  have hσ : (σ ∣_ U) ≫ U.ι = (σ ⁻¹ᵁ U).ι ≫ σ := morphismRestrict_ι σ U
  have hOuter : IsPullback (a ≫ (p ⁻¹ᵁ U).ι) (p₀ ∣_ (σ ⁻¹ᵁ U)) p ((σ ∣_ U) ≫ U.ι) := by
    rw [ha, hσ]
    exact (isPullback_morphismRestrict p₀ (σ ⁻¹ᵁ U)).flip.paste_horiz h
  have hw : a ≫ (p ∣_ U) = (p₀ ∣_ (σ ⁻¹ᵁ U)) ≫ (σ ∣_ U) := by
    apply (cancel_mono U.ι).mp
    calc
      (a ≫ (p ∣_ U)) ≫ U.ι = (a ≫ (p ⁻¹ᵁ U).ι) ≫ p := by
        simp only [Category.assoc, morphismRestrict_ι]
      _ = (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ U)).ι ≫ p₀ ≫ σ := by
        rw [ha, Category.assoc, h.w]
      _ = (p₀ ∣_ (σ ⁻¹ᵁ U) ≫ σ ∣_ U) ≫ U.ι := by
        simp only [Category.assoc, hσ, morphismRestrict_ι_assoc]
  exact hOuter.of_right hw (isPullback_morphismRestrict p U).flip

private theorem isoOnRestriction {B X Y : Scheme.{0}} {f : X ⟶ B} {g : Y ⟶ B}
    (a : X ⟶ Y) (ha : a ≫ g = f) (U : B.Opens) {M N : Y.Modules}
    (h : Nonempty ((Scheme.Modules.pullback ((f ⁻¹ᵁ U).ι ≫ a)).obj M ≅
      (Scheme.Modules.pullback ((f ⁻¹ᵁ U).ι ≫ a)).obj N)) :
    Nonempty ((Scheme.Modules.pullback (restrictOver a ha U)).obj
      ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj M) ≅
      (Scheme.Modules.pullback (restrictOver a ha U)).obj
      ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj N)) := by
  obtain ⟨j⟩ := h
  let comparison (F : Y.Modules) :=
    (Scheme.Modules.pullbackComp (restrictOver a ha U) (g ⁻¹ᵁ U).ι).app F ≪≫
      (Scheme.Modules.pullbackCongr (restrictOver_ι a ha U)).app F
  exact ⟨comparison M ≪≫ j ≪≫ (comparison N).symm⟩

/-- Combine the affine-local obstruction with restriction to the identity axes.
Source: Hartshorne, Deformation Theory (2010), §6, Thm. 6.4, and Stacks Project
(2026), Lemma 36.23.1, Tag 0FLQ. -/
theorem lineIsoLocally_of_axes_and_reduction {B B₀ A A₀ : Scheme.{0}}
    (σ : B₀ ⟶ B) [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)] (e : B ⟶ A)
    (he : e ≫ f = 𝟙 B) (he_one : e = (η[Over.mk f]).left)
    (f₀ : A₀ ⟶ B₀) (c : A₀ ⟶ A) (hc : IsPullback c f₀ f σ)
    (M N : (pullback f f).Modules) (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hleft : LineIsoLocally f ((Scheme.Modules.pullback (identityLeftAxis f e he)).obj M)
      ((Scheme.Modules.pullback (identityLeftAxis f e he)).obj N))
    (hright : LineIsoLocally f ((Scheme.Modules.pullback (identityRightAxis f e he)).obj M)
      ((Scheme.Modules.pullback (identityRightAxis f e he)).obj N))
    (hred : LineIsoLocally (pullback.fst f₀ f₀ ≫ f₀)
      ((Scheme.Modules.pullback (productReduction hc)).obj M)
      ((Scheme.Modules.pullback (productReduction hc)).obj N)) :
    LineIsoLocally (pullback.fst f f ≫ f) M N := by
  intro x
  obtain ⟨W, hW, hx, hleftW, hrightW, hredW⟩ := exists_affineOpen_with_line_isos σ hσ f
    (pullback.fst f₀ f₀ ≫ f₀) (identityLeftAxis f e he) (identityRightAxis f e he)
    (productReduction hc) M N hleft hright hred x
  let p := pullback.fst f f ≫ f
  let rW := restrictOver (productReduction hc) (productReduction_over hc) W
  have hpb := isPullback_productReduction hc
  have hpbW := isPullback_restrictOver hpb W
  let hσW := ker_sq_eq_bot_of_isPullback hσ (isPullback_morphismRestrict σ W)
  haveI : IsClosedImmersion (σ ∣_ W) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_morphismRestrict σ W).flip inferInstance
  haveI : IsClosedImmersion rW :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpbW.flip inferInstance
  have hrW : rW.ker ^ 2 = ⊥ := ker_sq_eq_bot_of_isPullback hσW hpbW
  let M₁ := (Scheme.Modules.pullback (p ⁻¹ᵁ W).ι).obj M
  let N₁ := (Scheme.Modules.pullback (p ⁻¹ᵁ W).ι).obj N
  obtain ⟨ered⟩ := isoOnRestriction (productReduction hc) (productReduction_over hc) W hredW
  obtain ⟨I, U, z, hU, hz, makeIso, restrictObstruction⟩ :=
    squareZero_lineIso_obstruction rW hrW M₁ N₁ (hM.pullback _) (hN.pullback _) ered
  let s := restrictOver c hc.w W
  have hsW := isPullback_restrictOver hc W
  haveI : IsClosedImmersion s :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsW.flip inferInstance
  have hs_sq : s.ker ^ 2 = ⊥ := ker_sq_eq_bot_of_isPullback hσW hsW
  haveI : IsAffine W.toScheme := hW
  have hunit : Function.Surjective (Units.map s.appTop.hom.toMonoidHom) :=
    unitsAppTop_surjective_of_isPullback (σ ∣_ W) hσW (f ∣_ W) (f₀ ∣_ (σ ⁻¹ᵁ W)) s hsW
  let e₀ : B₀ ⟶ A₀ := hc.lift (σ ≫ e) (𝟙 B₀)
    (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
  have he₀ : e₀ ≫ f₀ = 𝟙 B₀ := hc.lift_snd ..
  have he₀c : e₀ ≫ c = σ ≫ e := hc.lift_fst ..
  have hleftComm :
      c ≫ identityLeftAxis f e he = identityLeftAxis f₀ e₀ he₀ ≫ productReduction hc := by
    apply pullback.hom_ext
    · simp only [Category.assoc, identityLeftAxis, productReduction_fst, productReduction_fst_assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, identityLeftAxis, productReduction_snd, productReduction_snd_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, he₀c, ← hc.w_assoc]
  have hrightComm :
      c ≫ identityRightAxis f e he = identityRightAxis f₀ e₀ he₀ ≫ productReduction hc := by
    apply pullback.hom_ext
    · simp only [Category.assoc, identityRightAxis, productReduction_fst, productReduction_fst_assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, he₀c, ← hc.w_assoc]
    · simp only [Category.assoc, identityRightAxis, productReduction_snd, productReduction_snd_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp, Category.comp_id]
  have hi := (restrictObstruction s
    (restrictOver (identityLeftAxis f e he) (identityLeftAxis_over f e he) W)
    (restrictOver (identityLeftAxis f₀ e₀ he₀) (by
      rw [← Category.assoc, identityLeftAxis_over]) W)
    (restrictOver_comp_eq c hc.w _ (identityLeftAxis_over f e he) _
      (by rw [← Category.assoc, identityLeftAxis_over]) (productReduction hc)
      (productReduction_over hc) hleftComm W)).2.1
    hs_sq hunit (isoOnRestriction _ (identityLeftAxis_over f e he) W hleftW)
  have hj := (restrictObstruction s
    (restrictOver (identityRightAxis f e he) (identityRightAxis_over f e he) W)
    (restrictOver (identityRightAxis f₀ e₀ he₀) (by
      rw [← Category.assoc, identityRightAxis_over]) W)
    (restrictOver_comp_eq c hc.w _ (identityRightAxis_over f e he) _
      (by rw [← Category.assoc, identityRightAxis_over]) (productReduction hc)
      (productReduction_over hc) hrightComm W)).2.1
    hs_sq hunit (isoOnRestriction _ (identityRightAxis_over f e he) W hrightW)
  obtain ⟨j, _⟩ := makeIso.mp
    (injective_h1_identityAxis_restrictions σ hσ f e he he_one f₀ c hc W hW U hU z hz hi hj)
  exact ⟨W, hx, ⟨j⟩⟩

#print axioms lineIsoLocally_of_axes_and_reduction

#print axioms squareZero_lineIso_obstruction
#print axioms injective_h1_identityAxis_restrictions

#print axioms exists_affineOpen_with_line_isos
#print axioms unitsAppTop_surjective_of_isPullback

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid
