module

public import HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs
public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructureDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiCompare
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructureProofs
import HodgeLean.Foundations.Library.Families.WeilModuliU1Table
import HodgeLean.Foundations.Library.Families.WeilModuliU6aDescentProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_geometricallyConnected_of_isConnected_preimage_of_section_of_isArtinianRing
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_eq_of_comp_eq_of_section_comp_eq_of_ker_mul_maximalIdeal_eq_bot_anyResidueField

/-! # Transport of Weil structures across small extensions

The order action and the tangent trace use rigidity over the small extension.
The Rosati comparison uses the two Mumford bundles on the scheme product and
their restrictions to the identity axes and the square-zero closed subscheme. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CerednikDrinfeld.QM NeronModelInfra
open HodgeLean.Foundations.Library.Families.WeilModuli
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructure

private theorem ker_sq_eq_bot {S R : Type} [CommRing S] [IsLocalRing S] [CommRing R] [Nontrivial R]
    (q : S →+* R) (hsmall : RingHom.ker q * IsLocalRing.maximalIdeal S = ⊥) :
    RingHom.ker q ^ 2 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [pow_two, ← hsmall]
  exact Ideal.mul_mono le_rfl (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top q))

private theorem map_eq_zero_of_smallLift {S R k : Type}
    [CommRing S] [IsLocalRing S] [CommRing R] [Nontrivial R] [Field k]
    (q : S →+* R) (hsmall : RingHom.ker q * IsLocalRing.maximalIdeal S = ⊥)
    (sk : S →+* k) :
    RingHom.ker q ≤ RingHom.ker sk := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  exact ((WeilModuliU5Proofs.isNilpotent_of_ker_sq q (ker_sq_eq_bot q hsmall) x hx).map sk).eq_zero

/-- A pointwise intertwining action has the inherited tangent trace over a small extension. -/
private theorem act_trace_of_smallLift {O S R : Type} [CommRing O] [CommRing S] [IsLocalRing S]
    [CommRing R] [Nontrivial R] {star : O → O} {sig g d n : ℕ}
    (q : S →+* R) (hq : Function.Surjective q)
    (hsmall : RingHom.ker q * IsLocalRing.maximalIdeal S = ⊥)
    {Y : PolarisedAbelianScheme g d n S} {X : PolarisedAbelianScheme g d n R}
    (w : WeilStructure O star sig X) {c : X.A ⟶ Y.A}
    (hpb : IsPullback c X.f Y.f (Spec.map (CommRingCat.ofHom q)))
    (hmul : WeilModuliU5Proofs.SqHom hpb)
    (act : O → (Y.A ⟶ Y.A)) (act_over : ∀ x, act x ≫ Y.f = Y.f)
    (hact : ∀ x, w.act x ≫ c = c ≫ act x)
    (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k)
    (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (τ : V → SchemeHomOver (tangentBase k sk) Y.f) (hτinj : Function.Injective τ)
    (hτrange : ∀ P : SchemeHomOver (tangentBase k sk) Y.f,
      P ∈ Set.range τ ↔ IsTangentVector Y.L k sk P)
    (hτadd : ∀ v v', τ (v + v') = Y.L.mul (tangentBase k sk) (τ v) (τ v'))
    (hτsmul : ∀ (a : k) (v : V), (τ (a • v)).1 = tangentScale k a ≫ (τ v).1)
    (x : O) (Φ : V →ₗ[k] V) (hΦ : ∀ v, τ (Φ v) = pushPt (act x) (act_over x) (τ v))
    (m : ℤ) (hm : x + star x = (m : O)) :
    LinearMap.trace k V Φ = ((sig * m : ℤ) : k) := by
  let sk₀ := q.liftOfSurjective hq ⟨sk, map_eq_zero_of_smallLift q hsmall sk⟩
  have hsk₀ : sk₀.comp q = sk := q.liftOfSurjective_comp hq _
  let σ := Spec.map (CommRingCat.ofHom q)
  have htb : tangentBase k sk = tangentBase k sk₀ ≫ σ := by
    rw [show tangentBase k sk₀ ≫ σ = tangentBase k (sk₀.comp q) from
      WeilModuliU5Proofs.tangentBase_comp sk₀, hsk₀]
  have hgp : geomPoint k sk = geomPoint k sk₀ ≫ σ := by
    rw [show geomPoint k sk₀ ≫ σ = geomPoint k (sk₀.comp q) from
      WeilModuliU5Proofs.geomPoint_comp sk₀, hsk₀]
  have hτover (v : V) : (τ v).1 ≫ Y.f = tangentBase k sk₀ ≫ σ := (τ v).2.trans htb
  let τ₀ (v : V) : SchemeHomOver (tangentBase k sk₀) X.f :=
    ⟨hpb.lift (τ v).1 (tangentBase k sk₀) (hτover v), hpb.lift_snd _ _ _⟩
  have hτ₀ (v : V) : (τ₀ v).1 ≫ c = (τ v).1 := hpb.lift_fst _ _ _
  have hone : (X.L.one (geomPoint k sk₀)).1 ≫ c = (Y.L.one (geomPoint k sk)).1 :=
    hmul.one_coe (geomPoint k sk₀) hgp.symm
  refine w.act_trace k sk₀ V τ₀ ?_ ?_ ?_ ?_ x Φ ?_ m hm
  · intro v v' hv
    apply hτinj
    exact Subtype.ext (by rw [← hτ₀ v, ← hτ₀ v', hv])
  · intro Q
    constructor
    · rintro ⟨v, rfl⟩
      change tangentZero k ≫ (τ₀ v).1 = (X.L.one (geomPoint k sk₀)).1
      apply hpb.hom_ext
      · rw [Category.assoc, hτ₀ v, hone]
        exact (hτrange (τ v)).1 ⟨v, rfl⟩
      · rw [Category.assoc, (τ₀ v).2, (X.L.one (geomPoint k sk₀)).2,
          WeilModuliU5Proofs.tangentZero_tangentBase]
    · intro hQ
      let P : SchemeHomOver (tangentBase k sk) Y.f :=
        ⟨Q.1 ≫ c, (WeilModuliU5Proofs.gPt hpb Q).2.trans htb.symm⟩
      have hP : IsTangentVector Y.L k sk P := by
        change tangentZero k ≫ Q.1 ≫ c = (Y.L.one (geomPoint k sk)).1
        rw [← Category.assoc, hQ, hone]
      obtain ⟨v, hv⟩ := (hτrange P).2 hP
      refine ⟨v, Subtype.ext ?_⟩
      apply hpb.hom_ext
      · rw [hτ₀ v, hv]
      · exact (τ₀ v).2.trans Q.2.symm
  · intro v v'
    apply Subtype.ext
    apply hpb.hom_ext
    · rw [hτ₀, hτadd, hmul]
      exact WeilModuliU6aDescentProofs.mul_coe_congr Y.L htb
        (hτ₀ v).symm (hτ₀ v').symm
    · exact (τ₀ (v + v')).2.trans (X.L.mul _ _ _).2.symm
  · intro a v
    apply hpb.hom_ext
    · rw [hτ₀, hτsmul, Category.assoc, hτ₀]
    · rw [(τ₀ (a • v)).2, Category.assoc, (τ₀ v).2, WeilModuliU6aDescentProofs.tangentScale_tangentBase]
  · intro v
    apply Subtype.ext
    apply hpb.hom_ext
    · change (τ₀ (Φ v)).1 ≫ c = ((τ₀ v).1 ≫ w.act x) ≫ c
      rw [hτ₀, hΦ v, Category.assoc, hact, ← Category.assoc, hτ₀]
      rfl
    · exact (τ₀ (Φ v)).2.trans (pushPt (w.act x) (w.act_over x) (τ₀ v)).2.symm

#print axioms act_trace_of_smallLift


/-- An isomorphism between two lines on a relative square is local on the base if
their restrictions agree on both identity axes and on the square-zero reduction.
Source: Hartshorne, Deformation Theory (2010), §6, Thm. 6.4, for the Artinian units
sequence, and Stacks Project (2026), Lemma 36.23.1, Tag 0FLQ, for relative
Künneth (checked against source). -/
theorem birigidified_line_iso_of_smallLift {B B₀ A A₀ : Scheme.{0}}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) (σ : B₀ ⟶ B) [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)]
    (e : B ⟶ A) (he : e ≫ f = 𝟙 B) (he_one : e = (η[Over.mk f]).left)
    (f₀ : A₀ ⟶ B₀) (c : A₀ ⟶ A) (hc : IsPullback c f₀ f σ)
    (M N : (pullback f f).Modules) (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hleft : LineIsoLocally f ((Scheme.Modules.pullback (identityLeftAxis f e he)).obj M)
      ((Scheme.Modules.pullback (identityLeftAxis f e he)).obj N))
    (hright : LineIsoLocally f ((Scheme.Modules.pullback (identityRightAxis f e he)).obj M)
      ((Scheme.Modules.pullback (identityRightAxis f e he)).obj N))
    (hred : LineIsoLocally (pullback.fst f₀ f₀ ≫ f₀)
      ((Scheme.Modules.pullback (pullback.map f₀ f₀ f f c c σ hc.w.symm hc.w.symm)).obj M)
      ((Scheme.Modules.pullback (pullback.map f₀ f₀ f f c c σ hc.w.symm hc.w.symm)).obj N)) :
    LineIsoLocally (pullback.fst f f ≫ f) M N :=
  birigidified_line_iso_of_smallLift_aux b σ hσ f e he he_one f₀ c hc M N hM hN hleft hright hred

open GoodReductionJacobian

private noncomputable def precompPoint {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {U V : Scheme.{0}} {t : U ⟶ Spec (CommRingCat.of S)}
    {t' : V ⟶ Spec (CommRingCat.of S)} (v : V ⟶ U) (hv : v ≫ t = t') :
    letI := L.pointGroup t
    letI := L.pointGroup t'
    SchemeHomOver t f →* SchemeHomOver t' f :=
  letI := L.pointGroup t
  letI := L.pointGroup t'
  { toFun := schemeHomOverComp v hv
    map_one' := L.one_natural t t' v hv
    map_mul' := L.mul_natural t t' v hv }

/-- Translate a lifted generator by the inverse of its value at the identity. -/
private theorem exists_pointed_lift {O S R : Type} [CommRing O] [CommRing S] [CommRing R]
    {star : O → O} {sig g d n : ℕ}
    (q : S →+* R) {Y : PolarisedAbelianScheme g d n S}
    {X : PolarisedAbelianScheme g d n R} (w : WeilStructure O star sig X) {c : X.A ⟶ Y.A}
    (hpb : IsPullback c X.f Y.f (Spec.map (CommRingCat.ofHom q)))
    (hmul : WeilModuliU5Proofs.SqHom hpb)
    (x : O) (j : Y.A ⟶ Y.A) (hjf : j ≫ Y.f = Y.f) (hj : w.act x ≫ c = c ≫ j) :
    ∃ u : SchemeHomOver Y.f Y.f,
      (Y.L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ u.1 = (Y.L.one (𝟙 (Spec (CommRingCat.of S)))).1 ∧
      w.act x ≫ c = c ≫ u.1 := by
  let σ := Spec.map (CommRingCat.ofHom q)
  let t := 𝟙 (Spec (CommRingCat.of S))
  letI := Y.L.pointGroup Y.f
  letI := Y.L.pointGroup t
  letI := Y.L.pointGroup (X.f ≫ σ)
  let e := Y.L.one t
  let e₀ := X.L.one (𝟙 (Spec (CommRingCat.of R)))
  let J : SchemeHomOver Y.f Y.f := ⟨j, hjf⟩
  let jzero := pushPt j hjf e
  let const := precompPoint Y.L Y.f (Category.comp_id Y.f) jzero
  let r := precompPoint Y.L c hpb.w
  let s := precompPoint Y.L e.1 e.2
  have hs : s J = s const := by
    apply Subtype.ext
    change e.1 ≫ j = e.1 ≫ Y.f ≫ (e.1 ≫ j)
    rw [← Category.assoc, e.2, Category.id_comp]
  have hε : σ ≫ e.1 = e₀.1 ≫ c := by
    have hn := congrArg Subtype.val (Y.L.one_natural t σ σ (Category.comp_id σ))
    exact hn.trans (hmul.one_coe (𝟙 _) (Category.id_comp σ)).symm
  have hgenzero : e₀.1 ≫ w.act x = e₀.1 :=
    WeilModuliU5Proofs.one_comp_eq_of_hom X.L _ _ (w.act_hom x)
  have hr : r const = 1 := by
    apply Subtype.ext
    change c ≫ (Y.f ≫ (e.1 ≫ j)) = (Y.L.one (X.f ≫ σ)).1
    calc
      c ≫ (Y.f ≫ (e.1 ≫ j)) = (c ≫ Y.f) ≫ (e.1 ≫ j) := (Category.assoc _ _ _).symm
      _ = (X.f ≫ σ) ≫ (e.1 ≫ j) := congrArg (fun k => k ≫ (e.1 ≫ j)) hpb.w
      _ = X.f ≫ (σ ≫ (e.1 ≫ j)) := Category.assoc _ _ _
      _ = X.f ≫ ((σ ≫ e.1) ≫ j) := congrArg (X.f ≫ ·) (Category.assoc _ _ _).symm
      _ = X.f ≫ ((e₀.1 ≫ c) ≫ j) := congrArg (fun k => X.f ≫ (k ≫ j)) hε
      _ = X.f ≫ (e₀.1 ≫ (c ≫ j)) := congrArg (X.f ≫ ·) (Category.assoc _ _ _)
      _ = X.f ≫ (e₀.1 ≫ (w.act x ≫ c)) := congrArg (fun k => X.f ≫ (e₀.1 ≫ k)) hj.symm
      _ = X.f ≫ ((e₀.1 ≫ w.act x) ≫ c) := congrArg (X.f ≫ ·) (Category.assoc _ _ _).symm
      _ = (X.f ≫ σ) ≫ e.1 := by rw [hgenzero, ← hε, Category.assoc]
      _ = _ := congrArg Subtype.val
        (Y.L.one_natural t (X.f ≫ σ) (X.f ≫ σ) (Category.comp_id _))
  refine ⟨J * const⁻¹, ?_, ?_⟩
  · have h : s (J * const⁻¹) = 1 := by rw [map_mul, map_inv, hs, mul_inv_cancel]
    exact congrArg Subtype.val h
  · have h : r (J * const⁻¹) = r J := by rw [map_mul, map_inv, hr, inv_one, mul_one]
    exact hj.trans (congrArg Subtype.val h).symm

#print axioms exists_pointed_lift

private theorem precompPoint_pushPt {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {U V : Scheme.{0}} {t : U ⟶ Spec (CommRingCat.of S)}
    {t' : V ⟶ Spec (CommRingCat.of S)} (v : V ⟶ U) (hv : v ≫ t = t')
    (u : SchemeHomOver f f) (P : SchemeHomOver t f) :
    precompPoint L v hv (pushPt u.1 u.2 P) =
      pushPt u.1 u.2 (precompPoint L v hv P) :=
  Subtype.ext (Category.assoc v P.1 u.1).symm

/-- A pointed lift of an order endomorphism preserves the group law. -/
private theorem pointed_lift_preserves_mul {O S R : Type} [CommRing O] [CommRing S] [IsLocalRing S]
    [IsArtinianRing S] [CommRing R] [Nontrivial R] {star : O → O} {sig g d n : ℕ}
    (q : S →+* R) (hq : Function.Surjective q)
    (hsmall : RingHom.ker q * IsLocalRing.maximalIdeal S = ⊥)
    {Y : PolarisedAbelianScheme g d n S} {X : PolarisedAbelianScheme g d n R}
    (w : WeilStructure O star sig X) {c : X.A ⟶ Y.A}
    (hpb : IsPullback c X.f Y.f (Spec.map (CommRingCat.ofHom q)))
    (hmul : WeilModuliU5Proofs.SqHom hpb)
    (x : O) (u : SchemeHomOver Y.f Y.f)
    (hzero : (Y.L.one (𝟙 (Spec (CommRingCat.of S)))).1 ≫ u.1 =
      (Y.L.one (𝟙 (Spec (CommRingCat.of S)))).1)
    (hu : w.act x ≫ c = c ≫ u.1)
    {U : Scheme.{0}} (t : U ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t Y.f) :
    pushPt u.1 u.2 (Y.L.mul t P Q) = Y.L.mul t (pushPt u.1 u.2 P) (pushPt u.1 u.2 Q) := by
  let σ := Spec.map (CommRingCat.ofHom q)
  let p := pullback.fst Y.f Y.f ≫ Y.f
  let p₀ := pullback.fst X.f X.f ≫ X.f
  let P₁ : SchemeHomOver p Y.f := ⟨pullback.fst Y.f Y.f, rfl⟩
  let P₂ : SchemeHomOver p Y.f := ⟨pullback.snd Y.f Y.f, pullback.condition.symm⟩
  let Q₁ : SchemeHomOver p₀ X.f := ⟨pullback.fst X.f X.f, rfl⟩
  let Q₂ : SchemeHomOver p₀ X.f := ⟨pullback.snd X.f X.f, pullback.condition.symm⟩
  let c₂ := pullback.map X.f X.f Y.f Y.f c c σ hpb.w.symm hpb.w.symm
  have h₂ : IsPullback c₂ p₀ p σ :=
    AlgebraicGeometry.isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback
      Y.f Y.f σ X.f X.f c c hpb hpb
  let t₁ := 𝟙 (Spec (CommRingCat.of S))
  let e := Y.L.one t₁
  let e₂ : SchemeHomOver t₁ p :=
    ⟨pullback.lift e.1 e.1 rfl, by rw [← Category.assoc, pullback.lift_fst, e.2]⟩
  letI := Y.L.pointGroup p
  letI := Y.L.pointGroup (p₀ ≫ σ)
  letI := Y.L.pointGroup t₁
  letI := Y.L.pointGroup t
  let φ := pushPt u.1 u.2 (P₁ * P₂)
  let ψ := pushPt u.1 u.2 P₁ * pushPt u.1 u.2 P₂
  let r := precompPoint Y.L c₂ h₂.w
  let s := precompPoint Y.L e₂.1 e₂.2
  have hP₁ : r P₁ = WeilModuliU5Proofs.gPt hpb Q₁ := Subtype.ext (pullback.lift_fst _ _ _)
  have hP₂ : r P₂ = WeilModuliU5Proofs.gPt hpb Q₂ := Subtype.ext (pullback.lift_snd _ _ _)
  have hpush (M : SchemeHomOver p₀ X.f) :
      pushPt u.1 u.2 (WeilModuliU5Proofs.gPt hpb M) =
        WeilModuliU5Proofs.gPt hpb (pushPt (w.act x) (w.act_over x) M) := by
    apply Subtype.ext
    change (M.1 ≫ c) ≫ u.1 = (M.1 ≫ w.act x) ≫ c
    simp only [Category.assoc, hu]
  have hred : r φ = r ψ := by
    dsimp only [φ, ψ]
    rw [precompPoint_pushPt, map_mul, map_mul, precompPoint_pushPt, precompPoint_pushPt, hP₁, hP₂]
    change pushPt u.1 u.2 (Y.L.mul _ (WeilModuliU5Proofs.gPt hpb Q₁)
      (WeilModuliU5Proofs.gPt hpb Q₂)) = Y.L.mul _ _ _
    rw [← hmul.gPt_mul, hpush, w.act_hom, hmul.gPt_mul, hpush, hpush]
  have hs₁ : s P₁ = e := Subtype.ext (pullback.lift_fst _ _ _)
  have hs₂ : s P₂ = e := Subtype.ext (pullback.lift_snd _ _ _)
  have hpush_zero : pushPt u.1 u.2 e = e := Subtype.ext hzero
  have hsec : s φ = s ψ := by
    dsimp only [φ, ψ]
    rw [precompPoint_pushPt, map_mul, map_mul, precompPoint_pushPt, precompPoint_pushPt, hs₁, hs₂]
    change pushPt u.1 u.2 (e * e) = pushPt u.1 u.2 e * pushPt u.1 u.2 e
    have he : e = 1 := rfl
    have hee : e * e = e := by rw [he, mul_one]
    rw [hee, hpush_zero, hee]
  haveI := Y.bundle.smooth
  haveI := Y.bundle.proper
  haveI := AlgebraicGeometry.geometricallyConnected_of_isConnected_preimage_of_section_of_isArtinianRing
    S Y.f Y.bundle.connectedFibres e.1 e.2
  haveI : GeometricallyConnected p := GeometricallyConnected.comp _ _
  have h := RelativeGroupLaw.eq_of_comp_eq_of_section_comp_eq_of_ker_mul_maximalIdeal_eq_bot_anyResidueField
    S R q hq ⟨2, ker_sq_eq_bot q hsmall⟩ hsmall
    X.f X.L X.comm X.bundle Y.f Y.bundle.smooth Y.bundle.proper c hpb
    p inferInstance inferInstance (fun k => p.isConnected_preimage_singleton k) p₀ c₂ h₂ e₂ φ ψ
    (congrArg Subtype.val hred) (congrArg Subtype.val hsec)
  let a := pullback.lift P.1 Q.1 (P.2.trans Q.2.symm)
  have ha : a ≫ p = t := by rw [← Category.assoc, pullback.lift_fst, P.2]
  let aPt := precompPoint Y.L a ha
  have ha₁ : aPt P₁ = P := Subtype.ext (pullback.lift_fst _ _ _)
  have ha₂ : aPt P₂ = Q := Subtype.ext (pullback.lift_snd _ _ _)
  have hh := congrArg aPt h
  dsimp only [φ, ψ] at hh
  rw [precompPoint_pushPt, map_mul, map_mul, precompPoint_pushPt, precompPoint_pushPt, ha₁, ha₂] at hh
  exact hh

#print axioms pointed_lift_preserves_mul


/-- Install the quadratic action by lifting its evaluations on the basis `1, ω`.
Source: G34 v1.5, §2.1 (`subsec:moduli`, TeX l.149-150), the order action on the
moduli family (checked against source). -/
theorem exists_lifted_action (a b : ℤ) {S R : Type} [CommRing S] [IsLocalRing S]
    [IsArtinianRing S] [CommRing R] [Nontrivial R] {sig g d n : ℕ}
    (q : S →+* R) (hq : Function.Surjective q)
    (hsmall : RingHom.ker q * IsLocalRing.maximalIdeal S = ⊥)
    {Y : PolarisedAbelianScheme g d n S} {X : PolarisedAbelianScheme g d n R}
    (w : WeilStructure (QuadraticAlgebra ℤ a b) star sig X) {c : X.A ⟶ Y.A}
    (hpb : IsPullback c X.f Y.f (Spec.map (CommRingCat.ofHom q)))
    (hmul : WeilModuliU5Proofs.SqHom hpb)
    (j : Y.A ⟶ Y.A) (hjf : j ≫ Y.f = Y.f)
    (hj : w.act QuadraticAlgebra.omega ≫ c = c ≫ j) :
    ∃ i : WeilAction (QuadraticAlgebra ℤ a b) Y.f Y.L,
      ∀ x, w.act x ≫ c = c ≫ i.act x := by
  let O := QuadraticAlgebra ℤ a b
  let ω : O := QuadraticAlgebra.omega
  let w₀ : WeilAction O X.f X.L :=
    ⟨w.act, w.act_over, w.act_hom, w.act_one, w.act_mul, w.act_add⟩
  obtain ⟨J, hzero, hJ⟩ := exists_pointed_lift q w hpb hmul ω j hjf hj
  have hJhom : WeilModuliU1Table.IsHomPt Y.L J :=
    fun t P Q => pointed_lift_preserves_mul q hq hsmall w hpb hmul ω J hzero hJ t P Q
  let e := Polarisation.idPt Y.f
  let σ := Spec.map (CommRingCat.ofHom q)
  letI := Y.L.pointCommGroup Y.comm Y.f
  letI := X.L.pointCommGroup X.comm X.f
  letI := Y.L.pointGroup (X.f ≫ σ)
  let r := precompPoint Y.L c hpb.w
  let s : SchemeHomOver X.f X.f →* SchemeHomOver (X.f ≫ σ) Y.f :=
    { toFun := WeilModuliU5Proofs.gPt hpb
      map_one' := hmul.gPt_one X.f
      map_mul' := hmul.gPt_mul X.f }
  let baseEval := WeilModuliU1Table.actPt X.L w₀
  let F (x : O) := e ^ x.re * J ^ x.im
  have hbase (x : O) : baseEval x = baseEval 1 ^ x.re * baseEval ω ^ x.im := by
    let B := WeilModuliU1Table.actHom X.L X.comm w₀
    have h := congrArg (fun z => Additive.toMul (B z)) (QuadraticAlgebra.re_smul_add_im_smul x).symm
    change baseEval x = Additive.toMul (B (x.re • 1 + x.im • ω)) at h
    rw [map_add, map_zsmul, map_zsmul, toMul_add, toMul_zsmul, toMul_zsmul] at h
    exact h
  have he : r e = s (baseEval 1) := by
    apply Subtype.ext
    change c ≫ 𝟙 Y.A = w.act 1 ≫ c
    rw [w.act_one, Category.comp_id, Category.id_comp]
  have hJ' : r J = s (baseEval ω) := Subtype.ext hJ.symm
  have hF (x : O) : r (F x) = s (baseEval x) := by
    change r (e ^ x.re * J ^ x.im) = _
    rw [map_mul, map_zpow, map_zpow, he, hJ', hbase x, map_mul, map_zpow, map_zpow]
  have hFcoe (x : O) : w.act x ≫ c = c ≫ (F x).1 := (congrArg Subtype.val (hF x)).symm
  have hehom : WeilModuliU1Table.IsHomPt Y.L e := fun t P Q => by
    apply Subtype.ext
    change (Y.L.mul t P Q).1 ≫ 𝟙 Y.A = (Y.L.mul t (pushPt e.1 e.2 P) (pushPt e.1 e.2 Q)).1
    have hP : pushPt e.1 e.2 P = P := Subtype.ext (Category.comp_id _)
    have hQ : pushPt e.1 e.2 Q = Q := Subtype.ext (Category.comp_id _)
    rw [hP, hQ, Category.comp_id]
  have hFhom (x : O) : WeilModuliU1Table.IsHomPt Y.L (F x) :=
    (WeilModuliU1Table.homSubgroup Y.L Y.comm).mul_mem
      ((WeilModuliU1Table.homSubgroup Y.L Y.comm).zpow_mem hehom _)
      ((WeilModuliU1Table.homSubgroup Y.L Y.comm).zpow_mem hJhom _)
  have huniq {v v' : SchemeHomOver Y.f Y.f}
      (hv : WeilModuliU1Table.IsHomPt Y.L v) (hv' : WeilModuliU1Table.IsHomPt Y.L v')
      (h : r v = r v') : v = v' := by
    apply Subtype.ext
    exact Y.bundle.eq_of_one_comp_eq_one_comp_of_isPullback_of_comp_eq_comp_of_isNilpotent
      Y.L v.1 v'.1 v.2 v'.2
      ((WeilModuliU5Proofs.one_comp_eq_of_hom Y.L _ _ hv).trans
        (WeilModuliU5Proofs.one_comp_eq_of_hom Y.L _ _ hv').symm)
      q hq (WeilModuliU5Proofs.isNilpotent_of_ker_sq q (ker_sq_eq_bot q hsmall)) c hpb
      (congrArg Subtype.val h)
  refine ⟨{
    act := fun x => (F x).1
    act_over := fun x => (F x).2
    act_hom := hFhom
    act_one := congrArg Subtype.val (huniq (hFhom 1) hehom ((hF 1).trans he.symm))
    act_mul := ?_
    act_add := ?_ }, hFcoe⟩
  · intro x y
    let v := WeilModuliU1Table.endComp (F y) (F x)
    have hpush {U : Scheme.{0}} {t : U ⟶ Spec (CommRingCat.of S)} (P : SchemeHomOver t Y.f) :
        pushPt v.1 v.2 P = pushPt (F x).1 (F x).2 (pushPt (F y).1 (F y).2 P) :=
      Subtype.ext (Category.assoc _ _ _).symm
    have hv : WeilModuliU1Table.IsHomPt Y.L v := fun t P Q => by
      rw [hpush, hFhom y, hFhom x, hpush, hpush]
    apply congrArg Subtype.val (huniq (hFhom (x * y)) hv ?_)
    apply Subtype.ext
    change c ≫ (F (x * y)).1 = c ≫ ((F y).1 ≫ (F x).1)
    rw [← hFcoe, ← Category.assoc c, ← hFcoe, Category.assoc, ← hFcoe, w.act_mul, Category.assoc]
  · intro x y U t P
    have hAdd : F (x + y) = F x * F y :=
      huniq (hFhom (x + y)) ((WeilModuliU1Table.homSubgroup Y.L Y.comm).mul_mem (hFhom x) (hFhom y))
        (by rw [hF, map_mul, hF, hF, ← map_mul, ← WeilModuliU1Table.actPt_add X.L X.comm w₀])
    exact (congrArg (fun E : SchemeHomOver Y.f Y.f => pushPt E.1 E.2 P) hAdd).trans
      (WeilModuliU1Table.pushPt_mul Y.L (F x) (F y) P)

#print axioms exists_lifted_action

/-- Assemble a Weil structure from a lifted group action and its Rosati comparison.
Source: G34 v1.5, §2.1 (`subsec:moduli`, TeX l.149-150), the Weil-type structure on the
moduli family (checked against source). -/
theorem exists_structure_of_lifted_action {O S R : Type} [CommRing O] [CommRing S]
    [IsLocalRing S] [CommRing R] [Nontrivial R] {star : O → O} {sig g d n : ℕ}
    (q : S →+* R) (hq : Function.Surjective q)
    (hsmall : RingHom.ker q * IsLocalRing.maximalIdeal S = ⊥)
    {Y : PolarisedAbelianScheme g d n S} {X : PolarisedAbelianScheme g d n R}
    (w : WeilStructure O star sig X) {c : X.A ⟶ Y.A}
    (hpb : SatisfyingUniversalFamily.IsLocalPullbackHom (Spec.map (CommRingCat.ofHom q)) Y X c)
    (hsym : Polarisation.IsSymmetric Y.f Y.L Y.pol)
    (i : WeilAction O Y.f Y.L) (hi : ∀ x, w.act x ≫ c = c ≫ i.act x)
    (hR : Polarisation.RosatiCompatible Y.f Y.L Y.pol i.act i.act_over star) :
    ∃ w' : WeilStructure O star sig Y, ∀ x, w.act x ≫ c = c ≫ w'.act x := by
  obtain ⟨hc, hmul, -, -⟩ := hpb
  exact ⟨{
    act := i.act
    act_over := i.act_over
    act_hom := i.act_hom
    act_one := i.act_one
    act_mul := i.act_mul
    act_add := i.act_add
    act_trace := act_trace_of_smallLift q hq hsmall w hc hmul i.act i.act_over hi
    rosati := hR
    symmetric := hsym }, hi⟩

#print axioms exists_structure_of_lifted_action

private theorem spec_ker_sq_eq_bot {S R : Type} [CommRing S] [CommRing R]
    (q : S →+* R) (hq : Function.Surjective q) (hker : RingHom.ker q ^ 2 = ⊥) :
    (Spec.map (CommRingCat.ofHom q)).ker ^ 2 = ⊥ := by
  let f := CommRingCat.ofHom q
  let σ := Spec.map f
  haveI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective f hq
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    Scheme.Hom.ker_apply]
  change RingHom.ker σ.appTop.hom ^ 2 = ⊥
  let eS := (Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv
  let eR := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  have hn : eR.toRingHom.comp σ.appTop.hom = q.comp eS.toRingHom :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality f)
  have hq' : RingHom.ker σ.appTop.hom = Ideal.comap eS.toRingHom (RingHom.ker q) := by
    rw [← RingHom.ker_equiv_comp _ eR, hn, RingHom.comap_ker]
  have hmap : Ideal.map eS.symm (RingHom.ker q) = Ideal.comap eS.toRingHom (RingHom.ker q) :=
    Ideal.map_symm eS
  calc
    RingHom.ker σ.appTop.hom ^ 2 = Ideal.map eS.symm (RingHom.ker q) ^ 2 :=
      congrArg (· ^ (2 : ℕ)) (hq'.trans hmap.symm)
    _ = Ideal.map eS.symm (RingHom.ker q ^ 2) := (Ideal.map_pow eS.symm (RingHom.ker q) 2).symm
    _ = ⊥ := (congrArg (Ideal.map eS.symm) hker).trans Ideal.map_bot

/-- The reduction comparison and square-zero line rigidity recover the Rosati field. -/
theorem rosatiCompatible_of_lifted_action {O S R : Type} [CommRing O] [CommRing S]
    [IsLocalRing S] [IsArtinianRing S] [Algebra ℂ S] [CommRing R] [Nontrivial R]
    {star : O → O} {sig g d n : ℕ}
    (q : S →+* R) (hq : Function.Surjective q)
    (hsmall : RingHom.ker q * IsLocalRing.maximalIdeal S = ⊥)
    {Y : PolarisedAbelianScheme g d n S} {X : PolarisedAbelianScheme g d n R}
    (w : WeilStructure O star sig X) {c : X.A ⟶ Y.A}
    (hY : SatisfyingUniversalFamily.IsLocalPullbackHom (Spec.map (CommRingCat.ofHom q)) Y X c)
    (i : WeilAction O Y.f Y.L) (hi : ∀ x, w.act x ≫ c = c ≫ i.act x) :
    Polarisation.RosatiCompatible Y.f Y.L Y.pol i.act i.act_over star := by
  have hcomparison := hY
  obtain ⟨hc, -, -, -⟩ := hcomparison
  intro x
  obtain ⟨hM, hN, hleft, hright⟩ :=
    WeilModuliSmallLiftRosatiCompare.rosatiLinePair_on_identity_axes star Y i x
  have hred := WeilModuliSmallLiftRosatiCompare.rosatiLinePair_on_reduction q w hc hY i hi x
  let e := Y.L.one (𝟙 (Spec (CommRingCat.of S)))
  let σ := Spec.map (CommRingCat.ofHom q)
  haveI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom q) hq
  haveI := Y.bundle.smooth
  haveI := Y.bundle.proper
  haveI := AlgebraicGeometry.geometricallyConnected_of_isConnected_preimage_of_section_of_isArtinianRing
    S Y.f Y.bundle.connectedFibres e.1 e.2
  letI := Y.L.grpObjOverMk
  letI := Y.L.isCommMonObj_grpObjOverMk Y.comm
  have he_one : e.1 = (η[Over.mk Y.f]).left :=
    (congrArg Subtype.val Y.L.grpObjOverMk_one_eq).symm
  exact WeilModuliSmallLiftRosatiRigid.lineIsoLocally_of_axes_and_reduction
    σ (spec_ker_sq_eq_bot q hq (ker_sq_eq_bot q hsmall)) Y.f e.1 e.2 he_one X.f c hc
    (rosatiLinePair star Y i x).1 (rosatiLinePair star Y i x).2 hM hN hleft hright (hred := hred)

#print axioms birigidified_line_iso_of_smallLift
#print axioms rosatiCompatible_of_lifted_action

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructure
