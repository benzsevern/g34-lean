module

public import HodgeLean.Foundations.Library.Families.WeilModuliU5
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameCarrierTheta
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyFibre
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyBaseChange
import HodgeLean.Adapters.AbelianEndomorphisms2
import HodgeLean.Foundations.CupProductOfNatural
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_isIntegral_of_field
import HodgeLean.Foundations.Program.SchoenSelectedGeometryOpenPoints
import HodgeLean.Foundations.Program.TorusAlgebraizationB54TransitiveGraph
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM (pushPt)
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
open HodgeLean.Foundations.Program
open Topology
open scoped CategoryTheory.MonObj
open HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Topology.RationalSheafComparison (sheafPullback)

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "j" => (⟨0, 1⟩ : QuadraticAlgebra ℤ (-3) 0)
local notation "CSpec" => Spec (CommRingCat.of ℂ)

section
variable {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
local notation "Q" => PolarisedAbelianScheme.ThetaTypeLocally δ
local notation "P" => PolarisedAbelianScheme.Satisfying g (N + 1) n Q
local notation "W" => WeilPair O star 4 g (N + 1) n Q

variable {M K : Scheme.{0}} {πM : M ⟶ CSpec} {πK : K ⟶ CSpec}
variable {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
  PolarisedAbelianScheme.Satisfying g (N + 1) n
    (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πM}
variable {ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
  WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n
    (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πK}
local notation "FineM" =>
  PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n Q M πM pt
local notation "FineK" => WeilPair.IsFineModuli O star 4 g (N + 1) n Q K πK ptK

set_option quotPrecheck false in
local notation "wp" => fun u : W ℂ ↦
  (Over.homMk (ptK ℂ (𝟙 _) u).1 (ptK ℂ (𝟙 _) u).2 : ComplexPoint (Over.mk πK))

set_option quotPrecheck false in
local notation "actJ" => fun (u : W ℂ) ↦
  (Over.homMk (u.2.act j) (u.2.act_over j) : Over.mk u.1.val.f ⟶ Over.mk u.1.val.f)
open G34HModForgetFrameCarrier (thetaTypeLocally_stable isUnit_natCast_of_three_le)

variable (hn : 3 ≤ n)
  (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
    (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
local notation "GF" => PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily
local notation "GI" => PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso
local notation "stableQ" => (thetaTypeLocally_stable (N := N) (n := n) δ)
local notation "A" => (GF hn stableQ (isUnit_natCast_of_three_le hn) hM)
local notation "eA" => (GI hn stableQ (isUnit_natCast_of_three_le hn) hM)
set_option quotPrecheck false in
local notation "AT" => ComplexPoint (Over.mk ((A).total.hom ≫ πM))
local notation "prA" => Point.map (G34PDBridge.totalProj (Over.mk πM) A)

set_option quotPrecheck false in
local notation "pM" => fun u : P ℂ ↦
  (Over.homMk (pt ℂ (𝟙 _) u).1 (pt ℂ (𝟙 _) u).2 : ComplexPoint (Over.mk πM))

set_option quotPrecheck false in
local notation "incA" => fun (u : P ℂ) (x : ComplexPoint (Over.mk u.val.f)) ↦
  G34PDBridge.fibreIncl (Over.mk πM) A (pM u) (Point.map (eA ℂ (𝟙 _) u).inv x)

/-- The complex-point fibre product of the Weil model and the ordinary universal family.
Source: G34 v1.5, §2.1 `subsec:moduli` (checked against source). -/
abbrev WeilEvalDomain (c : Over.mk πK ⟶ Over.mk πM) :=
  {z : ComplexPoint (Over.mk πK) × AT // prA z.2 = Point.map c z.1}

/-- Agreement with the classified action of the generator on each ordinary fibre.
Source: G34 v1.5, §2.1 `def:weiltype` and `subsec:moduli` (checked against source). -/
abbrev RealizesWeilGenerator (c : Over.mk πK ⟶ Over.mk πM)
    (ev : C(WeilEvalDomain hn hM c, AT)) : Prop :=
  ∀ (u : W ℂ) (x : ComplexPoint (Over.mk u.1.val.f)) (z : WeilEvalDomain hn hM c),
    z.1 = (wp u, incA u.1 x) → ev z = incA u.1 (Point.map (actJ u) x)

private def familyMap (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
    (u : P S) : u.val.A ⟶ (A).total.left :=
  (eA S s u).inv.left ≫ pullback.fst (A).total.hom (pt S s u).1

private theorem familyMap_pullback (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
    (u : P S) : IsPullback (familyMap hn hM S s u) u.val.f (A).total.hom (pt S s u).1 := by
  have hsnd : (eA S s u).inv.left ≫ pullback.snd (A).total.hom (pt S s u).1 = u.val.f :=
    Over.w (eA S s u).inv
  have hw : familyMap hn hM S s u ≫ (A).total.hom = u.val.f ≫ (pt S s u).1 := by
    let p := (pt S s u).1
    let i := (eA S s u).inv.left
    calc
      (i ≫ pullback.fst (A).total.hom p) ≫ (A).total.hom =
          i ≫ (pullback.fst (A).total.hom p ≫ (A).total.hom) := Category.assoc _ _ _
      _ = i ≫ (pullback.snd (A).total.hom p ≫ p) := congrArg (i ≫ ·) pullback.condition
      _ = u.val.f ≫ p := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hsnd)
  exact IsPullback.of_iso_pullback ⟨hw⟩ ((Over.forget _).mapIso (eA S s u).symm) rfl hsnd

private theorem familyMap_comp (S R : Type) [CommRing S] [CommRing R]
    (s : Spec (CommRingCat.of S) ⟶ CSpec) (r : Spec (CommRingCat.of R) ⟶ CSpec)
    (φ : S →+* R)
    (u : P S) (v : P R) (d : v.val.A ⟶ u.val.A)
    (hd : IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) u.val v.val d)
    (hpt : (pt R r v).1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s u).1) :
    d ≫ familyMap hn hM S s u = familyMap hn hM R r v := by
  let hn' := isUnit_natCast_of_three_le hn
  apply hom_ext_of_forall_openImmersion
  intro z
  obtain ⟨T, _, ψ, U, hψ, hx, hU⟩ := exists_openImmersion_specMap (pt R r v).1 (v.val.f z)
  obtain ⟨ξ, hξ⟩ := exists_ringHom_comp_fromSpec _ U hU
  obtain ⟨X, hX⟩ := PolarisedAbelianScheme.exists_isPullback_univ ψ v.val
  obtain ⟨d', hd'⟩ := isLocalPullbackHom_of_isPullback hX
  let XQ : P T := ⟨X, stableQ R T ψ v.val X hX v.prop⟩
  have hXpt : (pt T (Spec.map (CommRingCat.ofHom ψ) ≫ r) XQ).1 =
      Spec.map (CommRingCat.ofHom ξ) ≫ U.2.fromSpec :=
    (hM.pt_pullback R T ψ r _ rfl v XQ hX).trans hξ
  obtain ⟨e, he⟩ := exists_localPullbackHom_piece stableQ hM U ξ XQ hXpt
  have hcomp : Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hξ' : Spec.map (CommRingCat.ofHom (ψ.comp φ)) ≫ (pt S s u).1 =
      Spec.map (CommRingCat.ofHom ξ) ≫ U.2.fromSpec := by
    rw [hcomp, Category.assoc, ← hpt, hξ]
  have hu := (exists_classifyingHom hn stableQ hn' hM S s u).choose_spec.2 T (ψ.comp φ) U ξ hξ'
    X (d' ≫ d) e ((hd.comp hd').congr_base hcomp.symm) he
  have hv := (exists_classifyingHom hn stableQ hn' hM R r v).choose_spec.2 T ψ U ξ hξ
    X d' e hd' he
  obtain ⟨y, hy⟩ := hx
  obtain ⟨b, hb, -⟩ := exists_preimage_of_isPullback hd'.fst z y hy.symm
  refine ⟨X.A, d', isOpenImmersion_of_isLocalPullbackHom hd' hψ, ⟨b, hb⟩, ?_⟩
  unfold familyMap
  rw [PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso_inv_fst,
    PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso_inv_fst]
  exact (Category.assoc d' d _).symm.trans (hu.trans hv.symm)

private theorem incA_left (u : P ℂ) (x : ComplexPoint (Over.mk u.val.f)) :
    (incA u x).left = x.left ≫ familyMap hn hM ℂ (𝟙 _) u := by
  change (x.left ≫ (eA ℂ (𝟙 _) u).inv.left) ≫ pullback.fst _ _ = _
  exact Category.assoc x.left (eA ℂ (𝟙 _) u).inv.left _

private theorem incA_base (u : P ℂ) (x : ComplexPoint (Over.mk u.val.f)) :
    prA (incA u x) = pM u :=
  G34HModFamilyBaseChange.totalProj_fibreIncl _ _ _ _

private theorem incA_injective (u : P ℂ) : Function.Injective (incA u) := by
  intro x y h
  apply Over.OverMorphism.ext
  apply (familyMap_pullback hn hM ℂ (𝟙 _) u).hom_ext
  · rw [← incA_left hn hM, ← incA_left hn hM, h]
  · exact (Over.w x).trans (Over.w y).symm

private theorem exists_incA (u : P ℂ) (a : AT) (ha : prA a = pM u) :
    ∃ x : ComplexPoint (Over.mk u.val.f), incA u x = a := by
  have h : a.left ≫ (A).total.hom = (𝟙 CSpec) ≫ (pt ℂ (𝟙 _) u).1 := by
    rw [Category.id_comp]
    exact congrArg CommaMorphism.left ha
  let sq := familyMap_pullback hn hM ℂ (𝟙 _) u
  let x : ComplexPoint (Over.mk u.val.f) := Over.homMk (sq.lift a.left (𝟙 _) h)
    (sq.lift_snd _ _ _)
  refine ⟨x, Over.OverMorphism.ext ?_⟩
  rw [incA_left]
  exact sq.lift_fst _ _ _

private theorem over_eq_of_pt_eq (c : Over.mk πK ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec) (u : W S),
      (ptK S s u).1 ≫ c.left = (pt S s u.1).1)
    (u : W ℂ) : Point.map c (wp u) = pM u.1 :=
  Over.OverMorphism.ext (hc ℂ (𝟙 _) u)

private theorem familyMap_of_iso (u v : P ℂ) (e : u.val.A ⟶ v.val.A)
    (he : IsLocalPullbackHom (𝟙 _) v.val u.val e) (hpt : (pt ℂ (𝟙 _) u).1 = (pt ℂ (𝟙 _) v).1) :
    e ≫ familyMap hn hM ℂ (𝟙 _) v = familyMap hn hM ℂ (𝟙 _) u := by
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 CSpec := by
    rw [show CommRingCat.ofHom (RingHom.id ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]
  exact familyMap_comp hn hM ℂ ℂ (𝟙 _) (𝟙 _) (RingHom.id ℂ)
    v u e (he.congr_base hid.symm) (by rw [hid, Category.id_comp, hpt])

private theorem incA_of_iso (u v : P ℂ) (e : u.val.A ⟶ v.val.A)
    (he : IsLocalPullbackHom (𝟙 _) v.val u.val e) (hpt : (pt ℂ (𝟙 _) u).1 = (pt ℂ (𝟙 _) v).1)
    (x : ComplexPoint (Over.mk u.val.f)) :
    incA v (Point.map (Over.homMk e (he.fst.w.trans (Category.comp_id _))) x) = incA u x := by
  apply Over.OverMorphism.ext
  rw [incA_left, incA_left]
  change (x.left ≫ e) ≫ familyMap hn hM ℂ (𝟙 _) v = x.left ≫ familyMap hn hM ℂ (𝟙 _) u
  rw [Category.assoc, familyMap_of_iso hn hM u v e he hpt]

private theorem intertwines_of_generator (u v : W ℂ) (e : u.1.val.A ⟶ v.1.val.A)
    (he : IsLocalPullbackHom (𝟙 _) v.1.val u.1.val e)
    (hj : u.2.act j ≫ e = e ≫ v.2.act j) :
    ∀ x : O, u.2.act x ≫ e = e ≫ v.2.act x := by
  obtain ⟨sq, hmul, -, -⟩ := he
  have hw : e ≫ v.1.val.f = u.1.val.f := sq.w.trans (Category.comp_id _)
  let _ := v.1.val.L.pointCommGroup v.1.val.comm (u.1.val.f ≫ 𝟙 _)
  let push (x : SchemeHomOver u.1.val.f u.1.val.f) :
      SchemeHomOver (u.1.val.f ≫ 𝟙 _) v.1.val.f :=
    ⟨x.1 ≫ e, by rw [Category.assoc, hw, x.2, Category.comp_id]⟩
  let x₀ : SchemeHomOver u.1.val.f u.1.val.f := ⟨𝟙 _, Category.id_comp _⟩
  let x₁ : SchemeHomOver (u.1.val.f ≫ 𝟙 _) v.1.val.f := push x₀
  let l : O →+ Additive (SchemeHomOver (u.1.val.f ≫ 𝟙 _) v.1.val.f) :=
    AddMonoidHom.mk' (fun x ↦ Additive.ofMul (push (pushPt (u.2.act x) (u.2.act_over x) x₀)))
      (fun x y ↦ by
        change Additive.ofMul (push (pushPt (u.2.act (x + y)) (u.2.act_over (x + y)) x₀)) = _
        rw [u.2.act_add x y u.1.val.f x₀]
        exact congrArg Additive.ofMul (Subtype.ext (hmul _ _ _)))
  let r : O →+ Additive (SchemeHomOver (u.1.val.f ≫ 𝟙 _) v.1.val.f) :=
    AddMonoidHom.mk' (fun x ↦ Additive.ofMul (pushPt (v.2.act x) (v.2.act_over x) x₁))
      (fun x y ↦ congrArg Additive.ofMul (v.2.act_add x y _ x₁))
  have hlr (x : O) (hx : u.2.act x ≫ e = e ≫ v.2.act x) : l x = r x := by
    change Additive.ofMul (push (pushPt (u.2.act x) (u.2.act_over x) x₀)) =
      Additive.ofMul (pushPt (v.2.act x) (v.2.act_over x) x₁)
    apply congrArg Additive.ofMul
    apply Subtype.ext
    change ((𝟙 _ ≫ u.2.act x) ≫ e) = (𝟙 _ ≫ e) ≫ v.2.act x
    simpa only [Category.id_comp] using hx
  have h1 : l 1 = r 1 := hlr 1 (by rw [u.2.act_one, v.2.act_one, Category.id_comp, Category.comp_id])
  have hJ : l j = r j := hlr j hj
  intro x
  have hexp : x.re • (1 : O) + x.im • j = x := QuadraticAlgebra.re_smul_add_im_smul x
  have hx : l x = r x := by
    rw [← hexp, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1, hJ]
  have hout := congrArg (fun a ↦ (Additive.toMul a).1) hx
  change ((𝟙 _ ≫ u.2.act x) ≫ e) = (𝟙 _ ≫ e) ≫ v.2.act x at hout
  simpa only [Category.id_comp] using hout

private theorem classified_surjective (hK : FineK) (k : ComplexPoint (Over.mk πK)) :
    ∃ u : W ℂ, wp u = k := by
  obtain ⟨u, hu⟩ := hK.pt_surjective ℂ (𝟙 _) ⟨k.left, Over.w k⟩
  exact ⟨u, Over.OverMorphism.ext (congrArg Subtype.val hu)⟩

/-- Agreement on the generator after ordinary fibre comparison identifies the Weil point.
Source: G34 v1.5, §2.1 `def:weiltype` and `subsec:moduli` (checked against source). -/
theorem eq_weilPoint_of_generatorEvaluation (hK : FineK)
    (c : Over.mk πK ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec) (u : W S),
      (ptK S s u).1 ≫ c.left = (pt S s u.1).1)
    (ev : C(WeilEvalDomain hn hM c, AT))
    (hev : RealizesWeilGenerator hn hM (ptK := ptK) c ev)
    (u : W ℂ) (k : ComplexPoint (Over.mk πK)) (hb : Point.map c k = pM u.1)
    (heq : ∀ (x : ComplexPoint (Over.mk u.1.val.f)) (z : WeilEvalDomain hn hM c),
      z.1 = (k, incA u.1 x) → ev z = incA u.1 (Point.map (actJ u) x)) :
    k = wp u := by
  obtain ⟨v, hv⟩ := classified_surjective hK k
  have hbase : pM u.1 = pM v.1 := hb.symm.trans
    ((congrArg (Point.map c) hv.symm).trans (over_eq_of_pt_eq c hc v))
  have hpt : (pt ℂ (𝟙 _) u.1).1 = (pt ℂ (𝟙 _) v.1).1 := congrArg CommaMorphism.left hbase
  have hiso : PolarisedAbelianScheme.Iso u.1.val v.1.val :=
    hM.pt_injective ℂ (𝟙 _) u.1 v.1 (Subtype.ext hpt)
  obtain ⟨d, hd⟩ := isLocalPullbackHom_of_iso hiso
  have : IsIso d := hd.fst.isIso_fst_of_isIso
  let D : Over.mk u.1.val.f ⟶ Over.mk v.1.val.f :=
    Over.homMk d (hd.fst.w.trans (Category.comp_id _))
  have hJ : Point.map (actJ u ≫ D) = Point.map (D ≫ actJ v) := by
    funext x
    let z : WeilEvalDomain hn hM c := ⟨(k, incA u.1 x), (incA_base hn hM u.1 x).trans hb.symm⟩
    have hz : z.1 = (wp v, incA v.1 (Point.map D x)) :=
      Prod.ext hv.symm (incA_of_iso hn hM u.1 v.1 d hd hpt x).symm
    have hx := (hev v (Point.map D x) z hz).symm.trans (heq x z rfl)
    apply incA_injective hn hM v.1
    rw [Point.map_comp_apply, Point.map_comp_apply, incA_of_iso hn hM u.1 v.1 d hd hpt]
    exact hx.symm
  have : Smooth u.1.val.f := u.1.val.bundle.smooth
  have : Smooth v.1.val.f := v.1.val.bundle.smooth
  have : IsProper v.1.val.f := v.1.val.bundle.proper
  have hred : IsReduced u.1.val.A := isReduced_of_smooth_of_field u.1.val.f
  have hftU : LocallyOfFiniteType u.1.val.f := inferInstance
  have hftV : LocallyOfFiniteType v.1.val.f := inferInstance
  have hsep : IsSeparated v.1.val.f := inferInstance
  have hact : actJ u ≫ D = D ≫ actJ v :=
    @b54_morphism_ext_complexPoints (Over.mk u.1.val.f) (Over.mk v.1.val.f)
      hred hftU hftV hsep (actJ u ≫ D) (D ≫ actJ v) hJ
  have hW : WeilStructure.Iso u.2 v.2 :=
    ⟨asIso d, hd, intertwines_of_generator u v d hd (congrArg CommaMorphism.left hact)⟩
  exact hv.symm.trans (Over.OverMorphism.ext
    (congrArg Subtype.val (hK.pt_iso ℂ (𝟙 _) u v hW)).symm)

/-- The native Weil generator is multiplicative on complex points of its representing scheme.
Source: G34 v1.5, §2.1 `def:weiltype` (checked against source), and `WeilStructure.act_hom`. -/
theorem pointMap_generator_mul (u : W ℂ) :
    letI := u.1.val.L.grpObjOverMk
    ∀ x y : ComplexPoint (Over.mk u.1.val.f),
      Point.map (actJ u) (x * y) = Point.map (actJ u) x * Point.map (actJ u) y := by
  letI := u.1.val.L.grpObjOverMk
  intro x y
  apply Over.OverMorphism.ext
  have h := congrArg Subtype.val
    (u.2.act_hom j (𝟙 CSpec) (overHomToSchemeHomOver x) (overHomToSchemeHomOver y))
  rw [← u.1.val.L.overHomToSchemeHomOver_mul (𝟙 CSpec) x y] at h
  rw [show pushPt (u.2.act j) (u.2.act_over j) (overHomToSchemeHomOver x) =
      overHomToSchemeHomOver (Point.map (actJ u) x) from rfl,
    show pushPt (u.2.act j) (u.2.act_over j) (overHomToSchemeHomOver y) =
      overHomToSchemeHomOver (Point.map (actJ u) y) from rfl] at h
  rw [← u.1.val.L.overHomToSchemeHomOver_mul] at h
  exact h

private theorem pointMap_fibreComparison_mul (u v : P ℂ)
    (d : Over.mk u.val.f ⟶ Over.mk v.val.f)
    (hd : IsLocalPullbackHom (𝟙 CSpec) v.val u.val d.left) :
    letI := u.val.L.grpObjOverMk
    letI := v.val.L.grpObjOverMk
    ∀ x y : ComplexPoint (Over.mk u.val.f), Point.map d (x * y) = Point.map d x * Point.map d y := by
  letI := u.val.L.grpObjOverMk
  letI := v.val.L.grpObjOverMk
  intro x y
  apply Over.OverMorphism.ext
  have hm := hd.2.1 (𝟙 CSpec) (overHomToSchemeHomOver x) (overHomToSchemeHomOver y)
  rw [← u.val.L.overHomToSchemeHomOver_mul (𝟙 CSpec) x y] at hm
  change (x * y).left ≫ d.left = _
  refine hm.trans ((mul_val_congr v.val.L (Category.comp_id (𝟙 CSpec)) _ _
    (overHomToSchemeHomOver (Point.map d x)) (overHomToSchemeHomOver (Point.map d y))
    rfl rfl).trans ?_)
  exact congrArg Subtype.val
    (v.val.L.overHomToSchemeHomOver_mul (𝟙 CSpec) (Point.map d x) (Point.map d y)).symm

-- The normalization calculation met the recursion-depth limit inside the packaged fibre.
set_option maxRecDepth 4000 in
private theorem degreeOnePullback_eq_of_sheafPullback (X : Over CSpec)
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (f g : X ⟶ X)
    (h : sheafPullback (TopCat.ofHom (Point.continuousMap f)) 1 =
      sheafPullback (TopCat.ofHom (Point.continuousMap g)) 1) :
    complexPointPullback X f 1 = complexPointPullback X g 1 := by
  apply LinearMap.ext
  intro v
  let comparison := cupComparison X 1
  let fTop := TopCat.ofHom (Point.continuousMap f)
  let gTop := TopCat.ofHom (Point.continuousMap g)
  let fSing := AlgebraicTopology.Singular.cohomologyMap ℚ 1 fTop
  let gSing := AlgebraicTopology.Singular.cohomologyMap ℚ 1 gTop
  have hf := CupProductOfNatural.cupComparison_sheafPullback (X := X) X fTop 1 v
  have hg := CupProductOfNatural.cupComparison_sheafPullback (X := X) X gTop 1 v
  have hfg : CupProductOfNatural.sheafPullbackLinear fTop 1 v =
      CupProductOfNatural.sheafPullbackLinear gTop 1 v := DFunLike.congr_fun h v
  apply comparison.injective
  change comparison (comparison.symm (fSing (comparison v))) =
    comparison (comparison.symm (gSing (comparison v)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact hf.symm.trans ((congrArg comparison hfg).trans hg)

private theorem fibreEndomorphisms_eq_of_sheafPullback (u : P ℂ)
    (hprojective : IsProjective u.val.f)
    (f g : Over.mk u.val.f ⟶ Over.mk u.val.f)
    (hf : letI := u.val.L.grpObjOverMk
      ∀ x y : ComplexPoint (Over.mk u.val.f), Point.map f (x * y) = Point.map f x * Point.map f y)
    (hg : letI := u.val.L.grpObjOverMk
      ∀ x y : ComplexPoint (Over.mk u.val.f), Point.map g (x * y) = Point.map g x * Point.map g y)
    (h : sheafPullback (TopCat.ofHom (Point.continuousMap f)) 1 =
      sheafPullback (TopCat.ofHom (Point.continuousMap g)) 1) : f = g := by
  let X := Over.mk u.val.f
  letI : GrpObj X := u.val.L.grpObjOverMk
  letI : IsIntegral X.left := u.val.bundle.isIntegral_of_field
  letI : Smooth X.hom := u.val.bundle.smooth
  letI : IsProjective X.hom := hprojective
  let F : AbelianEnd X := ⟨f, (spec_isMonHom_iff_pointMap_mul X f).mpr hf⟩
  let G : AbelianEnd X := ⟨g, (spec_isMonHom_iff_pointMap_mul X g).mpr hg⟩
  exact congrArg AbelianEnd.hom (spec_abelianEndAction_injective X
    (a₁ := F) (a₂ := G) (degreeOnePullback_eq_of_sheafPullback X f g h))

/-- Degree-one pullback of the generator, read on the fixed ordinary fibre, identifies the Weil
point. The test map must realize evaluation over that point.
Source: G34 v1.5, §2.1 `def:weiltype` and `subsec:moduli` (TeX lines 139–151, checked against
source). -/
theorem eq_weilPoint_of_generatorEvaluation_degreeOne (hK : FineK)
    (c : Over.mk πK ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec) (u : W S),
      (ptK S s u).1 ≫ c.left = (pt S s u.1).1)
    (ev : C(WeilEvalDomain hn hM c, AT))
    (hev : RealizesWeilGenerator hn hM (ptK := ptK) c ev)
    (u : W ℂ) (hprojective : IsProjective u.1.val.f)
    (k : ComplexPoint (Over.mk πK)) (hb : Point.map c k = pM u.1)
    (f : C(ComplexPoint (Over.mk u.1.val.f), ComplexPoint (Over.mk u.1.val.f)))
    (heq : ∀ (x : ComplexPoint (Over.mk u.1.val.f)) (z : WeilEvalDomain hn hM c),
      z.1 = (k, incA u.1 x) → ev z = incA u.1 (f x))
    (hpull : sheafPullback (TopCat.ofHom f) 1 =
      sheafPullback (TopCat.ofHom (Point.continuousMap (actJ u))) 1) :
    k = wp u := by
  obtain ⟨v, hv⟩ := classified_surjective hK k
  have hbase : pM u.1 = pM v.1 := hb.symm.trans
    ((congrArg (Point.map c) hv.symm).trans (over_eq_of_pt_eq c hc v))
  have hpt : (pt ℂ (𝟙 _) u.1).1 = (pt ℂ (𝟙 _) v.1).1 := congrArg CommaMorphism.left hbase
  obtain ⟨d, hd⟩ := isLocalPullbackHom_of_iso
    (hM.pt_injective ℂ (𝟙 _) u.1 v.1 (Subtype.ext hpt))
  have : IsIso d := hd.fst.isIso_fst_of_isIso
  let e : Over.mk u.1.val.f ≅ Over.mk v.1.val.f :=
    Over.isoMk (asIso d) (hd.fst.w.trans (Category.comp_id _))
  let g := e.hom ≫ actJ v ≫ e.inv
  have hmap (x : ComplexPoint (Over.mk u.1.val.f)) :
      Point.map e.hom (f x) = Point.map (actJ v) (Point.map e.hom x) := by
    let z : WeilEvalDomain hn hM c := ⟨(k, incA u.1 x), (incA_base hn hM u.1 x).trans hb.symm⟩
    have hz : z.1 = (wp v, incA v.1 (Point.map e.hom x)) :=
      Prod.ext hv.symm (incA_of_iso hn hM u.1 v.1 d hd hpt x).symm
    apply incA_injective hn hM v.1
    exact (incA_of_iso hn hM u.1 v.1 d hd hpt (f x)).trans
      ((heq x z rfl).symm.trans (hev v (Point.map e.hom x) z hz))
  have hgf : Point.continuousMap g = f := by
    apply ContinuousMap.ext
    intro x
    change Point.map g x = f x
    rw [Point.map_comp_apply, Point.map_comp_apply, ← hmap x, ← Point.map_comp_apply,
      e.hom_inv_id, Point.map_id]
  have hmul := pointMap_fibreComparison_mul u.1 v.1 e.hom hd
  have hmulV := pointMap_generator_mul v
  have hgMul : letI := u.1.val.L.grpObjOverMk
      ∀ x y : ComplexPoint (Over.mk u.1.val.f), Point.map g (x * y) =
        Point.map g x * Point.map g y := by
    letI := u.1.val.L.grpObjOverMk
    intro x y
    change Point.continuousMap g (x * y) = Point.continuousMap g x * Point.continuousMap g y
    rw [hgf]
    apply (Point.isoMapHomeomorph e).injective
    change Point.map e.hom (f (x * y)) = Point.map e.hom (f x * f y)
    rw [hmap, hmul x y, hmulV, hmul (f x) (f y), hmap x, hmap y]
  have hgg : g = actJ u :=
    fibreEndomorphisms_eq_of_sheafPullback u.1 hprojective g (actJ u)
      hgMul (pointMap_generator_mul u) (hgf.symm ▸ hpull)
  apply eq_weilPoint_of_generatorEvaluation hn hM hK c hc ev hev u k hb
  intro x z hz
  refine (heq x z hz).trans (congrArg (incA u.1) ?_)
  exact (DFunLike.congr_fun hgf.symm x).trans (congrArg (fun a ↦ Point.map a x) hgg)

private theorem exists_pointwiseEvaluation (hK : FineK)
    (c : Over.mk πK ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec) (u : W S),
      (ptK S s u).1 ≫ c.left = (pt S s u.1).1)
    (z : WeilEvalDomain hn hM c) :
    ∃ a : AT, prA a = prA z.1.2 ∧
      ∀ (u : W ℂ) (x : ComplexPoint (Over.mk u.1.val.f)),
        z.1 = (wp u, incA u.1 x) → a = incA u.1 (Point.map (actJ u) x) := by
  obtain ⟨v, hv⟩ := classified_surjective hK z.1.1
  have hb : prA z.1.2 = pM v.1 := z.2.trans
    ((congrArg (Point.map c) hv.symm).trans (over_eq_of_pt_eq c hc v))
  obtain ⟨y, hy⟩ := exists_incA hn hM v.1 z.1.2 hb
  refine ⟨incA v.1 (Point.map (actJ v) y), (incA_base hn hM v.1 _).trans hb.symm, ?_⟩
  intro u x hz
  have hptK : ptK ℂ (𝟙 _) u = ptK ℂ (𝟙 _) v :=
    Subtype.ext (congrArg CommaMorphism.left ((congrArg Prod.fst hz).symm.trans hv.symm))
  have hpt : (pt ℂ (𝟙 _) u.1).1 = (pt ℂ (𝟙 _) v.1).1 := by
    rw [← hc ℂ (𝟙 _) u, ← hc ℂ (𝟙 _) v, hptK]
  obtain ⟨e, he, hact⟩ := hK.pt_injective ℂ (𝟙 _) u v hptK
  let d : Over.mk u.1.val.f ⟶ Over.mk v.1.val.f :=
    Over.homMk e.hom (he.fst.w.trans (Category.comp_id _))
  have hyx : y = Point.map d x := (incA_injective hn hM v.1)
    (hy.trans ((congrArg Prod.snd hz).trans (incA_of_iso hn hM u.1 v.1 e.hom he hpt x).symm))
  have hJ : d ≫ actJ v = actJ u ≫ d := Over.OverMorphism.ext (hact j).symm
  rw [hyx, ← Point.map_comp_apply, hJ, Point.map_comp_apply]
  exact incA_of_iso hn hM u.1 v.1 e.hom he hpt _

section AffineEvaluation

variable (c : Over.mk πK ⟶ Over.mk πM)
variable (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
  (u : WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n
    (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
  (ptK S s u).1 ≫ c.left = (pt S s u.1).1)
variable (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
  (u : WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n
    (PolarisedAbelianScheme.ThetaTypeLocally δ) S)

set_option quotPrecheck false in
local notation "X" => Over.mk (u.1.val.f ≫ s)
set_option quotPrecheck false in
local notation "β" => (Over.homMk (ptK S s u).1 (ptK S s u).2 : Over.mk s ⟶ Over.mk πK)
set_option quotPrecheck false in
local notation "φX" => (Over.homMk u.1.val.f rfl : X ⟶ Over.mk s)

private def affineTotalMap : X ⟶ Over.mk ((A).total.hom ≫ πM) :=
  Over.homMk (familyMap hn hM S s u.1) (by
    change familyMap hn hM S s u.1 ≫ ((A).total.hom ≫ πM) = u.1.val.f ≫ s
    calc
      _ = (familyMap hn hM S s u.1 ≫ (A).total.hom) ≫ πM := (Category.assoc _ _ _).symm
      _ = (u.1.val.f ≫ (pt S s u.1).1) ≫ πM :=
        congrArg (· ≫ πM) (familyMap_pullback hn hM S s u.1).w
      _ = _ := (Category.assoc _ _ _).trans (congrArg (u.1.val.f ≫ ·) (pt S s u.1).2))

private def affineAct : X ⟶ X :=
  Over.homMk (u.2.act j) (by
    change u.2.act j ≫ (u.1.val.f ≫ s) = u.1.val.f ≫ s
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (u.2.act_over j)))

local notation "γ" => affineTotalMap hn hM S s u

private def affineEvalInput (a : ComplexPoint X) : WeilEvalDomain hn hM c :=
  ⟨(Point.map β (Point.map φX a), Point.map γ a), Over.OverMorphism.ext (by
    change (a.left ≫ familyMap hn hM S s u.1) ≫ (A).total.hom =
      ((a.left ≫ u.1.val.f) ≫ (ptK S s u).1) ≫ c.left
    rw [Category.assoc, (familyMap_pullback hn hM S s u.1).w, Category.assoc,
      Category.assoc, hc S s u])⟩

private theorem affinePoint_map (hK : FineK) (a : ComplexPoint X) :
    ∃ (v : W ℂ) (x : ComplexPoint (Over.mk v.1.val.f)),
      (affineEvalInput hn hM c hc S s u a).1 = (wp v, incA v.1 x) ∧
      Point.map γ (Point.map (affineAct S s u) a) = incA v.1 (Point.map (actJ v) x) := by
  let p : ComplexPoint (Over.mk s) := Point.map φX a
  let φ : S →+* ℂ := (Spec.preimage p.left).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = p.left := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hφs : Spec.map (CommRingCat.ofHom φ) ≫ s = 𝟙 CSpec := (congrArg (· ≫ s) hφ).trans (Over.w p)
  obtain ⟨Y, hY⟩ := PolarisedAbelianScheme.exists_isPullback φ u.1.val
  let YQ : P ℂ := ⟨Y, stableQ S ℂ φ u.1.val Y hY u.1.prop⟩
  obtain ⟨w, d, hd, hact⟩ := WeilStructure.exists_isPullback φ hY u.2
  let v : W ℂ := ⟨YQ, w⟩
  have hp : a.left ≫ u.1.val.f = (𝟙 CSpec) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [hφ, Category.id_comp]
    rfl
  let x : ComplexPoint (Over.mk v.1.val.f) :=
    Over.homMk (hd.fst.lift a.left (𝟙 _) hp) (hd.fst.lift_snd _ _ _)
  have hxd : x.left ≫ d = a.left := hd.fst.lift_fst _ _ _
  have hvc := familyMap_comp hn hM S ℂ s (𝟙 _) φ u.1 v.1 d hd
    (hM.pt_pullback S ℂ φ s (𝟙 _) hφs u.1 v.1 hY)
  refine ⟨v, x, Prod.ext ?_ ?_, ?_⟩
  · apply Over.OverMorphism.ext
    exact (congrArg (· ≫ (ptK S s u).1) hφ.symm).trans
      (hK.pt_pullback S ℂ φ s (𝟙 _) hφs u v ⟨d, hd, hact⟩).symm
  · apply Over.OverMorphism.ext
    rw [incA_left, ← hvc, ← Category.assoc, hxd]
    rfl
  · apply Over.OverMorphism.ext
    rw [incA_left, ← hvc]
    change (a.left ≫ u.2.act j) ≫ familyMap hn hM S s u.1 =
      (x.left ≫ v.2.act j) ≫ d ≫ familyMap hn hM S s u.1
    have hj : v.2.act j ≫ d = d ≫ u.2.act j := hact j
    have hxj : (x.left ≫ v.2.act j) ≫ d = a.left ≫ u.2.act j := calc
      _ = x.left ≫ (v.2.act j ≫ d) := Category.assoc _ _ _
      _ = x.left ≫ (d ≫ u.2.act j) := congrArg (x.left ≫ ·) hj
      _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.2.act j) hxd)
    exact ((Category.assoc (x.left ≫ v.2.act j) d _).symm.trans
      (congrArg (· ≫ familyMap hn hM S s u.1) hxj)).symm

private theorem affineEvalInput_range :
    Set.range (affineEvalInput hn hM c hc S s u) =
      (fun z : WeilEvalDomain hn hM c ↦ z.1.1) ⁻¹' Set.range (Point.map β) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Point.map φX a, rfl⟩
  · rintro ⟨p, hp⟩
    change Point.map β p = z.1.1 at hp
    have h : z.1.2.left ≫ (A).total.hom = p.left ≫ (pt S s u.1).1 := by
      have hz := congrArg CommaMorphism.left z.2
      change z.1.2.left ≫ (A).total.hom = z.1.1.left ≫ c.left at hz
      calc
        _ = z.1.1.left ≫ c.left := hz
        _ = (p.left ≫ (ptK S s u).1) ≫ c.left :=
          congrArg (fun k : ComplexPoint (Over.mk πK) ↦ k.left ≫ c.left) hp.symm
        _ = _ := (Category.assoc _ _ _).trans (congrArg (p.left ≫ ·) (hc S s u))
    let sq := familyMap_pullback hn hM S s u.1
    let a : ComplexPoint X := Over.homMk (sq.lift z.1.2.left p.left h) (by
      change sq.lift z.1.2.left p.left h ≫ (u.1.val.f ≫ s) = 𝟙 CSpec
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s) (sq.lift_snd _ _ _)).trans (Over.w p)))
    refine ⟨a, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hpa : Point.map φX a = p := Over.OverMorphism.ext (sq.lift_snd _ _ _)
      change Point.map β (Point.map φX a) = z.1.1
      rw [hpa, hp]
    · exact Over.OverMorphism.ext (sq.lift_fst _ _ _)

private theorem affineEvalInput_openEmbedding (hβ : IsOpenEmbedding (Point.map β)) :
    IsOpenEmbedding (affineEvalInput hn hM c hc S s u) := by
  let sq := familyMap_pullback hn hM S s u.1
  let i : X ≅ Over.mk (pullback.snd (A).total.hom (pt S s u.1).1 ≫ s) :=
    Over.isoMk sq.isoPullback (by
      change sq.isoPullback.hom ≫ (pullback.snd (A).total.hom (pt S s u.1).1 ≫ s) = u.1.val.f ≫ s
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) sq.isoPullback_hom_snd))
  have hpair := (G34HModFamilyBaseChange.isEmbedding_pullbackPair
    (A).total.hom (pt S s u.1).1 πM s (pt S s u.1).2).comp (Point.isoMapHomeomorph i).isEmbedding
  have hpair' : IsEmbedding (fun a : ComplexPoint X ↦ (Point.map γ a, Point.map φX a)) := by
    convert hpair using 1
    funext a
    refine Prod.ext (Over.OverMorphism.ext ?_) (Over.OverMorphism.ext ?_)
    · change a.left ≫ familyMap hn hM S s u.1 =
        (a.left ≫ sq.isoPullback.hom) ≫ pullback.fst _ _
      rw [Category.assoc, sq.isoPullback_hom_fst]
    · change a.left ≫ u.1.val.f = (a.left ≫ sq.isoPullback.hom) ≫ pullback.snd _ _
      rw [Category.assoc, sq.isoPullback_hom_snd]
  have hid : IsEmbedding (id : AT → AT) := IsEmbedding.id
  have hprod : IsEmbedding
      (Subtype.val ∘ affineEvalInput hn hM c hc S s u) :=
    (Homeomorph.prodComm AT (ComplexPoint (Over.mk πK))).isEmbedding.comp
      ((hid.prodMap hβ.isEmbedding).comp hpair')
  have hsub : IsEmbedding
      (Subtype.val : WeilEvalDomain hn hM c → ComplexPoint (Over.mk πK) × AT) := IsEmbedding.subtypeVal
  refine ⟨(IsEmbedding.of_comp_iff hsub).mp hprod, ?_⟩
  have hopen : IsOpen ((fun z : WeilEvalDomain hn hM c ↦ z.1.1) ⁻¹' Set.range (Point.map β)) :=
    hβ.isOpen_range.preimage (continuous_fst.comp continuous_subtype_val)
  exact (affineEvalInput_range hn hM c hc S s u).symm ▸ hopen

end AffineEvaluation

/-- Evaluate the Weil generator continuously on the pullback of the ordinary family.
Source: G34 v1.5, §2.1 `subsec:moduli` and §6 `lem:locus` (checked against source). -/
theorem exists_complexWeilGeneratorEvaluation (hK : FineK)
    (c : Over.mk πK ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec) (u : W S),
      (ptK S s u).1 ≫ c.left = (pt S s u.1).1) :
    ∃ ev : C(WeilEvalDomain hn hM c, AT),
      (∀ z, prA (ev z) = prA z.1.2) ∧ RealizesWeilGenerator hn hM (ptK := ptK) c ev := by
  classical
  let E : WeilEvalDomain hn hM c → AT := fun z ↦ (exists_pointwiseEvaluation hn hM hK c hc z).choose
  have hE (z : WeilEvalDomain hn hM c) : prA (E z) = prA z.1.2 ∧
      ∀ (u : W ℂ) (x : ComplexPoint (Over.mk u.1.val.f)),
        z.1 = (wp u, incA u.1 x) → E z = incA u.1 (Point.map (actJ u) x) :=
    (exists_pointwiseEvaluation hn hM hK c hc z).choose_spec
  have hcont : Continuous E := by
    rw [continuous_iff_continuousAt]
    intro z
    let i := K.affineOpenCover.idx z.1.1.underlying
    let R := K.affineOpenCover.X i
    let f := K.affineOpenCover.f i
    let s := f ≫ πK
    obtain ⟨u, hu⟩ := hK.pt_surjective ↑R s ⟨f, rfl⟩
    let b : Over.mk s ⟶ Over.mk πK := Over.homMk (ptK ↑R s u).1 (ptK ↑R s u).2
    have hb : b.left = f := congrArg Subtype.val hu
    have hf : IsOpenImmersion (K.affineOpenCover.f i) := inferInstance
    have : IsOpenImmersion b.left := hb.symm ▸ hf
    have hopen := s0_open_immersion_complex_embedding b
    have hr : z.1.1.underlying ∈ Set.range b.left := by
      rw [hb]
      exact K.affineOpenCover.covers _
    obtain ⟨p, hp⟩ := s0_open_immersion_lift_complex_point b z.1.1 hr
    have hmem : z ∈ Set.range (affineEvalInput hn hM c hc ↑R s u) :=
      (Set.ext_iff.mp (affineEvalInput_range hn hM c hc ↑R s u) z).mpr ⟨p, hp⟩
    obtain ⟨a, ha⟩ := hmem
    have hcomp : E ∘ affineEvalInput hn hM c hc ↑R s u =
        Point.map (affineTotalMap hn hM ↑R s u) ∘ Point.map (affineAct ↑R s u) := by
      funext y
      obtain ⟨v, x, hy, hv⟩ := affinePoint_map hn hM c hc ↑R s u hK y
      exact ((hE _).2 v x hy).trans hv.symm
    have hAt : ContinuousAt (E ∘ affineEvalInput hn hM c hc ↑R s u) a := by
      rw [hcomp]
      exact ((Point.continuous_map _).comp (Point.continuous_map _)).continuousAt
    exact ha ▸ (affineEvalInput_openEmbedding hn hM c hc ↑R s u hopen).continuousAt_iff.mp hAt
  exact ⟨⟨E, hcont⟩, fun z ↦ (hE z).1, fun u x z hz ↦ (hE z).2 u x hz⟩

set_option maxHeartbeats 400000 in
/-- The ordinary glued family has a continuous section at each ordered level index.
Its value in every representing pair is the corresponding level point.
Source: G34 v1.5, §2.1 `subsec:moduli` (checked against source), and the level
compatibility in `IsLocalPullbackHom`. -/
theorem exists_complexOrderedLevelEvaluation (i : Fin (2 * g)) :
    ∃ E : C(ComplexPoint (Over.mk πM), AT),
      (∀ q, prA (E q) = q) ∧
      ∀ u : P ℂ, E (pM u) = incA u (Over.homMk (u.val.P i).1 (u.val.P i).2) := by
  classical
  have hp (q : ComplexPoint (Over.mk πM)) : ∃ u : P ℂ, pM u = q := by
    obtain ⟨u, hu⟩ := hM.pt_surjective ℂ (𝟙 _) ⟨q.left, Over.w q⟩
    exact ⟨u, Over.OverMorphism.ext (congrArg Subtype.val hu)⟩
  let E : ComplexPoint (Over.mk πM) → AT := fun q ↦
    incA (hp q).choose (Over.homMk ((hp q).choose.val.P i).1 ((hp q).choose.val.P i).2)
  have hE (u : P ℂ) : E (pM u) = incA u (Over.homMk (u.val.P i).1 (u.val.P i).2) := by
    let v := (hp (pM u)).choose
    have hv : (pt ℂ (𝟙 _) v).1 = (pt ℂ (𝟙 _) u).1 :=
      congrArg Over.Hom.left (hp (pM u)).choose_spec
    have huv : pt ℂ (𝟙 _) v = pt ℂ (𝟙 _) u := Subtype.ext hv
    obtain ⟨e, he⟩ := isLocalPullbackHom_of_iso (hM.pt_injective ℂ (𝟙 _) v u huv)
    apply Over.OverMorphism.ext
    change (incA v (Over.homMk (v.val.P i).1 (v.val.P i).2)).left = _
    rw [incA_left, incA_left]
    change (v.val.P i).1 ≫ familyMap hn hM ℂ (𝟙 _) v =
      (u.val.P i).1 ≫ familyMap hn hM ℂ (𝟙 _) u
    rw [← familyMap_of_iso hn hM v u e he hv, ← Category.assoc, he.2.2.1 i, Category.id_comp]
  refine ⟨⟨E, ?_⟩, ?_, hE⟩
  · rw [continuous_iff_continuousAt]
    intro q
    let k := M.affineOpenCover.idx q.underlying
    let R := M.affineOpenCover.X k
    let f := M.affineOpenCover.f k
    let s := f ≫ πM
    obtain ⟨u, hu⟩ := hM.pt_surjective ↑R s ⟨f, rfl⟩
    let b : Over.mk s ⟶ Over.mk πM := Over.homMk (pt ↑R s u).1 (pt ↑R s u).2
    have hb : b.left = f := congrArg Subtype.val hu
    have hf : IsOpenImmersion (M.affineOpenCover.f k) := inferInstance
    have : IsOpenImmersion b.left := hb.symm ▸ hf
    have hopen := s0_open_immersion_complex_embedding b
    obtain ⟨p, hpq⟩ := s0_open_immersion_lift_complex_point b q (by
      rw [hb]
      exact M.affineOpenCover.covers _)
    let l : Over.mk s ⟶ Over.mk ((A).total.hom ≫ πM) :=
      Over.homMk ((u.val.P i).1 ≫ familyMap hn hM ↑R s u) (by
        change ((u.val.P i).1 ≫ familyMap hn hM ↑R s u) ≫ ((A).total.hom ≫ πM) = s
        have hmap : familyMap hn hM ↑R s u ≫ ((A).total.hom ≫ πM) = u.val.f ≫ s :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ πM) (familyMap_pullback hn hM ↑R s u).w).trans
              ((Category.assoc _ _ _).trans (congrArg (u.val.f ≫ ·) (pt ↑R s u).2)))
        exact (Category.assoc _ _ _).trans ((congrArg ((u.val.P i).1 ≫ ·) hmap).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ s) (u.val.P i).2).trans (Category.id_comp _)))))
    have hcomp : E ∘ Point.map b = Point.map l := by
      funext a
      let φ : ↑R →+* ℂ := (Spec.preimage a.left).hom
      have hφ : Spec.map (CommRingCat.ofHom φ) = a.left := by
        rw [CommRingCat.ofHom_hom, Spec.map_preimage]
      have hφs : Spec.map (CommRingCat.ofHom φ) ≫ s = 𝟙 CSpec :=
        (congrArg (· ≫ s) hφ).trans (Over.w a)
      obtain ⟨X, hX⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ u.val
      let v : P ℂ := ⟨X, stableQ ↑R ℂ φ u.val X hX u.prop⟩
      obtain ⟨e, he⟩ := isLocalPullbackHom_of_isPullback hX
      have hv := hM.pt_pullback ↑R ℂ φ s (𝟙 _) hφs u v hX
      have ha : Point.map b a = pM v :=
        Over.OverMorphism.ext ((congrArg (· ≫ (pt ↑R s u).1) hφ.symm).trans hv.symm)
      change E (Point.map b a) = Point.map l a
      rw [ha, hE v]
      apply Over.OverMorphism.ext
      rw [incA_left]
      change (v.val.P i).1 ≫ familyMap hn hM ℂ (𝟙 _) v =
        a.left ≫ (u.val.P i).1 ≫ familyMap hn hM ↑R s u
      rw [← familyMap_comp hn hM ↑R ℂ s (𝟙 _) φ u v e he hv, ← Category.assoc,
        he.2.2.1 i, hφ, Category.assoc]
    have hc : ContinuousAt (E ∘ Point.map b) p := by
      rw [hcomp]
      exact (Point.continuous_map l).continuousAt
    exact hpq ▸ hopen.continuousAt_iff.mp hc
  · intro q
    obtain ⟨u, rfl⟩ := hp q
    change prA (E (pM u)) = pM u
    rw [hE u, incA_base]

end

#print axioms WeilEvalDomain
#print axioms RealizesWeilGenerator
#print axioms exists_complexWeilGeneratorEvaluation
#print axioms exists_complexOrderedLevelEvaluation
#print axioms pointMap_generator_mul
#print axioms eq_weilPoint_of_generatorEvaluation
#print axioms eq_weilPoint_of_generatorEvaluation_degreeOne

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliHCont
