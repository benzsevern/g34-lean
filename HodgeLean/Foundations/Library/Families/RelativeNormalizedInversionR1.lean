module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationFixedTorsionDefs
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Foundations.Library.AlgebraicGeometry.RelativeGroupLawKernel
import HodgeLean.Foundations.Library.AlgebraicGeometry.RelativeGroupLawKernelFiniteEtale
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.BaseScalarActions
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismSteps
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionLineEndomorphisms
import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected

/-! # Normalized inversion on the relative two-torsion -/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.RelativeGroupLawKernel
open HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion (fixedLineAction)
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR1

private theorem finiteEtale_comp_iso {X Y S : Scheme.{0}} (e : X ≅ Y) (f : Y ⟶ S)
    (hf : IsFinite f ∧ Etale f) : IsFinite (e.hom ≫ f) ∧ Etale (e.hom ≫ f) := by
  letI : IsIso e.hom := e.isIso_hom
  letI : IsFinite e.hom := inferInstance
  letI : Etale e.hom := inferInstance
  letI : IsFinite f := hf.1
  letI : Etale f := hf.2
  exact ⟨inferInstance, inferInstance⟩

section Geometry

variable {S : Scheme.{0}} {X : Over S} [GrpObj X]

private abbrev fixed (X : Over S) [GrpObj X] := equalizer ι[X] (𝟙 X)

private abbrev fixedι (X : Over S) [GrpObj X] : fixed X ⟶ X := equalizer.ι ι[X] (𝟙 X)

private theorem fixedι_comp_inv : (fixedι X).left ≫ ι[X].left = (fixedι X).left := by
  have h := congrArg (fun k : fixed X ⟶ X ↦ k.left) (equalizer.condition ι[X] (𝟙 X))
  simpa only [Over.comp_left, Category.comp_id, Over.id_left] using h

private def fixedLift {W : Scheme.{0}} (x : W ⟶ X.left) (hx : x ≫ ι[X].left = x) :
    Over.mk (x ≫ X.hom) ⟶ fixed X := by
  let f : Over.mk (x ≫ X.hom) ⟶ X := Over.homMk x rfl
  apply equalizer.lift f
  apply Over.OverMorphism.ext
  simpa only [f, Over.comp_left, Over.homMk_left, Over.id_left, Category.comp_id] using hx

private theorem fixedLift_ι {W : Scheme.{0}} (x : W ⟶ X.left) (hx : x ≫ ι[X].left = x) :
    (fixedLift x hx).left ≫ (fixedι X).left = x := by
  simp only [fixedLift, ← Over.comp_left, equalizer.lift_ι, Over.homMk_left]

private theorem fixedLift_hom {W : Scheme.{0}} (x : W ⟶ X.left) (hx : x ≫ ι[X].left = x) :
    (fixedLift x hx).left ≫ (fixed X).hom = x ≫ X.hom :=
  Over.w (fixedLift x hx)

private theorem fixed_hom_ext {W : Scheme.{0}} {x y : W ⟶ (fixed X).left}
    (h : x ≫ (fixedι X).left = y ≫ (fixedι X).left) : x = y := by
  have hw : x ≫ (fixed X).hom = y ≫ (fixed X).hom := by
    simpa only [Category.assoc, Over.w] using congrArg (· ≫ X.hom) h
  let x' : Over.mk (y ≫ (fixed X).hom) ⟶ fixed X := Over.homMk x hw
  let y' : Over.mk (y ≫ (fixed X).hom) ⟶ fixed X := Over.homMk y rfl
  have he : x' = y' := equalizer.hom_ext (Over.OverMorphism.ext h)
  exact congrArg (fun k : Over.mk (y ≫ (fixed X).hom) ⟶ fixed X ↦ k.left) he

private theorem geometricallyConnected_of_integral {Y B : Scheme} (p : Y ⟶ B)
    [GeometricallyIntegral p] : GeometricallyConnected p := by
  refine ⟨fun K _ y W fst snd h ↦ ?_⟩
  let : IrreducibleSpace W :=
    GeometricallyIrreducible.geometrically_irreducibleSpace (f := p) y fst snd h
  infer_instance

private theorem affine_fixed_finite_etale {R : Type} [CommRing R] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (CommRingCat.of R)) [GrpObj (Over.mk p)] [IsCommMonObj (Over.mk p)]
    [IsProper p] [Smooth p] [GeometricallyIntegral p] (h2 : IsUnit (2 : R)) :
    IsFinite (fixed (Over.mk p)).hom ∧ Etale (fixed (Over.mk p)).hom := by
  let G := relativeGroupLawOfGrpObj R p
  let : GeometricallyConnected p := geometricallyConnected_of_integral p
  let hA : AbelianSchemePropertyBundle R p :=
    ⟨inferInstance, inferInstance, p.isConnected_preimage_singleton, ⟨G⟩⟩
  have hc : G.IsCommutative :=
    fun t x y ↦ relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj inferInstance t x y
  have hker := RelativeGroupLawKernelFiniteEtale.isFinite_etale_schemeKerStr G hc hA 2
    (by simpa only [Nat.cast_ofNat] using h2)
  have htors {W : Scheme.{0}} (t : W ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t p) :
      x ∈ G.torsionSubset t 2 ↔ x.1 ≫ ι[Over.mk p].left = x.1 := by
    let u : Over.mk t ⟶ Over.mk p := schemeHomOverToOverHom x
    rw [RelativeGroupLaw.mem_torsionSubset, RelativeGroupLaw.isTorsionPoint_def]
    change G.nsmul t (1 + 1) x = G.one t ↔ _
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_one_apply]
    change overHomToSchemeHomOver (u * u) = overHomToSchemeHomOver 1 ↔ _
    constructor
    · intro h
      have hu : u⁻¹ = u := inv_eq_iff_mul_eq_one.mpr (overHomToSchemeHomOver_injective h)
      exact congrArg (fun k : Over.mk t ⟶ Over.mk p ↦ k.left) hu
    · intro h
      have hu : u⁻¹ = u := Over.OverMorphism.ext h
      exact congrArg overHomToSchemeHomOver (inv_eq_iff_mul_eq_one.mp hu)
  let T := fixed (Over.mk p)
  let j := fixedι (Over.mk p)
  let x : SchemeHomOver T.hom p := ⟨j.left, Over.w j⟩
  let f := kerLift G 2 x ((htors T.hom x).2 fixedι_comp_inv)
  let ident : SchemeHomOver (G.schemeKerStr 2) (G.schemeKerStr 2) :=
    ⟨𝟙 _, Category.id_comp _⟩
  let y := toPt G 2 ident
  have hy : y.1 = kerι G 2 := Category.id_comp _
  let g := fixedLift (X := Over.mk p) y.1 ((htors (G.schemeKerStr 2) y).1 (toPt_mem G 2 ident))
  have hf : f.1 ≫ kerι G 2 = j.left := kerLift_ι G 2 _ _
  have hg : g.left ≫ j.left = kerι G 2 := (fixedLift_ι _ _).trans hy
  let e : T.left ≅ G.schemeKer 2 :=
    { hom := f.1
      inv := g.left
      hom_inv_id := fixed_hom_ext (by rw [Category.assoc, hg, hf, Category.id_comp])
      inv_hom_id := by
        let : Mono (kerι G 2) := kerι_mono G 2
        apply (cancel_mono (kerι G 2)).mp
        rw [Category.assoc, hf, hg, Category.id_comp] }
  have he : e.hom ≫ G.schemeKerStr 2 = T.hom := f.2
  exact he ▸ finiteEtale_comp_iso e (G.schemeKerStr 2) hker

private theorem fixed_baseChange {B : Scheme.{0}} (A : RelativeAbelianScheme S) (i : B ⟶ S) :
    letI : GrpObj A.total := A.group
    let A' := b1_baseChange A i
    letI : GrpObj A'.total := A'.group
    ∃ k : (fixed A'.total).left ⟶ (fixed A.total).left,
      IsPullback k (fixed A'.total).hom (fixed A.total).hom i := by
  intro A'
  letI : GrpObj A.total := A.group
  letI : GrpObj A'.total := A'.group
  let p := A.total.hom
  let r : A'.total.left ⟶ A.total.left := pullback.fst p i
  let q : A'.total.left ⟶ B := pullback.snd p i
  let j := fixedι A.total
  let j' := fixedι A'.total
  let T := fixed A.total
  let T' := fixed A'.total
  have hrq : r ≫ p = q ≫ i := pullback.condition
  have hneg : ι[A'.total].left ≫ r = r ≫ ι[A.total].left := b1_baseChange_inv_fst A i
  have hq : j'.left ≫ q = T'.hom := Over.w j'
  have hfixed (W : Scheme.{0}) (a : W ⟶ A'.total.left)
      (ha : (a ≫ r) ≫ ι[A.total].left = a ≫ r) :
      a ≫ ι[A'.total].left = a := by
    have hr : (a ≫ ι[A'.total].left) ≫ r = a ≫ r := by
      rw [Category.assoc, hneg, ← Category.assoc, ha]
    have hs : (a ≫ ι[A'.total].left) ≫ q = a ≫ q := by
      rw [Category.assoc, show ι[A'.total].left ≫ q = q from Over.w ι[A'.total]]
    exact pullback.hom_ext (f := p) (g := i) hr hs
  have hjfixed : (j'.left ≫ r) ≫ ι[A.total].left = j'.left ≫ r := by
    rw [Category.assoc, ← hneg, ← Category.assoc, fixedι_comp_inv]
  let k := fixedLift (j'.left ≫ r) hjfixed
  have hk : k.left ≫ j.left = j'.left ≫ r := fixedLift_ι _ _
  have hki : k.left ≫ T.hom = T'.hom ≫ i := by
    rw [fixedLift_hom, Category.assoc, hrq, ← Category.assoc, hq]
  refine ⟨k.left, IsPullback.of_isLimit
    (c := PullbackCone.mk k.left T'.hom hki) ?_⟩
  let a (c : PullbackCone T.hom i) : c.pt ⟶ A'.total.left :=
    pullback.lift (c.fst ≫ j.left) c.snd (by rw [Category.assoc, Over.w, c.condition])
  have ha₁ (c : PullbackCone T.hom i) : a c ≫ r = c.fst ≫ j.left := pullback.lift_fst _ _ _
  have ha₂ (c : PullbackCone T.hom i) : a c ≫ q = c.snd := pullback.lift_snd _ _ _
  let l (c : PullbackCone T.hom i) := fixedLift (a c) (hfixed _ _ (by
    rw [ha₁, Category.assoc, fixedι_comp_inv]))
  have hl (c : PullbackCone T.hom i) : (l c).left ≫ j'.left = a c := fixedLift_ι _ _
  refine PullbackCone.IsLimit.mk hki (fun c ↦ (l c).left) ?_ ?_ ?_
  · intro c
    apply fixed_hom_ext
    rw [Category.assoc, hk, ← Category.assoc, hl, ha₁]
  · intro c
    exact (fixedLift_hom _ _).trans (ha₂ c)
  · intro c m hm₁ hm₂
    apply fixed_hom_ext (X := A'.total)
    rw [hl]
    have hr : (m ≫ j'.left) ≫ r = a c ≫ r := by
      rw [ha₁, Category.assoc, ← hk, ← Category.assoc, hm₁]
    have hs : (m ≫ j'.left) ≫ q = a c ≫ q := by
      rw [ha₂, Category.assoc, hq, hm₂]
    exact pullback.hom_ext (f := p) (g := i) hr hs

private theorem fixed_finite_etale (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) :
    letI : GrpObj A.total := A.group
    IsFinite (fixed A.total).hom ∧ Etale (fixed A.total).hom := by
  letI : GrpObj A.total := A.group
  have affine {R : CommRingCat.{0}} (i : Spec R ⟶ M.left) :
      IsFinite (pullback.snd (fixed A.total).hom i) ∧
        Etale (pullback.snd (fixed A.total).hom i) := by
    let B := b1_baseChange A i
    let p := pullback.snd A.total.hom i
    letI : GrpObj (Over.mk p) := B.group
    letI : IsCommMonObj (Over.mk p) := B.commutative
    letI : Smooth p := B.smooth
    letI : IsProper p := B.proper
    letI : GeometricallyIntegral p := B.geometricallyIntegral
    have h2 : IsUnit (2 : R) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map
        (Spec.preimage (i ≫ M.hom)).hom
    have hB : IsFinite (fixed B.total).hom ∧ Etale (fixed B.total).hom :=
      affine_fixed_finite_etale p h2
    obtain ⟨_, hk⟩ := fixed_baseChange A i
    exact hk.isoPullback_inv_snd ▸ finiteEtale_comp_iso hk.isoPullback.symm (fixed B.total).hom hB
  let U := M.left.affineCover
  have h (i : U.I₀) :
      IsFinite (U.pullbackHom (fixed A.total).hom i) ∧
        Etale (U.pullbackHom (fixed A.total).hom i) :=
    affine (U.f i)
  letI : IsZariskiLocalAtTarget (@IsFinite.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  letI : IsZariskiLocalAtTarget (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Etale)
  exact ⟨IsZariskiLocalAtTarget.of_openCover (P := @IsFinite.{0}) U (fun i ↦ (h i).1),
    IsZariskiLocalAtTarget.of_openCover (P := @Etale.{0}) U (fun i ↦ (h i).2)⟩

end Geometry

section LineAction

private theorem pushforwardUnit_isIso {S X : Scheme.{0}} (p : X ⟶ S)
    [IsProper p] [Smooth p] [GeometricallyIntegral p] : IsIso (pushforwardUnit p) := by
  let : GeometricallyConnected p := geometricallyConnected_of_integral p
  apply module_isIso_of_affine_app
  intro V
  change Function.Bijective (p.app V.1)
  exact bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected p V.1

private theorem fixedLineAction_hom {Y T : Scheme} (L : Line Y) (neg : Y ⟶ Y)
    (j : T ⟶ Y) (hj : j ≫ neg = j)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module) :
    (fixedLineAction L neg j hj φ).hom =
      (pc j neg j hj L.module).inv ≫ (Scheme.Modules.pullback j).map φ.hom := by
  change ((Scheme.Modules.pullbackCongr hj).app L.module).inv ≫
      ((Scheme.Modules.pullbackComp j neg).app L.module).inv ≫
        (Scheme.Modules.pullback j).map φ.hom = _
  simp only [pc, Iso.trans_inv, Category.assoc]

private theorem normalize {Y S : Scheme.{0}} (p : Y ⟶ S) (L : Line Y) (neg : Y ⟶ Y)
    (z : S ⟶ Y) (hz : z ≫ p = 𝟙 S) (hzneg : z ≫ neg = z)
    (e : (Scheme.Modules.pullback neg).obj L.module ≅ L.module) :
    ∃ φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module,
      fixedLineAction L neg z hzneg φ = Iso.refl _ := by
  let F := Scheme.Modules.pullback z
  let c := pc z neg z hzneg L.module
  let δ := (F.mapIso e).symm ≪≫ c
  obtain ⟨a, ha, _⟩ := existsUnique_scalarActionIso (L.pullback z) δ
  have hscalar : F.mapIso (baseScalarActionIso p L a) = δ := by
    apply Iso.ext
    change F.map (baseScalarActionIso p L a).hom = δ.hom
    unfold baseScalarActionIso
    rw [scalarActionIso_pullback, sectionPullback_unitAutomorphism z p hz, ha]
    rfl
  refine ⟨e ≪≫ baseScalarActionIso p L a, ?_⟩
  apply Iso.ext
  rw [fixedLineAction_hom]
  change c.inv ≫ F.map (e.hom ≫ (baseScalarActionIso p L a).hom) = 𝟙 _
  rw [Functor.map_comp]
  change c.inv ≫ (F.mapIso e).hom ≫ (F.mapIso (baseScalarActionIso p L a)).hom = 𝟙 _
  rw [hscalar]
  simp only [δ, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

private theorem pullbackComp_identity_hom {Y T : Scheme} (j : T ⟶ Y) (M : Y.Modules) :
    (pc j (𝟙 Y) j (Category.comp_id _) M).hom =
      (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
  have h := congr_app (Scheme.Modules.pseudofunctor_left_unitality j) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.comp_id, eqToHom_app] at h
  let d := (Scheme.Modules.pullbackComp j (𝟙 Y)).inv.app M
  let a := (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackId Y).hom.app M)
  have ha : d ≫ a = eqToHom (by simp) :=
    (congrArg (fun k ↦ d ≫ k) (Category.comp_id a).symm).trans h
  apply (cancel_epi d).mp
  simpa only [pc, Iso.trans_hom, Iso.app_hom, Scheme.Modules.pullbackCongr, eqToIso.hom,
    eqToHom_app, d, Iso.inv_hom_id_app_assoc] using ha.symm

private def inversionSquare {Y : Scheme} (L : Line Y) (neg : Y ⟶ Y) (hneg : neg ≫ neg = 𝟙 Y)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module) : L.module ≅ L.module :=
  ((Scheme.Modules.pullbackId Y).app L.module).symm ≪≫
    (pc neg neg (𝟙 Y) hneg L.module).symm ≪≫ (Scheme.Modules.pullback neg).mapIso φ ≪≫ φ

private theorem pullback_inversionSquare {Y T : Scheme}
    (L : Line Y) (neg : Y ⟶ Y) (hneg : neg ≫ neg = 𝟙 Y)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module)
    (j : T ⟶ Y) (hj : j ≫ neg = j) :
    (Scheme.Modules.pullback j).map (inversionSquare L neg hneg φ).hom =
      (fixedLineAction L neg j hj φ ≪≫ fixedLineAction L neg j hj φ).hom := by
  let F := Scheme.Modules.pullback j
  let G := Scheme.Modules.pullback neg
  let c := pc j neg j hj L.module
  let c' := pc j neg j hj (G.obj L.module)
  let d := pc neg neg (𝟙 Y) hneg L.module
  let u := (Scheme.Modules.pullbackId Y).app L.module
  have hc : F.map d.hom ≫ F.map u.hom = c'.hom ≫ c.hom := by
    have h := pc_assoc j neg neg j (𝟙 Y) j hj hneg (Category.comp_id _) hj L.module
    rw [pullbackComp_identity_hom] at h
    exact h
  have hc' : F.map u.inv ≫ F.map d.inv = c.inv ≫ c'.inv := by
    have hi : F.mapIso d ≪≫ F.mapIso u = c' ≪≫ c := Iso.ext hc
    simpa only [Iso.trans_inv, Functor.mapIso_inv] using congrArg Iso.inv hi
  have hn : c'.inv ≫ F.map (G.map φ.hom) = F.map φ.hom ≫ c.inv :=
    pc_inv_naturality j neg j hj φ.hom
  simp only [Iso.trans_hom, fixedLineAction_hom]
  change F.map (u.inv ≫ d.inv ≫ G.map φ.hom ≫ φ.hom) =
    (c.inv ≫ F.map φ.hom) ≫ c.inv ≫ F.map φ.hom
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hc', reassoc_of% hn]

private theorem fixedLineAction_square {Y S T : Scheme.{0}} (p : Y ⟶ S)
    [IsIso (pushforwardUnit p)] (L : Line Y) (neg : Y ⟶ Y) (hneg : neg ≫ neg = 𝟙 Y)
    (z : S ⟶ Y) (hz : z ≫ p = 𝟙 S) (hzneg : z ≫ neg = z)
    (φ : (Scheme.Modules.pullback neg).obj L.module ≅ L.module)
    (hφ : fixedLineAction L neg z hzneg φ = Iso.refl _)
    (j : T ⟶ Y) (hj : j ≫ neg = j) :
    fixedLineAction L neg j hj φ ≪≫ fixedLineAction L neg j hj φ = Iso.refl _ := by
  have hz' : (Scheme.Modules.pullback z).map (inversionSquare L neg hneg φ).hom =
      (Scheme.Modules.pullback z).map (𝟙 L.module) := by
    rw [pullback_inversionSquare L neg hneg φ z hzneg, hφ, Iso.refl_trans]
    exact ((Scheme.Modules.pullback z).map_id L.module).symm
  have ha := section_line_end_maps_injective z p hz L L.dual L.contraction _ _ hz'
  apply Iso.ext
  rw [← pullback_inversionSquare L neg hneg φ j hj]
  change (Scheme.Modules.pullback j).map (inversionSquare L neg hneg φ).hom = 𝟙 _
  rw [ha]
  exact (Scheme.Modules.pullback j).map_id L.module

private theorem scalarActionIso_trans {T : Scheme} (M : T.Modules) (a b : unit T ≅ unit T) :
    scalarActionIso M (a ≪≫ b) = scalarActionIso M a ≪≫ scalarActionIso M b := by
  apply Iso.ext
  simp only [scalarActionIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  have h := tensorMap_comp a.hom b.hom (𝟙 M) (𝟙 M)
  rw [Category.id_comp] at h
  rw [reassoc_of% h]

private theorem involution_scalar {T : Over (Spec ↧ℂ)} (L : Line T.left)
    (e : L.module ≅ L.module) (he : e ≪≫ e = Iso.refl _) :
    ∃ a : unit T.left ≅ unit T.left, e = scalarActionIso L.module a ∧
      a ≪≫ a = Iso.refl _ ∧
      ∀ x : ComplexPoint T, (Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x) ^ 2 = 1 := by
  obtain ⟨a, ha, _⟩ := existsUnique_scalarActionIso L e
  have hRefl : scalarActionIso L.module (Iso.refl _) = Iso.refl _ := by
    apply Iso.ext
    simp only [scalarActionIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorMap_id, Category.id_comp, Iso.inv_hom_id]
  obtain ⟨_, _, huniq⟩ := existsUnique_scalarActionIso L (Iso.refl _)
  have hActionSquare : Iso.refl L.module = scalarActionIso L.module (a ≪≫ a) := by
    rw [scalarActionIso_trans, ← ha, he]
  have hsq : a ≪≫ a = Iso.refl _ :=
    (huniq (a ≪≫ a) hActionSquare).trans (huniq (Iso.refl _) hRefl.symm).symm
  refine ⟨a, ha, hsq, fun x ↦ ?_⟩
  have htop := frameScalar_trans a a ⊤
  rw [hsq, frameScalar_refl] at htop
  have hr : (frameScalar a ⊤ : Γ(T.left, ⊤)) ^ 2 = 1 := by
    simpa only [Units.val_one, Units.val_mul, pow_two] using
      (congrArg Units.val htop).symm
  rw [ComplexPoint.evaluate_top_eq_appTop, ← map_pow, ← map_pow, hr, map_one, map_one]

end LineAction

/-- Normalize the inversion lift along zero and restrict it to the relative two-torsion.
Source: Stacks Project, Lemma 36.32.6 (tag 0E0L), for rigidity.
Bhatt, *Abelian varieties* (December 2017), Prop. 1.3.19, for finite étaleness (checked against source).
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3, for normalization. -/
public theorem inversionFixedAction : relativeSymmetricLine_inversionFixedAction_target := by
  intro M A L
  letI : GrpObj A.total := A.group
  rintro ⟨e⟩
  dsimp only
  let p := A.total.hom
  let neg := ι[A.total].left
  let z := η[A.total].left
  let j := fixedι A.total
  have hz : z ≫ p = 𝟙 _ := Over.w η[A.total]
  have hzneg : z ≫ neg = z := congrArg Over.Hom.left (GrpObj.one_inv (G := A.total))
  have hneg : neg ≫ neg = 𝟙 _ := congrArg Over.Hom.left (GrpObj.inv_comp_inv A.total)
  have hj : j.left ≫ neg = j.left := fixedι_comp_inv
  letI : IsProper p := A.proper
  letI : Smooth p := A.smooth
  letI : GeometricallyIntegral p := A.geometricallyIntegral
  letI : IsIso (pushforwardUnit p) := pushforwardUnit_isIso p
  obtain ⟨hfin, het⟩ := fixed_finite_etale M A
  obtain ⟨φ, hφ⟩ := normalize p L neg z hz hzneg e
  have hsq := fixedLineAction_square p L neg hneg z hz hzneg φ hφ j.left hj
  obtain ⟨a, ha, haa, hval⟩ := involution_scalar (T := Over.mk ((fixed A.total).hom ≫ M.hom))
    (L.pullback j.left) (fixedLineAction L neg j.left hj φ) hsq
  exact ⟨hfin, het, φ, hzneg, hj, a, hφ, ha, haa, hval⟩

#print axioms inversionFixedAction

end HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR1
