module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriodDefs
import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyGroupComparison
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI
import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyBaseChange
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso

/-! # Inversion on the actual paper-family fibres -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory TopologicalSpace HodgeLean.Papers
open GoodReductionJacobian NeronModelInfra HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod
open G34PaperHmwcContinuity BoundaryPeriodTorus HodgeLean.Foundations

local notation "F" => boundary_g34_universalFamily

private theorem inversion_comp_of_relative_mul {S T : Scheme.{0}}
    {X : Over S} {Y : Over T} [GrpObj X] [GrpObj Y]
    (g : S ⟶ T) (f : X.left ⟶ Y.left) (h : X.hom ≫ g = f ≫ Y.hom)
    (hmul : μ[X].left ≫ f =
      pullback.map X.hom X.hom Y.hom Y.hom f f g h h ≫ μ[Y].left) :
    ι[X].left ≫ f = f ≫ ι[Y].left := by
  let push (p : X ⟶ X) : Over.mk (X.hom ≫ g) ⟶ Y :=
    Over.homMk (p.left ≫ f) (by rw [Category.assoc, ← h, Over.w_assoc] <;> rfl)
  let pushMul : (X ⟶ X) →ₙ* (Over.mk (X.hom ≫ g) ⟶ Y) :=
    { toFun := push
      map_mul' := fun x y ↦ by
        apply Over.OverMorphism.ext
        simp only [push, Hom.mul_def, Over.homMk_left, Over.comp_left, Over.lift_left,
          Category.assoc, hmul]
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc] }
  have hInv := congrArg Over.Hom.left (map_inv pushMul (𝟙 X))
  change ((𝟙 X)⁻¹ : X ⟶ X).left ≫ f =
    (Over.Hom.left (𝟙 X) ≫ f) ≫ ι[Y].left at hInv
  simpa only [Hom.inv_def, Over.comp_left, Over.id_left, Category.id_comp] using hInv

private theorem comp_commutes_with_endomorphisms {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {i : X ⟶ X} {j : Y ⟶ Y} {k : Z ⟶ Z}
    (hf : i ≫ f = f ≫ j) (hg : j ≫ g = g ≫ k) :
    i ≫ (f ≫ g) = (f ≫ g) ≫ k := by
  rw [← Category.assoc i f g, hf, Category.assoc f j g, hg, ← Category.assoc f g k]

private theorem projected_inversion {C : Type*} [Category C] {X Y Z : C}
    {e : X ⟶ Y} {p : Y ⟶ Z} {g : X ⟶ Z} {i : X ⟶ X} {j : Y ⟶ Y} {k : Z ⟶ Z}
    (hp : e ≫ p = g) (hg : i ≫ g = g ≫ k) (hj : j ≫ p = p ≫ k) :
    (i ≫ e) ≫ p = (e ≫ j) ≫ p := by
  rw [Category.assoc i e p, hp, Category.assoc e j p, hj, ← Category.assoc e p k, hp]
  exact hg

set_option maxHeartbeats 400000 in
private theorem ordinaryTestIso_inversion {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (X : PolarisedAbelianScheme.Satisfying 8 (G34PaperModuliA2W.g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally G34PaperModuliA2W.g34Delta) ℂ) :
    let q := (M.pt ℂ (𝟙 _) X).1
    let A := b1_baseChange (M.family hn) q
    let e := M.testIso hn ℂ (𝟙 _) X
    ι[A.total].left ≫ e.hom.left = e.hom.left ≫ Polarisation.negMor X.val.f X.val.L := by
  let q := (M.pt ℂ (𝟙 _) X).1
  let A := M.family hn
  let e := M.testIso hn ℂ (𝟙 _) X
  let p := pullback.fst A.total.hom q
  let o : Spec (CommRingCat.of ℂ) := (default : PrimeSpectrum ℂ)
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (q o)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec q U (by
    rintro _ ⟨z, rfl⟩
    exact (Subsingleton.elim o z) ▸ hU)
  let hQ := G34HModForgetFrameCarrier.thetaTypeLocally_stable
    (N := G34PaperModuliA2W.g34N) (n := n) G34PaperModuliA2W.g34Delta
  let hn' : IsUnit ((n : ℕ) : ℂ) := G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn
  let D := affineLocalAbelianData hn hQ hn' M.fine
  let j := colimit.ι D.glue.functor U
  let σ := Spec.map (CommRingCat.ofHom ψ)
  let u := (piece M.fine U).val
  let Y : Over (↑U.1 : Scheme.{0}) := Over.mk (u.f ≫ U.2.isoSpec.inv)
  letI : GrpObj Y := transportGrpObj u.L U.2.isoSpec
  have hs := (M.fine.gluedFamily_fibreIso_spec hn hQ hn' ℂ (𝟙 _) X).1
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨f, hf, hproj⟩ := hs ℂ (RingHom.id ℂ) U ψ
    (by simpa only [hid, Category.id_comp] using hψ) X.val
    ((PolarisedAbelianScheme.IsPullback.congr_and_id (S' := ℂ)).2 X.val) (𝟙 X.val.A)
    ((isLocalPullbackHom_id X.val).congr_base hid.symm)
  have hpExact :
      (M.fine.gluedFamily_fibreIso hn hQ hn' ℂ (𝟙 _) X).inv.left ≫
        pullback.fst (M.fine.gluedFamily hn hQ hn').total.hom (M.pt ℂ (𝟙 _) X).1 =
      f ≫ colimit.ι (gluingData hn hQ hn' M.fine).functor U := by
    simpa only [Category.id_comp] using hproj
  have hp : e.inv.left ≫ p = f ≫ j := hpExact
  let E := Iso.refl (Spec (CommRingCat.of ℂ))
  let V := Over.mk (X.val.f ≫ E.inv)
  letI : GrpObj V := transportGrpObj X.val.L E
  have hfSq : IsPullback f X.val.f u.f σ := by
    obtain ⟨h, _, _, _⟩ := hf
    exact h
  have hbase : V.hom ≫ (σ ≫ U.2.isoSpec.inv) = f ≫ Y.hom := by
    change (X.val.f ≫ E.inv) ≫ (σ ≫ U.2.isoSpec.inv) = f ≫ u.f ≫ U.2.isoSpec.inv
    simp only [E, Iso.refl_inv, Category.comp_id, ← Category.assoc, hfSq.w]
  have hfInv : ι[V].left ≫ f = f ≫ ι[Y].left :=
    inversion_comp_of_relative_mul (X := V) (Y := Y) _ f hbase
      (transport_mul_transition E U.2.isoSpec hf hbase)
  have hjInv : ι[Y].left ≫ j = j ≫ ι[A.total].left :=
    inversion_comp_of_relative_mul (X := Y) (Y := A.total) U.1.ι j
      (D.glue.isPullback_natTrans_ι_toBase U).w
      (M.fine.gluedFamily_mul_on_affinePiece hn hQ hn' U)
  have hneg : ι[V].left = Polarisation.negMor X.val.f X.val.L := rfl
  have hInv : Polarisation.negMor X.val.f X.val.L ≫ e.inv.left =
      e.inv.left ≫ ι[(b1_baseChange A q).total].left := by
    let i := ι[(b1_baseChange A q).total].left
    let p' := pullback.snd A.total.hom q
    let neg := Polarisation.negMor X.val.f X.val.L
    apply pullback.hom_ext
    · change (neg ≫ e.inv.left) ≫ p = (e.inv.left ≫ i) ≫ p
      have hiFst : i ≫ p = p ≫ ι[A.total].left := b1_baseChange_inv_fst A q
      have hleft : neg ≫ (f ≫ j) = (f ≫ j) ≫ ι[A.total].left :=
        comp_commutes_with_endomorphisms (f := f) (g := j) hfInv hjInv
      exact projected_inversion (e := e.inv.left) (p := p) hp hleft hiFst
    · change (neg ≫ e.inv.left) ≫ p' = (e.inv.left ≫ i) ≫ p'
      have heSnd : e.inv.left ≫ p' = X.val.f := Over.w e.inv
      have hiSnd : i ≫ p' = p' := Over.w ι[(b1_baseChange A q).total]
      calc
        _ = neg ≫ (e.inv.left ≫ p') := Category.assoc _ _ _
        _ = neg ≫ X.val.f := congrArg (neg ≫ ·) heSnd
        _ = X.val.f := (X.val.L.inv X.val.f (Polarisation.idPt X.val.f)).2
        _ = e.inv.left ≫ p' := heSnd.symm
        _ = e.inv.left ≫ (i ≫ p') := congrArg (e.inv.left ≫ ·) hiSnd.symm
        _ = _ := (Category.assoc _ _ _).symm
  apply (cancel_mono e.inv.left).mp
  rw [Category.assoc, ← Over.comp_left, e.hom_inv_id, Over.id_left, Category.comp_id,
    Category.assoc, hInv, ← Category.assoc, ← Over.comp_left, e.hom_inv_id,
    Over.id_left, Category.id_comp]

private theorem pullbackClassifyingFibreIso_inversion
    {M M' X : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (c : M' ⟶ M) (q : ComplexPoint M) (x : ComplexPoint M') (hq : q = x ≫ c)
    (e : (b1_complexFiber A q).total ≅ X) (i : X.left ⟶ X.left)
    (hi : ι[(b1_complexFiber A q).total].left ≫ e.hom.left = e.hom.left ≫ i) :
    let Y := (b1_complexFiber (b1_baseChange A c.left) x).total
    let k := pullbackClassifyingFibreIso c A q x hq e
    ι[Y].left ≫ k.hom.left = k.hom.left ≫ i := by
  subst q
  let d := b1_complexFiber_baseChangeIso A c x
  have h := b1_complexFiber_baseChangeIso_inv_comm A c x
  have hd : ι[(b1_complexFiber (b1_baseChange A c.left) x).total] ≫ d.inv =
      d.inv ≫ ι[(b1_complexFiber A (x ≫ c)).total] := by
    apply (cancel_mono d.hom).mp
    rw [Category.assoc, d.inv_hom_id, Category.comp_id, Category.assoc, h,
      d.inv_hom_id_assoc]
  have hdLeft := congrArg Over.Hom.left hd
  change ι[(b1_complexFiber (b1_baseChange A c.left) x).total].left ≫
      (d.inv.left ≫ (𝟙 _ ≫ e.hom.left)) =
    (d.inv.left ≫ (𝟙 _ ≫ e.hom.left)) ≫ i
  simp only [Over.comp_left] at hdLeft
  simp only [Category.id_comp, ← Category.assoc]
  rw [hdLeft, Category.assoc d.inv.left, hi, ← Category.assoc]

/-- The canonical glued-family comparison followed by pullback to the actual paper fibre
intertwines the chosen group inversion with the inversion of the presenting Weil pair.
Source: Severn, G34 v1.5, Definition 2.1 `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and
149–151 (checked against source), and `gluedFamily_fibreIso_spec`. -/
theorem paperFibrePresentation_gluedFamily_inversion_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x) :
    ι[paperFibre K D hn x].left ≫ (P.fibreIso hn).hom.left =
      (P.fibreIso hn).hom.left ≫ Polarisation.negMor P.pair.1.val.f P.pair.1.val.L := by
  let c := paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over
  let u := M.pt ℂ (𝟙 _) P.pair.1
  let q : ComplexPoint (Over.mk M.πM) := Over.homMk u.1 u.2
  have hq : q = x ≫ c := by
    apply Over.OverMorphism.ext
    change u.1 = x.left ≫ ((paperModuliOpens K.ptK D.obj D.thetaType D.w).ι ≫ K.forget)
    rw [← Category.assoc, ← P.classifies]
    exact (K.forget_point ℂ (𝟙 _) P.pair).symm
  let e : (b1_complexFiber (S := Over.mk M.πM) (M.family hn) q).total ≅
      Over.mk P.pair.1.val.f := M.testIso hn ℂ (𝟙 _) P.pair.1
  exact pullbackClassifyingFibreIso_inversion (M := Over.mk M.πM) (M' := K.paper D)
    (X := Over.mk P.pair.1.val.f) (M.family hn) c q x hq e
    (Polarisation.negMor P.pair.1.val.f P.pair.1.val.L)
    (ordinaryTestIso_inversion hn M P.pair.1)

#print axioms paperFibrePresentation_gluedFamily_inversion_aux

set_option maxHeartbeats 400000 in
private theorem markedObjectIso_inversion {n : ℕ} (D : MarkedFibres n) (m : wtr_Domain 4) :
    let X := (F).univ m
    letI : GrpObj X.X := X.grp
    Polarisation.negMor (D.obj m).f (D.obj m).L ≫ (D.objIso m).hom.left =
      (D.objIso m).hom.left ≫ ι[X.X].left := by
  let X := (F).univ m
  let u := D.obj m
  let e := D.objIso m
  letI : GrpObj (Over.mk u.f) := u.L.grpObjOverMk
  letI : GrpObj X.X := X.grp
  letI : IsIntegral X.X.left := X.integral
  letI : Smooth X.X.hom := X.smooth
  letI : IsProjective X.X.hom := X.projective
  let e' := (Over.forget (Spec ↧ℂ)).mapIso e
  letI : IsIso e.hom.left := e'.isIso_hom
  letI : IsIso e.inv.left := e'.isIso_inv
  letI : IsIntegral (Over.mk u.f).left := IsIntegral.of_isIso e.inv.left
  letI : Smooth (Over.mk u.f).hom := by rw [← Over.w e.hom]; infer_instance
  letI : IsProjective (Over.mk u.f).hom := by
    rw [← Over.w e.hom]
    exact s2_projective_precomp_iso e.hom.left X.X.hom
  have hz : graphPeriodPoint m 0 0 = (1 : ComplexPoint X.X) := by
    rw [graphPeriodPoint_eq_abelianLatticeLoop]
    change Additive.toMul (oneParameterSubgroup X.X (dim X.X.left) _ 0) = Additive.toMul 0
    exact congrArg Additive.toMul (map_zero _)
  have hzero : Point.map e.hom (1 : ComplexPoint (Over.mk u.f)) = 1 := by
    apply Over.OverMorphism.ext
    have hone := congrArg Subtype.val (u.L.overHomToSchemeHomOver_one (𝟙 (Spec ↧ℂ)))
    change (1 : ComplexPoint (Over.mk u.f)).left = (u.L.one (𝟙 (Spec ↧ℂ))).1 at hone
    change (1 : ComplexPoint (Over.mk u.f)).left ≫ e.hom.left = _
    rw [hone]
    have hz' := congrArg Over.Hom.left hz
    simp only [graphPeriodPoint, Complex.ofReal_zero, zero_smul] at hz'
    exact (D.zero m).trans hz'
  letI : IsMonHom e.hom := G34PaperModuliU4cPointed.isMonHom_of_pointed e.hom hzero
  exact congrArg Over.Hom.left (GrpObj.inv_hom e.hom)

set_option maxHeartbeats 400000 in
/-- The paper fibre comparison carries inversion to the graph fibre at the same marked point.
Source: Severn, G34 v1.5, §2.1 and §6, TeX 149–151 and 369–371 (checked against source). -/
theorem paperFamily_paperIso_inv_comm {n : ℕ} {M : OrdinaryModel n}
    (hn : 3 ≤ n) (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    (m : wtr_Domain 4) :
    let X := ((F).univ m).X
    let Y := paperFibre K D hn (K.paperPoint D hc m)
    letI : GrpObj X := ((F).univ m).grp
    let e := K.paperIso D hn hc m
    ι[Y] ≫ e.hom = e.hom ≫ ι[X] := by
  let c := paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over
  let q := G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m
  let x := K.paperPoint D hc m
  let X := (F).univ m
  letI : GrpObj X.X := X.grp
  have hq : q = x ≫ c :=
    congrFun (paperClassifyingMap_eq_comp_paperForget (pt := M.pt) K.ptK K.forget K.forget_over
      K.forget_point D.obj D.thetaType D.w
      (weilClassifyingMap_mem_component K.ptK D.obj D.thetaType D.w hc)) m
  let t := M.testIso hn ℂ (𝟙 _) (objPair D.obj D.thetaType D.w m).1
  let neg := Polarisation.negMor (D.obj m).f (D.obj m).L
  have ht : ι[(b1_complexFiber (M.family hn) q).total].left ≫ t.hom.left =
      t.hom.left ≫ neg := ordinaryTestIso_inversion hn M (objPair D.obj D.thetaType D.w m).1
  have hm : neg ≫ (D.objIso m).hom.left = (D.objIso m).hom.left ≫ ι[X.X].left :=
    markedObjectIso_inversion D m
  have he : ι[(b1_complexFiber (M.family hn) q).total].left ≫ (D.ordinaryIso M hn m).hom.left =
      (D.ordinaryIso M hn m).hom.left ≫ ι[X.X].left := by
    change ι[(b1_complexFiber (M.family hn) q).total].left ≫
        (t.hom.left ≫ (D.objIso m).hom.left) =
      (t.hom.left ≫ (D.objIso m).hom.left) ≫ ι[X.X].left
    exact comp_commutes_with_endomorphisms (f := t.hom.left) (g := (D.objIso m).hom.left) ht hm
  have h := pullbackClassifyingFibreIso_inversion (M := Over.mk M.πM) (M' := K.paper D)
    (X := X.X) (M.family hn) c q x hq (D.ordinaryIso M hn m) ι[X.X].left he
  exact Over.OverMorphism.ext h

#print axioms paperFamily_paperIso_inv_comm

end HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison
