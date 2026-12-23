module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperPresentingTransportDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliHContEvaluation
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityStepsProofs
import HodgeLean.Foundations.AbelianQuotient.IntegralInverse
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Separation.Connected

/-! # Proofs for presenting transport -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HodgeLean.Adapters
open HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
open scoped BigOperators

namespace HodgeLean.Foundations.Program.G34Native.G34PaperPresentingTransport

open G34PaperHmwc G34PaperLocalMarkedPeriod G34PaperModuli G34PaperModuliHCont
open G34HModFamilyBaseChange

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

private abbrev PullbackPoints {B : Type} (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) :=
  {z : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
    Point.map (G34PDBridge.totalProj M A) z.2 = q z.1}

set_option maxHeartbeats 400000 in
private def pullbackPoints_baseChange {B : Type} [TopologicalSpace B]
    {M N : Over (Spec (CommRingCat.of ℂ))} (c : N ⟶ M) (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint N) (hq : Continuous q) :
    PullbackPoints N (b1_baseChange A c.left) q ≃ₜ
      PullbackPoints M A (fun b ↦ q b ≫ c) where
  toFun z := ⟨(z.val.1, Point.map (totalFst M N c A) z.val.2),
    totalProj_totalFst M N c A z.val.2 (q z.val.1) z.property⟩
  invFun z := ⟨(z.val.1, liftPoint M N c A z.val.2 (q z.val.1) z.property),
    totalProj_liftPoint M N c A z.val.2 (q z.val.1) z.property⟩
  left_inv z := Subtype.ext (Prod.ext rfl
    (eq_liftPoint M N c A z.val.2 _ (q z.val.1)
      (totalProj_totalFst M N c A z.val.2 (q z.val.1) z.property) rfl z.property).symm)
  right_inv z := Subtype.ext (Prod.ext rfl (totalFst_liftPoint M N c A z.val.2 (q z.val.1) z.property))
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((Point.continuous_map _).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    refine ((continuous_fst.comp continuous_subtype_val).prodMk ?_).subtype_mk _
    refine (isEmbedding_pair M N c A).isInducing.continuous_iff.mpr ?_
    have h : (fun a ↦ (Point.map (totalFst M N c A) a,
        Point.map (G34PDBridge.totalProj N (b1_baseChange A c.left)) a)) ∘
        (fun z : PullbackPoints M A (fun b ↦ q b ≫ c) ↦
          liftPoint M N c A z.val.2 (q z.val.1) z.property) =
        fun z ↦ (z.val.2, q z.val.1) :=
      funext fun z ↦ Prod.ext (totalFst_liftPoint M N c A z.val.2 (q z.val.1) z.property)
        (totalProj_liftPoint M N c A z.val.2 (q z.val.1) z.property)
    rw [h]
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      (hq.comp (continuous_fst.comp continuous_subtype_val))

private theorem totalFst_presentingFibreIncl {M N X : Over (Spec (CommRingCat.of ℂ))}
    (c : N ⟶ M) (A : RelativeAbelianScheme M.left) (p : ComplexPoint N) (q : ComplexPoint M)
    (hq : q = p ≫ c) (e : (b1_complexFiber A q).total ≅ X)
    (x : ComplexPoint (b1_complexFiber (b1_baseChange A c.left) p).total) :
    Point.map (totalFst M N c A) (relTorus_fibreIncl N (b1_baseChange A c.left) p x) =
      G34PDBridge.fibreIncl M A q
        (Point.map e.inv (Point.map (pullbackClassifyingFibreIso c A q p hq e).hom x)) := by
  subst q
  rw [show relTorus_fibreIncl N (b1_baseChange A c.left) p x =
      G34PDBridge.fibreIncl N (b1_baseChange A c.left) p x from rfl, totalFst_fibreIncl]
  congr 1
  simp only [pullbackClassifyingFibreIso, Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, ← Point.map_comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem presentingFibreIso_cancel {X Y : Over (Spec (CommRingCat.of ℂ))} (e : X ≅ Y)
    (a : Y ⟶ Y) (x : ComplexPoint X) :
    Point.map e.hom (Point.map (e.hom ≫ a ≫ e.inv) x) = Point.map a (Point.map e.hom x) := by
  simp only [← Point.map_comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem pointMap_mul_of_isMonHom {X Y : Over (Spec (CommRingCat.of ℂ))}
    [GrpObj X] [GrpObj Y] (f : X ⟶ Y) [IsMonHom f] (x y : ComplexPoint X) :
    Point.map f (x * y) = Point.map f x * Point.map f y := by
  change (x * y) ≫ f = (x ≫ f) * (y ≫ f)
  exact MonObj.mul_comp x y f

set_option maxHeartbeats 400000 in
private theorem pullbackClassifyingFibreIso_inv_mul {M N X : Over (Spec (CommRingCat.of ℂ))}
    [GrpObj X] (c : N ⟶ M) (A : RelativeAbelianScheme M.left)
    (p : ComplexPoint N) (q : ComplexPoint M) (hq : q = p ≫ c)
    (e : (b1_complexFiber A q).total ≅ X)
    (he : ∀ x y : ComplexPoint X, Point.map e.inv (x * y) = Point.map e.inv x * Point.map e.inv y)
    (x y : ComplexPoint X) :
    Point.map (pullbackClassifyingFibreIso c A q p hq e).inv (x * y) =
      Point.map (pullbackClassifyingFibreIso c A q p hq e).inv x *
        Point.map (pullbackClassifyingFibreIso c A q p hq e).inv y := by
  subst q
  let B := b1_complexFiber_baseChangeIso A c p
  obtain ⟨F, hF, hfst⟩ := b1_baseChange_comp_iso A c.left p.left
  have hB : F.hom = B.inv := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact hfst.trans (pullbackLeftPullbackSndIso_hom_fst A.total.hom c.left p.left).symm
    · exact (Over.w F.hom).trans (Over.w B.inv).symm
  letI : IsMonHom F.hom := hF
  have hFinv : IsMonHom F.inv := inferInstance
  have hEq : F.inv = B.hom := congrArg Iso.inv (show F = B.symm from Iso.ext hB)
  letI : IsMonHom B.hom := hEq ▸ hFinv
  have heq : (pullbackClassifyingFibreIso c A (p ≫ c) p rfl e).inv = e.inv ≫ B.hom := by
    simp only [B, pullbackClassifyingFibreIso, Iso.trans_inv, Iso.symm_inv, eqToIso_refl,
      Iso.refl_inv, Category.id_comp, Category.comp_id]
  rw [heq, Point.map_comp_apply, he, pointMap_mul_of_isMonHom, Point.map_comp_apply, Point.map_comp_apply]

set_option maxHeartbeats 400000 in
/-- The specified inverse fibre comparison carries multiplication from the presenting pair
to the paper fibre.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli` (checked against source), and
`b1_baseChange_comp_iso`. -/
theorem paperPresenting_fibreIso_inv_mul {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) :
    letI := P.pair.1.val.L.grpObjOverMk
    ∀ a b : ComplexPoint (Over.mk P.pair.1.val.f),
      Point.map (P.fibreIso hn).inv (a * b) =
        Point.map (P.fibreIso hn).inv a * Point.map (P.fibreIso hn).inv b := by
  letI := P.pair.1.val.L.grpObjOverMk
  let c := paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over
  let u := M.pt ℂ (𝟙 _) P.pair.1
  let q : ComplexPoint (Over.mk M.πM) := Over.homMk u.1 u.2
  have hq : q = x ≫ c := by
    apply Over.OverMorphism.ext
    change u.1 = x.left ≫ ((paperModuliOpens K.ptK D.obj D.thetaType D.w).ι ≫ K.forget)
    rw [← Category.assoc, ← P.classifies]
    exact (K.forget_point ℂ (𝟙 _) P.pair).symm
  exact pullbackClassifyingFibreIso_inv_mul c (M.family hn) x q hq (M.testIso hn ℂ (𝟙 _) P.pair.1)
    (G34PaperHmwcContinuity.SupplierProofs.ordinaryTestIso_inv_map_mul hn M P.pair.1)

private def presentingFibrePoints {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) :
    letI := P.pair.1.val.L.grpObjOverMk
    ComplexPoint (Over.mk P.pair.1.val.f) ≃* ComplexPoint (paperFibre K D hn x) := by
  letI := P.pair.1.val.L.grpObjOverMk
  exact { toEquiv := (Point.isoMapHomeomorph (P.fibreIso hn).symm).toEquiv
          map_mul' := paperPresenting_fibreIso_inv_mul hn P }

private theorem presentingGenerator_mul {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) (a b : ComplexPoint (paperFibre K D hn x)) :
    Point.map (presentingGenerator hn P) (a * b) =
      Point.map (presentingGenerator hn P) a * Point.map (presentingGenerator hn P) b := by
  letI := P.pair.1.val.L.grpObjOverMk
  let aJ : Over.mk P.pair.1.val.f ⟶ Over.mk P.pair.1.val.f :=
    Over.homMk (P.pair.2.act (⟨0, 1⟩ : QuadraticAlgebra ℤ (-3) 0)) (P.pair.2.act_over ⟨0, 1⟩)
  let F := presentingFibrePoints hn P
  have h (v : ComplexPoint (paperFibre K D hn x)) :
      Point.map (presentingGenerator hn P) v = F (Point.map aJ (F.symm v)) := by
    simp only [presentingGenerator, Point.map_comp_apply] <;> rfl
  rw [h, h, h, map_mul F.symm, show Point.map aJ (F.symm a * F.symm b) =
    Point.map aJ (F.symm a) * Point.map aJ (F.symm b) from pointMap_generator_mul P.pair _ _, map_mul]

private theorem presentingLevel_pow {n : ℕ} {M : OrdinaryModel n}
    {K : WeilModel M} {D : MarkedFibres n} (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) (i : Fin (2 * 8)) : presentingLevel hn P i ^ n = 1 := by
  let A := P.pair.1.val
  letI := A.L.grpObjOverMk
  let s := 𝟙 (Spec (CommRingCat.of ℂ))
  let z : ComplexPoint (Over.mk A.f) := Over.homMk (A.P i).1 (A.P i).2
  have hz (m : ℕ) : overHomToSchemeHomOver (z ^ m) = A.L.nsmul s m (A.P i) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact A.L.overHomToSchemeHomOver_one s
    | succ k ih =>
      rw [pow_succ, A.L.overHomToSchemeHomOver_mul, ih]
      rfl
  have h : z ^ n = 1 := overHomToSchemeHomOver_injective
    ((hz n).trans ((A.P_torsion i).trans (A.L.overHomToSchemeHomOver_one s).symm))
  let F := presentingFibrePoints hn P
  change F z ^ n = 1
  rw [← map_pow F, h, map_one]

set_option maxHeartbeats 400000 in
/-- The affine universal Weil generator and the ordered level sections give continuous
evaluations on the paper family over any open. They agree pointwise with every presenting
pair through its specified fibre isomorphism.
Source: Severn, G34 v1.5, §2.1 `def:weiltype` and `subsec:moduli`,
TeX 139–141 and 149–151 (checked against source). -/
theorem exists_paperPresentingEvaluation_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) :
    ∃ (act : C(PaperOpenPoints K D hn U, PaperOpenPoints K D hn U))
      (level : Fin (2 * 8) → C(U, PaperOpenPoints K D hn U)),
      RealizesPresentations hn U act level := by
  classical
  let c : Over.mk K.πK ⟶ Over.mk M.πM := Over.homMk K.forget K.forget_over
  let j : K.paper D ⟶ Over.mk K.πK :=
    Over.homMk (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι rfl
  let f : K.paper D ⟶ Over.mk M.πM := paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over
  let A := M.family hn
  let q := fun b : U ↦ b.val ≫ f
  let E := PullbackPoints (Over.mk M.πM) A q
  let H : PaperOpenPoints K D hn U ≃ₜ E :=
    pullbackPoints_baseChange f A Subtype.val continuous_subtype_val
  obtain ⟨ev, hev, hrealizes⟩ := exists_complexWeilGeneratorEvaluation hn M.fine K.fine c K.forget_point
  let transfer : E → WeilEvalDomain hn M.fine c :=
    fun z ↦ ⟨(Point.map j z.val.1.val, z.val.2), by
      change Point.map (G34PDBridge.totalProj (Over.mk M.πM) A) z.val.2 =
        Point.map c (Point.map j z.val.1.val)
      rw [← Point.map_comp_apply]
      exact z.property⟩
  have htransfer : Continuous transfer :=
    (((Point.continuous_map j).comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let actOrd : C(E, E) :=
    ⟨fun z ↦ ⟨(z.val.1, ev (transfer z)), (hev (transfer z)).trans z.property⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (ev.continuous.comp htransfer)).subtype_mk _⟩
  have hlevel (i : Fin (2 * 8)) := exists_complexOrderedLevelEvaluation hn M.fine i
  choose evLevel hevLevel using hlevel
  let levelOrd (i : Fin (2 * 8)) : C(U, E) :=
    ⟨fun b ↦ ⟨(b, evLevel i (q b)), (hevLevel i).1 (q b)⟩,
      (continuous_id.prodMk ((evLevel i).continuous.comp
        ((Point.continuous_map f).comp continuous_subtype_val))).subtype_mk _⟩
  let Hinv : C(E, PaperOpenPoints K D hn U) := ⟨H.symm, H.symm.continuous⟩
  let Hmap : C(PaperOpenPoints K D hn U, E) := ⟨H, H.continuous⟩
  refine ⟨Hinv.comp (actOrd.comp Hmap), fun i ↦ Hinv.comp (levelOrd i), ?_⟩
  intro b P
  let u := P.pair
  let k : ComplexPoint (Over.mk K.πK) := Over.homMk (K.ptK ℂ (𝟙 _) u).1 (K.ptK ℂ (𝟙 _) u).2
  let p : ComplexPoint (Over.mk M.πM) := Over.homMk (M.pt ℂ (𝟙 _) u.1).1 (M.pt ℂ (𝟙 _) u.1).2
  let e := M.testIso hn ℂ (𝟙 _) u.1
  let eP := P.fibreIso hn
  let incl := relTorus_fibreIncl (K.paper D) (K.paperFamily D hn) b.val
  let inc := fun x ↦ G34PDBridge.fibreIncl (Over.mk M.πM) A p (Point.map e.inv x)
  let hq : p = q b := Over.OverMorphism.ext (by
    change (M.pt ℂ (𝟙 _) u.1).1 = b.val.left ≫
      ((paperModuliOpens K.ptK D.obj D.thetaType D.w).ι ≫ K.forget)
    rw [← Category.assoc, ← P.classifies]
    exact (K.forget_point ℂ (𝟙 _) u).symm)
  have hk : Point.map j b.val = k := Over.OverMorphism.ext P.classifies.symm
  have hFst (x : ComplexPoint (paperFibre K D hn b.val)) :
      Point.map (totalFst (Over.mk M.πM) (K.paper D) f A) (incl x) = inc (Point.map eP.hom x) :=
    totalFst_presentingFibreIncl f A b.val p hq e x
  let insert (x : ComplexPoint (paperFibre K D hn b.val)) : PaperOpenPoints K D hn U :=
    ⟨(b, incl x), totalProj_fibreIncl (K.paper D) (K.paperFamily D hn) b.val x⟩
  have hpaste (x : ComplexPoint (paperFibre K D hn b.val)) :
      (H (insert x)).val = (b, inc (Point.map eP.hom x)) := Prod.ext rfl (hFst x)
  constructor
  · intro z x hz
    have hz' : z = insert x := Subtype.ext hz
    have hzBase : z.val.1 = b := congrArg Prod.fst hz
    have hpFibre : (H (insert x)).val.2 = inc (Point.map eP.hom x) :=
      congrArg Prod.snd (hpaste x)
    have htransfer_z : (transfer (H z)).val = (k, inc (Point.map eP.hom x)) := by
      rw [hz']
      exact Prod.ext hk hpFibre
    have ha : actOrd (H z) = H (insert (Point.map (presentingGenerator hn P) x)) := by
      apply Subtype.ext
      rw [hpaste]
      refine Prod.ext hzBase ?_
      change ev (transfer (H z)) = inc (Point.map eP.hom (Point.map (presentingGenerator hn P) x))
      refine (hrealizes u (Point.map eP.hom x) _ htransfer_z).trans (congrArg inc ?_)
      symm
      apply presentingFibreIso_cancel
    change (H.symm (actOrd (H z))).val = _
    rw [ha, H.symm_apply_apply]
  · intro i
    let l : ComplexPoint (Over.mk u.1.val.f) := Over.homMk (u.1.val.P i).1 (u.1.val.P i).2
    have hpl : Point.map eP.hom (presentingLevel hn P i) = l := by
      change Point.map eP.hom (Point.map eP.inv l) = l
      rw [← Point.map_comp_apply, Iso.inv_hom_id, Point.map_id]
    have hl : levelOrd i b = H (insert (presentingLevel hn P i)) := by
      apply Subtype.ext
      rw [hpaste, hpl]
      refine Prod.ext rfl ?_
      change evLevel i (q b) = inc l
      rw [← hq]
      exact (hevLevel i).2 u.1
    change (H.symm (levelOrd i b)).val = _
    rw [hl, H.symm_apply_apply]

private theorem torsion_dense (X : Over (Spec (CommRingCat.of ℂ))) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    Dense {x : ComplexPoint X | ∃ m : ℕ, 0 < m ∧ x ^ m = 1} := by
  classical
  let d := Fin (2 * TopologicalSpace.dim X.left)
  let e := complexPointUniformization X (TopologicalSpace.dim X.left)
  let f : ℚ → UnitAddCircle := fun r ↦ ((r : ℝ) : UnitAddCircle)
  have hreal : DenseRange (fun r : ℝ ↦ (r : UnitAddCircle)) :=
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))).denseRange
  have hf : DenseRange f := hreal.comp Rat.denseRange_cast (AddCircle.continuous_mk' (1 : ℝ))
  let g : (d → ℚ) → ComplexPoint X := fun r ↦ Additive.toMul (e.symm (Pi.map (fun _ ↦ f) r))
  have hg : DenseRange g :=
    (e.toHomeomorph.symm.surjective.denseRange.comp
      (DenseRange.piMap (fun _ : d ↦ hf)) e.toHomeomorph.symm.continuous)
  refine Dense.mono ?_ hg
  rintro x ⟨r, rfl⟩
  let m := ∏ i : d, (r i).den
  have hm : 0 < m := Finset.prod_pos (fun i _ ↦ Rat.den_pos (r i))
  refine ⟨m, hm, ?_⟩
  apply Additive.ofMul.injective
  apply e.injective
  change e (m • e.symm (Pi.map (fun _ ↦ f) r)) = e 0
  rw [map_nsmul, e.apply_symm_apply, map_zero]
  funext i
  have hr : (r i).den • f (r i) = 0 := by
    change (r i).den • ((↑(r i) : ℝ) : UnitAddCircle) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨(r i).num, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, Rat.cast_def]
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (Rat.den_pos (r i)).ne'
    field_simp
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : d ↦ (r j).den) (Finset.mem_univ i)
  change m • f (r i) = 0
  rw [show m = (r i).den * k from hk, mul_comm (r i).den k, mul_smul, hr, smul_zero]

private theorem eq_of_continuous_of_finite_range {U T : Type*} [TopologicalSpace U]
    [PreconnectedSpace U] [TopologicalSpace T] [T1Space T] {s : Set T} (hs : s.Finite)
    {f : U → T} (hf : Continuous f) (hmem : ∀ x, f x ∈ s) (x y : U) : f x = f y := by
  let f' : U → s := fun z ↦ ⟨f z, hmem z⟩
  letI : Finite s := hs.to_subtype
  have hr := isPreconnected_range (hf.subtype_mk hmem : Continuous f')
  exact congrArg Subtype.val (hr.subsingleton (Set.mem_range_self x) (Set.mem_range_self y))

set_option maxHeartbeats 400000 in
/-- The normalized multiplicative product carries the presenting generator and each ordered
level point from the seed to the given presentation at the target.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli` (TeX 149–151) for the universal family
and §3.2 `lem:constancy` (TeX 209–214) for flatness on a Hurwitz component
(checked against source). This Lean comparison concerns the retained-order fine
component selected by the marked origin and carries each indexed level point. -/
theorem paperPresenting_transport_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) [PreconnectedSpace U]
    (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hbase : ∀ x, product.fibre y x = x)
    (hmul : ∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z)
    (act : C(PaperOpenPoints K D hn U, PaperOpenPoints K D hn U))
    (level : Fin (2 * 8) → C(U, PaperOpenPoints K D hn U))
    (hrealizes : RealizesPresentations hn U act level)
    (b : U) (P : PaperFibrePresentation K D b.val) :
    (∀ x, Point.map (presentingGenerator hn P) (product.fibre b x) =
      product.fibre b (Point.map (presentingGenerator hn seed.presentation) x)) ∧
    ∀ i, presentingLevel hn P i = product.fibre b (presentingLevel hn seed.presentation i) := by
  classical
  let X := paperFibre K D hn y.val
  letI : IsProjective X.hom := seed.projective
  letI : T2Space (ComplexPoint X) := HodgeLean.Foundations.Analytic.f4_t2Space X
  let τ (a : U) : ComplexPoint X ≃* ComplexPoint (paperFibre K D hn a.val) :=
    { toEquiv := (product.fibre a).toEquiv, map_mul' := hmul a }
  let G (a : U) (x : ComplexPoint X) :=
    (product.product.symm (act (product.product (a, x)))).2
  let L (i : Fin (2 * 8)) (a : U) := (product.product.symm (level i a)).2
  have hG₁ (a : U) (Q : PaperFibrePresentation K D a.val) (x : ComplexPoint X) :
      G a x = (τ a).symm (Point.map (presentingGenerator hn Q) (τ a x)) := by
    have h := (hrealizes a Q).1 (product.product (a, x)) (τ a x) (product.on_fibre a x)
    let v := (τ a).symm (Point.map (presentingGenerator hn Q) (τ a x))
    have he : act (product.product (a, x)) = product.product (a, v) := by
      apply Subtype.ext
      exact h.trans ((product.on_fibre a v).trans
        (congrArg (fun z ↦ (a, relTorus_fibreIncl (K.paper D) (K.paperFamily D hn) a.val z))
          ((τ a).apply_symm_apply _))).symm
    change (product.product.symm (act (product.product (a, x)))).2 = v
    rw [he, Homeomorph.symm_apply_apply]
  have hL₁ (a : U) (Q : PaperFibrePresentation K D a.val) (i : Fin (2 * 8)) :
      L i a = (τ a).symm (presentingLevel hn Q i) := by
    let v := (τ a).symm (presentingLevel hn Q i)
    have he : level i a = product.product (a, v) := by
      apply Subtype.ext
      exact ((hrealizes a Q).2 i).trans ((product.on_fibre a v).trans
        (congrArg (fun z ↦ (a, relTorus_fibreIncl (K.paper D) (K.paperFamily D hn) a.val z))
          ((τ a).apply_symm_apply _))).symm
    change (product.product.symm (level i a)).2 = v
    rw [he, Homeomorph.symm_apply_apply]
  have hQ (a : U) : Nonempty (PaperFibrePresentation K D a.val) := by
    let q := a.val.left ≫ (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι
    have hq : q ≫ K.πK = 𝟙 _ := (Category.assoc _ _ _).trans (Over.w a.val)
    obtain ⟨u, hu⟩ := K.fine.pt_surjective ℂ (𝟙 _) ⟨q, hq⟩
    exact ⟨⟨u, congrArg Subtype.val hu⟩⟩
  have hGx (x : ComplexPoint X) : Continuous (fun a ↦ G a x) :=
    continuous_snd.comp (product.product.symm.continuous.comp
      (act.continuous.comp (product.product.continuous.comp (continuous_id.prodMk continuous_const))))
  have hGa (a : U) : Continuous (G a) :=
    continuous_snd.comp (product.product.symm.continuous.comp
      (act.continuous.comp (product.product.continuous.comp (continuous_const.prodMk continuous_id))))
  have hL (i : Fin (2 * 8)) : Continuous (L i) :=
    continuous_snd.comp (product.product.symm.continuous.comp (level i).continuous)
  have hτ (z : ComplexPoint X) : (τ y).symm z = z := by
    apply (τ y).injective
    exact ((τ y).apply_symm_apply z).trans (hbase z).symm
  have hGconst (x : ComplexPoint X) : G b x = G y x := by
    have hden := torsion_dense X
    have hx : x ∈ closure {z : ComplexPoint X | ∃ m : ℕ, 0 < m ∧ z ^ m = 1} := hden x
    refine closure_minimal ?_ (isClosed_eq (hGa b) (hGa y)) hx
    rintro z ⟨m, hm, hz⟩
    refine eq_of_continuous_of_finite_range (AbelianQuotient.abq_finite_pow_kernel X m hm) (hGx z) ?_ b y
    intro a
    obtain ⟨Q⟩ := hQ a
    let generator : ComplexPoint (paperFibre K D hn a.val) →* ComplexPoint (paperFibre K D hn a.val) :=
      MonoidHom.mk' (Point.map (presentingGenerator hn Q)) (presentingGenerator_mul hn Q)
    change G a z ^ m = 1
    rw [hG₁ a Q z, ← map_pow (τ a).symm]
    change (τ a).symm (generator (τ a z) ^ m) = 1
    rw [← map_pow generator, ← map_pow (τ a), hz, map_one, map_one, map_one]
  constructor
  · intro x
    have h := hGconst x
    rw [hG₁ b P, hG₁ y seed.presentation, show τ y x = x from hbase x, hτ] at h
    exact ((τ b).apply_symm_apply _).symm.trans (congrArg (τ b) h)
  · intro i
    have h := eq_of_continuous_of_finite_range
      (AbelianQuotient.abq_finite_pow_kernel X n (by omega)) (hL i) (fun a ↦ by
        obtain ⟨Q⟩ := hQ a
        change L i a ^ n = 1
        rw [hL₁ a Q, ← map_pow (τ a).symm, presentingLevel_pow hn Q i, map_one]) b y
    rw [hL₁ b P, hL₁ y seed.presentation, hτ] at h
    exact ((τ b).apply_symm_apply _).symm.trans (congrArg (τ b) h)

#print axioms exists_paperPresentingEvaluation_aux
#print axioms paperPresenting_fibreIso_inv_mul
#print axioms paperPresenting_transport_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperPresentingTransport
