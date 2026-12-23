module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_locIsoOnBase_iff_nonempty_iso_of_field

/-! # Affine classification of the framed continuity family -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open TopologicalSpace GoodReductionJacobian NeronModelInfra
open HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families SatisfyingUniversalFamily

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.ClassifiedAffineFamilyProofs

open G34PaperHmwc G34PaperModuliA2W G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)

private theorem lift_affine_open (D : Over CSpec) (V : D.left.affineOpens)
    (p : B → ComplexPoint D) (hp : Continuous p) (m : B) (hm : (p m).underlying ∈ V.1) :
    ∃ (U : Opens B) (_ : m ∈ U)
      (q : C(U, ComplexPoint (Over.mk (V.2.fromSpec ≫ D.hom)))),
      ∀ w, (q w).left ≫ V.2.fromSpec = (p w.val).left := by
  let A : Set (ComplexPoint D) := Point.overOpen V.1
  let U : Opens B := ⟨p ⁻¹' A, (Point.isOpen_overOpen V.1).preimage hp⟩
  let toOpen : C(U, A) :=
    ⟨fun w ↦ ⟨p w.val, w.property⟩,
      (hp.comp continuous_subtype_val).subtype_mk (fun w ↦ w.property)⟩
  have hIso : V.2.isoSpec.hom ≫ V.2.fromSpec = V.1.ι :=
    (congrArg (V.2.isoSpec.hom ≫ ·) V.2.isoSpec_inv_ι.symm).trans (Iso.hom_inv_id_assoc _ _)
  let e : openScheme D V.1 ⟶ Over.mk (V.2.fromSpec ≫ D.hom) :=
    Over.homMk V.2.isoSpec.hom
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.hom) hIso))
  let q : C(U, ComplexPoint (Over.mk (V.2.fromSpec ≫ D.hom))) :=
    ⟨fun w ↦ Point.map e ((openHomeomorph D V.1).symm (toOpen w)),
      (Point.continuous_map e).comp ((openHomeomorph D V.1).symm.continuous.comp toOpen.continuous)⟩
  refine ⟨U, hm, q, fun w ↦ ?_⟩
  change (liftToOpen D V.1 (p w.val) w.property ≫ V.2.isoSpec.hom) ≫ V.2.fromSpec =
    (p w.val).left
  rw [Category.assoc, ← V.2.isoSpec_inv_ι, Iso.hom_inv_id_assoc, liftToOpen_fac]

private theorem lift_affine_quotient {S : CommRingCat.{0}} (I : Ideal S)
    (s : Spec S ⟶ CSpec) {U : Opens B} (q : C(U, ComplexPoint (Over.mk s)))
    (hI : ∀ w, I.map (Spec.preimage (q w).left).hom = ⊥) :
    let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
    ∃ q' : C(U, ComplexPoint (Over.mk (Spec.map φ ≫ s))),
      ∀ w, (q' w).left ≫ Spec.map φ = (q w).left := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let i : Over.mk (Spec.map φ ≫ s) ⟶ Over.mk s := Over.homMk (Spec.map φ) rfl
  have hfactor (w : U) : ∃ a : ComplexPoint (Over.mk (Spec.map φ ≫ s)),
      a.left ≫ Spec.map φ = (q w).left := by
    let ρ := Spec.preimage (q w).left
    have hker : I ≤ RingHom.ker ρ.hom := (Ideal.map_eq_bot_iff_le_ker _).1 (hI w)
    let ρ' := CommRingCat.ofHom (Ideal.Quotient.lift I ρ.hom (fun a ha ↦ hker ha))
    have hcomp : φ ≫ ρ' = ρ := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun a ↦ Ideal.Quotient.lift_mk I ρ.hom (fun b hb ↦ hker hb)
    have h : Spec.map ρ' ≫ Spec.map φ = (q w).left := by
      rw [← Spec.map_comp, hcomp, Spec.map_preimage]
    refine ⟨Over.homMk (Spec.map ρ') ?_, h⟩
    change Spec.map ρ' ≫ Spec.map φ ≫ s = 𝟙 _
    rw [← Category.assoc, h]
    exact (q w).w
  choose q' hq' using hfactor
  letI : IsClosedImmersion i.left :=
    IsClosedImmersion.spec_of_surjective φ (Ideal.Quotient.mk_surjective (I := I))
  have hmap (w : U) : Point.map i (q' w) = q w := Over.OverMorphism.ext (hq' w)
  have hcont : Continuous q' :=
    (isEmbedding_map_of_closedImmersion i).continuous_iff.2
      (q.continuous.congr fun w ↦ (hmap w).symm)
  exact ⟨⟨q', hcont⟩, hq'⟩

private theorem framed_baseChange_at_point {n : ℕ} {hn : 3 ≤ n} (C : Cover hn)
    {S : CommRingCat.{0}} (s : Spec S ⟶ CSpec)
    (X : FramedPolarisedAbelianScheme 8 g34N n S) (q : ComplexPoint (Over.mk s))
    (Y : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hY : (C.ptH ℂ (𝟙 _) Y).1 = q.left ≫ (C.ptH S s X).1) :
    ∃ Z : FramedPolarisedAbelianScheme 8 g34N n ℂ,
      FramedPolarisedAbelianScheme.IsPullback (Spec.preimage q.left).hom X Z ∧
        FramedPolarisedAbelianScheme.Iso Y Z := by
  let ρ := Spec.preimage q.left
  have hρ : Spec.map (CommRingCat.ofHom ρ.hom) = q.left := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨Z, hZ⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 ρ.hom X
  refine ⟨Z, hZ, C.fine.pt_injective ℂ (𝟙 _) Y Z (Subtype.ext ?_)⟩
  have hs : Spec.map (CommRingCat.ofHom ρ.hom) ≫ s = 𝟙 CSpec :=
    (congrArg (· ≫ s) hρ).trans q.w
  exact hY.trans ((C.fine.pt_pullback S ℂ ρ.hom s (𝟙 _) hs X Z hZ).trans
    (congrArg (· ≫ (C.ptH S s X).1) hρ)).symm

private theorem structured_fibre {n : ℕ} {hn : 3 ≤ n} (C : Cover hn)
    {S : CommRingCat.{0}} (s : Spec S ⟶ CSpec)
    (X : FramedPolarisedAbelianScheme 8 g34N n S) (q : ComplexPoint (Over.mk s))
    (Y : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hY : (C.ptH ℂ (𝟙 _) Y).1 = q.left ≫ (C.ptH S s X).1) :
    ∃ f : Y.A ⟶ X.A, IsLocalPullbackHom q.left
      X.toPolarisedAbelianScheme Y.toPolarisedAbelianScheme f := by
  obtain ⟨Z, ⟨p, hp, hm, hP, ⟨e⟩, _⟩, ⟨i, hi, _, him, hiP, hil⟩⟩ :=
    framed_baseChange_at_point C s X q Y hY
  let ρ := Spec.preimage q.left
  have hρ : Spec.map (CommRingCat.ofHom ρ.hom) = q.left := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hp' : IsLocalPullbackHom (Spec.map (CommRingCat.ofHom ρ.hom))
      X.toPolarisedAbelianScheme Z.toPolarisedAbelianScheme p :=
    ⟨hp, hm, hP, locIsoOnBase_of_iso Z.f e⟩
  have hi' : PolarisedAbelianScheme.Iso Y.toPolarisedAbelianScheme Z.toPolarisedAbelianScheme :=
    ⟨i, hi, him, hiP, hil⟩
  obtain ⟨a, ha⟩ := isLocalPullbackHom_of_iso hi'
  exact ⟨a ≫ p, (hp'.comp ha).congr_base ((Category.id_comp _).trans hρ)⟩

private theorem comparison_projection {M D Y Z : Over CSpec}
    (A : RelativeAbelianScheme M.left) (c : D ⟶ M)
    (p : ComplexPoint M) (q : ComplexPoint D) (h : p = q ≫ c)
    (e : (b1_complexFiber A p).total ≅ Y) (k : Y ≅ Z) :
    ((pullbackClassifyingFibreIso c A p q h (e ≪≫ k)) ≪≫ k.symm).inv.left ≫
        pullback.fst (b1_baseChange A c.left).total.hom q.left ≫
          pullback.fst A.total.hom c.left =
      e.inv.left ≫ pullback.fst A.total.hom p.left := by
  subst p
  have hcancel : ((pullbackClassifyingFibreIso c A (q ≫ c) q rfl (e ≪≫ k)) ≪≫ k.symm).inv =
      e.inv ≫ (b1_complexFiber_baseChangeIso A c q).hom := by
    change k.hom ≫ (k.inv ≫ e.inv) ≫ 𝟙 _ ≫ (b1_complexFiber_baseChangeIso A c q).hom = _
    simp only [Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [hcancel]
  let f : Y.left ⟶ pullback A.total.hom (q.left ≫ c.left) := e.inv.left
  exact (Category.assoc f (pullbackLeftPullbackSndIso A.total.hom c.left q.left).inv _).trans
    (congrArg (f ≫ ·) (pullbackLeftPullbackSndIso_inv_fst A.total.hom c.left q.left))

set_option maxHeartbeats 400000 in
private theorem assemble {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) {U : Opens B}
    (V : C.M.M.affineOpens) {S : CommRingCat.{0}} (s : Spec S ⟶ CSpec)
    (hs : LocallyOfFiniteType s) (j : Over.mk s ⟶ C.base)
    (X : FramedPolarisedAbelianScheme 8 g34N n S)
    (hX : j.left ≫ C.thetaInclusion = (C.ptH S s X).1)
    (htheta : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
    (ψ : Γ(C.M.M, V.1) →+* S) (hψ : j.left ≫ C.κ.left = Spec.map (CommRingCat.ofHom ψ) ≫ V.2.fromSpec)
    (q : C(U, ComplexPoint (Over.mk s))) (hq : ∀ w, (q w).left ≫ j.left = (C.lift w.val).left) :
    Nonempty (AffineFamily C U) := by
  let hQ := thetaTypeLocally_stable (N := g34N) (n := n) g34Delta
  let hn' : IsUnit ((n : ℕ) : ℂ) := isUnit_natCast_of_three_le hn
  let A : RelativeAbelianScheme (Over.mk C.M.πM).left := C.M.family hn
  let X₀ : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S := ⟨X.toPolarisedAbelianScheme, htheta⟩
  let i := colimit.ι (gluingData hn hQ hn' C.M.fine).functor V
  have hX₀ : (C.M.pt S s X₀).1 = Spec.map (CommRingCat.ofHom ψ) ≫ V.2.fromSpec :=
    (C.forget S s X htheta j.left hX).symm.trans hψ
  obtain ⟨g, hg⟩ := exists_localPullbackHom_piece hQ C.M.fine V (ψ := ψ) X₀ hX₀
  have hsquare : IsPullback (g ≫ i) X.f A.total.hom (j.left ≫ C.κ.left) := by
    rw [hψ]
    exact hg.fst.paste_horiz (isPullback_piece_ι hn hQ hn' C.M.fine V)
  have hcomm : (g ≫ i) ≫ A.total.hom = (X.f ≫ j.left) ≫ C.κ.left :=
    hsquare.w.trans (Category.assoc _ _ _).symm
  let total : X.A ⟶ C.family.total.left := pullback.lift (g ≫ i) (X.f ≫ j.left) hcomm
  have htotalFst : total ≫ pullback.fst A.total.hom C.κ.left = g ≫ i :=
    pullback.lift_fst (g ≫ i) (X.f ≫ j.left) hcomm
  have htotal : IsPullback total X.f C.family.total.hom j.left := by
    have hbase : IsPullback (pullback.fst A.total.hom C.κ.left) C.family.total.hom
        A.total.hom C.κ.left := IsPullback.of_hasPullback _ _
    have hproof : IsPullback (total ≫ pullback.fst A.total.hom C.κ.left) X.f A.total.hom
        (j.left ≫ C.κ.left) := htotalFst.symm ▸ hsquare
    exact IsPullback.of_right hproof (pullback.lift_snd (g ≫ i) (X.f ≫ j.left) hcomm) hbase
  have hfibre (w : U) : ∃ f : (C.obj w.val).A ⟶ X.A,
      IsLocalPullbackHom (q w).left X.toPolarisedAbelianScheme
        (C.obj w.val).toPolarisedAbelianScheme f ∧
      f ≫ total = (C.toFramed w.val).inv.left ≫ pullback.fst C.family.total.hom (C.lift w.val).left := by
    have hframed : (C.ptH ℂ (𝟙 _) (C.obj w.val)).1 = (q w).left ≫ (C.ptH S s X).1 := by
      rw [← hX, ← Category.assoc, hq w, C.classifies]
    obtain ⟨f, hf⟩ := structured_fibre C s X (q w) (C.obj w.val) hframed
    refine ⟨f, hf, ?_⟩
    let Y : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ :=
      ⟨(C.obj w.val).toPolarisedAbelianScheme,
        thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
          (C.obj w.val) (C.thetaType w.val)⟩
    let p : ComplexPoint (Over.mk C.M.πM) :=
      Over.homMk (C.M.pt ℂ (𝟙 _) Y).1 (C.M.pt ℂ (𝟙 _) Y).2
    have hp : p = C.lift w.val ≫ C.κ := Over.OverMorphism.ext
      (C.forget ℂ (𝟙 _) (C.obj w.val) Y.prop (C.lift w.val).left (C.classifies w.val)).symm
    let ρ := Spec.preimage (q w).left
    let ψ' := ρ.hom.comp ψ
    have hψ' : Spec.map (CommRingCat.ofHom ψ') = (q w).left ≫ Spec.map (CommRingCat.ofHom ψ) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage]
    have hp' : p.left = Spec.map (CommRingCat.ofHom ψ') ≫ V.2.fromSpec := by
      rw [hψ', Category.assoc, ← hψ, ← Category.assoc, hq w]
      exact congrArg Over.Hom.left hp
    let e : (b1_complexFiber A p).total ≅ Over.mk Y.val.f := C.M.testIso hn ℂ (𝟙 _) Y
    have hspec := (C.M.fine.gluedFamily_fibreIso_spec hn hQ hn' ℂ (𝟙 _) Y).1
    have hId : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 CSpec := by
      simp only [CommRingCat.ofHom_id, Spec.map_id]
    have htest : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ (C.M.pt ℂ (𝟙 _) Y).1 =
        Spec.map (CommRingCat.ofHom ψ') ≫ V.2.fromSpec :=
      (congrArg (· ≫ (C.M.pt ℂ (𝟙 _) Y).1) hId).trans ((Category.id_comp _).trans hp')
    obtain ⟨a, ha, he⟩ := hspec ℂ (RingHom.id ℂ) V ψ' htest Y.val
      ((PolarisedAbelianScheme.IsPullback.congr_and_id (S' := ℂ)).2 Y.val) (𝟙 Y.val.A)
      ((isLocalPullbackHom_id Y.val).congr_base hId.symm)
    have hag : a = f ≫ g :=
      isLocalPullbackHom_unique hn ψ' hn' ha ((hg.comp hf).congr_base hψ'.symm)
    have he' : e.inv.left ≫ pullback.fst A.total.hom p.left = (f ≫ g) ≫ i :=
      (Category.id_comp (e.inv.left ≫ pullback.fst A.total.hom p.left)).symm.trans
        (he.trans (congrArg (· ≫ i) hag))
    have hcomp :
        (C.toFramed w.val).inv.left ≫ pullback.fst C.family.total.hom (C.lift w.val).left ≫
            pullback.fst A.total.hom C.κ.left =
          e.inv.left ≫ pullback.fst A.total.hom p.left :=
      comparison_projection (M := Over.mk C.M.πM) (D := C.base)
        (Y := Over.mk Y.val.f) A C.κ p (C.lift w.val) hp e (C.objIso w.val)
    let v := (C.toFramed w.val).inv.left
    let b₁ := pullback.fst C.family.total.hom (C.lift w.val).left
    let b₂ := pullback.snd C.family.total.hom (C.lift w.val).left
    let a₁ := pullback.fst A.total.hom C.κ.left
    have hb : b₁ ≫ C.family.total.hom = b₂ ≫ (C.lift w.val).left := pullback.condition
    have hv : v ≫ b₂ = (C.obj w.val).f := Over.w (C.toFramed w.val).inv
    have hfirst : (f ≫ total) ≫ a₁ = (v ≫ b₁) ≫ a₁ :=
      (Category.assoc f total a₁).trans ((congrArg (f ≫ ·) htotalFst).trans
        ((Category.assoc f g i).symm.trans (he'.symm.trans
          (hcomp.symm.trans (Category.assoc v b₁ a₁).symm))))
    refine pullback.hom_ext hfirst ?_
    calc
      (f ≫ total) ≫ C.family.total.hom = f ≫ (total ≫ C.family.total.hom) := Category.assoc _ _ _
      _ = f ≫ (X.f ≫ j.left) := congrArg (f ≫ ·) htotal.w
      _ = (f ≫ X.f) ≫ j.left := (Category.assoc _ _ _).symm
      _ = ((C.obj w.val).f ≫ (q w).left) ≫ j.left := congrArg (· ≫ j.left) hf.fst.w
      _ = (C.obj w.val).f ≫ ((q w).left ≫ j.left) := Category.assoc _ _ _
      _ = (C.obj w.val).f ≫ (C.lift w.val).left := congrArg ((C.obj w.val).f ≫ ·) (hq w)
      _ = (v ≫ b₂) ≫ (C.lift w.val).left := congrArg (· ≫ (C.lift w.val).left) hv.symm
      _ = v ≫ (b₂ ≫ (C.lift w.val).left) := Category.assoc _ _ _
      _ = v ≫ (b₁ ≫ C.family.total.hom) := congrArg (v ≫ ·) hb.symm
      _ = (v ≫ b₁) ≫ C.family.total.hom := (Category.assoc _ _ _).symm
  choose f hf hcompare using hfibre
  exact ⟨{
    S := S
    s := s
    finiteType := hs
    chart := j
    X := X
    classified := hX
    q := q
    lift_eq := fun w ↦ Over.OverMorphism.ext (hq w)
    total := total
    total_pullback := htotal
    fibre := f
    fibre_pullback := fun w ↦ (hf w).fst
    fibre_mul := fun w ↦ (hf w).choose_spec.1
    level := fun w ↦ (hf w).choose_spec.2.1
    line := fun w ↦
      (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 (hf w).choose_spec.2.2
    comparison := hcompare }⟩

/-- The local framed family over the lifted theta-adapted points.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371. -/
theorem classifiedAffineFamilies : ClassifiedAffineFamilies := by
  intro n hn C hft hc m
  obtain ⟨V, hm⟩ := exists_affineOpens_mem (C.κ.left (C.lift m).underlying)
  obtain ⟨W, hW, hmW, hWV⟩ := Opens.isBasis_iff_nbhd.mp C.base.left.isBasis_affineOpens
    (show (C.lift m).underlying ∈ C.κ.left ⁻¹ᵁ V.1 from hm)
  let W₀ : C.base.left.affineOpens := ⟨W, hW⟩
  let S := Γ(C.base.left, W)
  let s := W₀.2.fromSpec ≫ C.base.hom
  obtain ⟨U, hmU, q, hq⟩ := lift_affine_open C.base W₀ C.lift hc m hmW
  have hpoint : (W₀.2.fromSpec ≫ C.thetaInclusion) ≫ C.πH = s :=
    Category.assoc _ _ _
  obtain ⟨X, hX⟩ := C.fine.pt_surjective S s ⟨W₀.2.fromSpec ≫ C.thetaInclusion, hpoint⟩
  have hX' : (C.ptH S s X).1 = W₀.2.fromSpec ≫ C.thetaInclusion := congrArg Subtype.val hX
  let ψ₀ := (Spec.preimage s).hom
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((g34N + 1 : ℕ) : ℂ))
  have hprim : IsPrimitiveRoot ζ (g34N + 1) :=
    Complex.isPrimitiveRoot_exp (g34N + 1) (Nat.succ_ne_zero g34N)
  have hunit (j : ℕ) (hj : 0 < j) (hjn : j < g34N + 1) : IsUnit (1 - ζ ^ j) :=
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj.ne' hjn).symm)
  have hroot := (map_pow ψ₀ ζ (g34N + 1)).symm.trans
    ((congrArg ψ₀ hprim.pow_eq_one).trans (map_one ψ₀))
  have hunits (j : ℕ) (hj : 0 < j) (hjn : j < g34N + 1) :
      IsUnit (1 - (ψ₀ ζ) ^ j) := by
    simpa only [map_sub, map_one, map_pow] using (hunit j hj hjn).map ψ₀
  obtain ⟨I, _, hI⟩ := FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot
    g34Delta g34FrameIndex (ψ₀ ζ) hroot hunits X
  have hI₀ (w : U) : I.map (Spec.preimage (q w).left).hom = ⊥ := by
    have hclass : (C.ptH ℂ (𝟙 _) (C.obj w.val)).1 = (q w).left ≫ (C.ptH S s X).1 := by
      rw [hX', ← Category.assoc, hq w, C.classifies]
    obtain ⟨Y, hhY, hiY⟩ := framed_baseChange_at_point C s X (q w) (C.obj w.val) hclass
    exact (hI ℂ _ Y hhY).1
      (FramedPolarisedAbelianScheme.isThetaAdapted_of_iso g34Delta g34FrameIndex
        (C.obj w.val) Y hiY (C.thetaType w.val))
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  obtain ⟨q', hq'⟩ := lift_affine_quotient I s q hI₀
  obtain ⟨X', hX'pb⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 φ.hom X
  let J := Spec.map φ ≫ W₀.2.fromSpec
  let s' := Spec.map φ ≫ s
  let chart : Over.mk s' ⟶ C.base := Over.homMk J (Category.assoc _ _ _)
  have hadapt : X'.IsThetaAdapted g34Delta g34FrameIndex := by
    apply (hI _ φ.hom X' hX'pb).2
    exact (Ideal.map_eq_bot_iff_le_ker _).2 fun a ha ↦ (Ideal.Quotient.eq_zero_iff_mem).2 ha
  have htheta := FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted
    g34Delta g34Delta_prod g34FrameIndex ℂ _ hprim.pow_eq_one hunit _ s' X' hadapt
  have hclass : chart.left ≫ C.thetaInclusion = (C.ptH _ s' X').1 := by
    change (Spec.map φ ≫ W₀.2.fromSpec) ≫ C.thetaInclusion = _
    rw [Category.assoc, ← hX']
    exact (C.fine.pt_pullback S _ φ.hom s s' rfl X X' hX'pb).symm
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec (chart.left ≫ C.κ.left) V (by
    rintro _ ⟨y, rfl⟩
    apply hWV
    change (W₀.2.fromSpec (Spec.map φ y)) ∈ W
    rw [← W₀.2.isoSpec_inv_ι]
    exact (W₀.2.isoSpec.inv (Spec.map φ y)).property)
  have hLift (w : U) : (q' w).left ≫ chart.left = (C.lift w.val).left := by
    change (q' w).left ≫ Spec.map φ ≫ W₀.2.fromSpec = _
    rw [← Category.assoc, hq' w, hq w]
  letI : IsClosedImmersion (Spec.map φ) :=
    IsClosedImmersion.spec_of_surjective φ (Ideal.Quotient.mk_surjective (I := I))
  letI : IsOpenImmersion W₀.2.fromSpec := W₀.2.isOpenImmersion_fromSpec
  letI : LocallyOfFiniteType s := locallyOfFiniteType_comp W₀.2.fromSpec C.base.hom
  have hs' : LocallyOfFiniteType s' := locallyOfFiniteType_comp (Spec.map φ) s
  exact ⟨U, hmU, assemble C V s' hs' chart X' hclass htheta ψ hψ q' hLift⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.ClassifiedAffineFamilyProofs
