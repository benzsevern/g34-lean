module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cHodgePlanes
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFibreBaseChangePointed
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocus
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cReMarkingSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cTransport
import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexPointExt
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cCanonical
import HodgeLean.Foundations.Library.Families.PeriodMarkingRigidityChecks
import HodgeLean.Foundations.Library.Families.ForgetFrameCoverSmooth

/-! # HMOD.1 origin block: the one-step statements of the split

Proof of `G34PaperHmwcOriginSteps`, the split of the blueprint node `exists_originMatchedThetaLift`. The U1, U2b, U3a,
U3b, U4a and U4 bodies and the U4b `_aux` have bodies below. The public wrappers and
their sources are in `G34PaperHmwcOriginSteps`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
-- Lean bookkeeping: the group structure on complex points of a group object, without the scoped `ι`
-- notation (the binder `ι` of the statements below is the theta inclusion).
attribute [local instance] CategoryTheory.Hom.group

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginSteps

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- Proof of `pointedReMarking_at_cover_of_hodgeOrigin` (unit U1). -/
theorem pointedReMarking_at_cover_of_hodgeOrigin_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (hzero₀ : FramedZeroAt origin (obj origin) (objIso₁ origin))
    (hplane : ∀ (φ : ∀ m : B,
        ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
          ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total),
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk ((b1_baseChange (M.family hn) κ.left).total.hom ≫
              (Over.mk (ι ≫ πH)).hom)) //
            Point.map (G34PDBridge.totalProj (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left)) x.2 =
              q' x.1},
        ∀ m y, (Φ (m, y)).1 =
          (m, G34PDBridge.fibreIncl (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) (q' m) (φ m y))) →
      ∀ (hP : ∀ m : B, IsProjective (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total.hom)
        (m : B),
        G34PaperModuliU4cLocus.fixedHodgePlane m =
          G34PaperModuliU4cLocus.relativeHodgePlane (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
            (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin) φ m (hP m)) :
    ∃ objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X,
      objIso origin = objIso₁ origin ∧
      (∀ m, FramedZeroAt m (obj m) (objIso m)) ∧
      ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
        (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso) := by
  classical
  -- Lean bookkeeping for the proof of Thm. thm:transfer (G34 v1.5, TeX l.371: "the fibre of 𝒜 over the
  -- image of z"): the cover identification at `m` is a fixed comparison `α m` of the fibre with `obj m`,
  -- followed by `objIso m`.
  let X : B → Over CSpec := fun m ↦ Over.mk (obj m).f
  let α (m : B) : (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total ≅ X m :=
    pullbackClassifyingFibreIso κ (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt obj
        (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
          (obj m) (hθ m)) m) (q' m)
      (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι κ hκ obj
        (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
          (obj m) (hθ m)) q' hq') m)
      (M.testIso hn ℂ (𝟙 _) ⟨(obj m).toPolarisedAbelianScheme,
        thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex (obj m) (hθ m)⟩)
  have hα (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) (m : B) :
      α m ≪≫ objIso m = coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso m := by
    apply Iso.ext
    change (_ ≫ _ ≫ _) ≫ (objIso m).hom = _ ≫ _ ≫ _ ≫ (objIso m).hom
    simp only [Category.assoc]
  -- Lean bookkeeping for the zero section of the framed fibres (G34 v1.5, §2.1, TeX l.150) and for the
  -- fibre of `𝒜` over the image of `z` (TeX l.371): `α m` sends the unit of the fibre to the unit of
  -- `obj m`, and the theta image of `0` is the unit of the G34 fibre, so `FramedZeroAt` is the
  -- pointedness of the composite with `α m`.
  have hzero_iff (m : B) (e : X m ≅ ((F).univ m).X) :
      FramedZeroAt m (obj m) e ↔ Point.map (α m ≪≫ e).hom 1 = 1 := by
    let _ := (obj m).L.grpObjOverMk
    let Xs : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ :=
      ⟨(obj m).toPolarisedAbelianScheme,
        thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex (obj m) (hθ m)⟩
    let et := M.testIso hn ℂ (𝟙 CSpec) Xs
    have het : Point.map et.hom 1 = 1 := by
      have hmul := G34PaperHmwcContinuity.SupplierProofs.ordinaryTestIso_inv_map_mul hn M Xs 1 1
      rw [one_mul] at hmul
      have hinv : Point.map et.inv 1 = 1 := mul_left_cancel (hmul.symm.trans (mul_one _).symm)
      calc Point.map et.hom 1 = Point.map et.hom (Point.map et.inv 1) := by rw [hinv]
        _ = 1 := by rw [← Point.map_comp_apply, et.inv_hom_id, Point.map_id]
    have hbc (q₀ : ComplexPoint (Over.mk M.πM)) (h : q₀ = q' m ≫ κ)
        (e : (b1_complexFiber (M.family hn) q₀).total ≅ Over.mk (obj m).f) (he : Point.map e.hom 1 = 1) :
        Point.map (pullbackClassifyingFibreIso κ (M.family hn) q₀ (q' m) h e).hom 1 = 1 := by
      subst h
      have := G34PaperHmwcFibreBaseChangePointed.b1_complexFiber_baseChangeIso_inv_isMonHom
        (M.family hn) κ (q' m)
      have hrefl : (pullbackClassifyingFibreIso κ (M.family hn) (q' m ≫ κ) (q' m) rfl e).hom =
          (b1_complexFiber_baseChangeIso (M.family hn) κ (q' m)).inv ≫ e.hom := by
        simp only [pullbackClassifyingFibreIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl,
          Category.id_comp]
      rw [hrefl]
      exact (Point.map_comp_apply _ _ 1).trans ((congrArg (Point.map e.hom) (MonObj.one_comp _)).trans he)
    have hαpt : Point.map (α m).hom 1 = 1 := hbc _ _ _ het
    have hone := congrArg Subtype.val ((obj m).L.overHomToSchemeHomOver_one (𝟙 CSpec))
    change (1 : ComplexPoint (Over.mk (obj m).f)).left = ((obj m).L.one (𝟙 CSpec)).1 at hone
    have htheta : (1 : ComplexPoint ((F).univ m).X).left = (BoundaryPeriodTorus.theta m
        (QuotientAddGroup.mk ((BoundaryPeriodTorus.filtration m).mkQ
          (BoundaryPeriodTorus.graphQuotientLift 0)))).left := by
      have h := G34PaperHmwcContinuity.graphPeriodPoint_eq_abelianLatticeLoop m 0 0
      simp only [G34PaperHmwcContinuity.graphPeriodPoint, Complex.ofReal_zero, zero_smul] at h
      rw [h]
      simp only [abelianLatticeLoop, ContinuousMap.coe_mk, QuotientAddGroup.mk_zero, map_zero,
        toMul_zero]
    rw [Iso.trans_hom, Point.map_comp_apply, hαpt]
    unfold FramedZeroAt
    rw [← hone, ← htheta]
    exact ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg CommaMorphism.left h⟩
  by_cases hex : ∃ φ₀ : ∀ m : B,
      ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total,
      φ₀ origin = Homeomorph.refl _ ∧
      ∃ Φ₀ : B × ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk ((b1_baseChange (M.family hn) κ.left).total.hom ≫
              (Over.mk (ι ≫ πH)).hom)) //
            Point.map (G34PDBridge.totalProj (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left)) x.2 =
              q' x.1},
        ∀ m y, (Φ₀ (m, y)).1 =
          (m, G34PDBridge.fibreIncl (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) (q' m) (φ₀ m y))
  · -- G34 v1.5, lem:locus (TeX l.354–360) and the re-marking "transport μ over D" in the proof of
    -- thm:transfer (TeX l.369): main's U4c-2 at the prescribed origin value `objIso₁ origin`, whose plane
    -- hypothesis is `hplane` for one transport `φ₀`, then main's U4c-1 for every transport.
    obtain ⟨φ₀, hφ₀, hΦ₀⟩ := hex
    have hiso (m : B) : Nonempty (X m ≅ ((F).univ m).X) := ⟨objIso₁ m⟩
    obtain ⟨-, hP, -, -⟩ := reMarking_compatibleOrigin_of_hodgePlanes
      G34PaperModuliU4cLocus.transportedHodgePlaneCoincidence_isClosedAnalytic
      G34PaperModuliU4cLocus.transportedLatticeHodgeIso_iff (Over.mk (ι ≫ πH))
      (b1_baseChange (M.family hn) κ.left) q' hhol X α hiso φ₀ hφ₀ hΦ₀
    have hplane₀ (m : B) : G34PaperModuliU4cLocus.fixedHodgePlane m =
        G34PaperModuliU4cLocus.relativeHodgePlane (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
          (α origin ≪≫ objIso₁ origin) φ₀ m (hP m) := by
      rw [hα]
      exact hplane φ₀ hφ₀ hΦ₀ hP m
    obtain ⟨objIso, h0, hpt, hlc⟩ := reMarking_atTransport_of_hodgePlanes (Over.mk (ι ≫ πH))
      (b1_baseChange (M.family hn) κ.left) q' hhol X α hiso (objIso₁ origin)
      ((hzero_iff origin (objIso₁ origin)).1 hzero₀) φ₀ hφ₀ hΦ₀ hP hplane₀
    refine ⟨objIso, h0, fun m ↦ (hzero_iff m (objIso m)).2 (hpt m), ?_⟩
    have hfun : (fun m ↦ α m ≪≫ objIso m) = coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso :=
      funext (hα objIso)
    rw [← hfun]
    exact comparisonLocallyConstant_of_transport (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      _ φ₀ hφ₀ hΦ₀ hlc
  · -- Lean bookkeeping for lem:locus (TeX l.354–360) when no normalized trivializing transport exists:
    -- `ComparisonLocallyConstant` then holds for every identification, and a translation of the G34
    -- fibre makes each `objIso₁ m` pointed; at `origin` the translation is the identity by `hzero₀`.
    have htr (m : B) : ∃ t : ((F).univ m).X ≅ ((F).univ m).X,
        Point.map t.hom = fun x ↦ (Point.map (α m ≪≫ objIso₁ m).hom 1)⁻¹ * x := by
      have : IsIntegral ((F).univ m).X.left := ((F).univ m).integral
      have : Smooth ((F).univ m).X.hom := ((F).univ m).smooth
      have : IsProjective ((F).univ m).X.hom := ((F).univ m).projective
      exact G34PaperModuliU4cPointed.exists_translation _ _
    choose t ht using htr
    have h1 : Point.map (α origin ≪≫ objIso₁ origin).hom 1 = 1 :=
      (hzero_iff origin (objIso₁ origin)).1 hzero₀
    refine ⟨fun m ↦ objIso₁ m ≪≫ t m, ?_, fun m ↦ (hzero_iff m _).2 ?_, ?_⟩
    · have hid : t origin = Iso.refl _ := by
        have : IsIntegral ((F).univ origin).X.left := ((F).univ origin).integral
        have : Smooth ((F).univ origin).X.hom := ((F).univ origin).smooth
        have : IsProjective ((F).univ origin).X.hom := ((F).univ origin).projective
        apply Iso.ext
        apply Over.hom_ext_of_point_map
        rw [ht origin, h1, inv_one]
        funext x
        exact (one_mul x).trans (Point.map_id x).symm
      change objIso₁ origin ≪≫ t origin = objIso₁ origin
      rw [hid, Iso.trans_refl]
    · rw [← Iso.trans_assoc, Iso.trans_hom, Point.map_comp_apply, ht m]
      exact inv_mul_cancel _
    · intro φ hφ hΦ
      exact absurd ⟨φ, hφ, hΦ⟩ hex

/-- Proof of `polarisedAbelianSchemeIso_of_paperClassifyingMap_eq` (unit U2, step b). -/
theorem polarisedAbelianSchemeIso_of_paperClassifyingMap_eq_aux {n : ℕ} (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (obj₀ : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hQ₀ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ (obj₀ m).toPolarisedAbelianScheme)
    (hc : G34PDBridge.paperClassifyingMap M.pt obj₀ hQ₀ = fun m ↦ q' m ≫ κ) (m : B) :
    PolarisedAbelianScheme.Iso (obj m).toPolarisedAbelianScheme (obj₀ m).toPolarisedAbelianScheme := by
  -- G34 v1.5 lem:locus: `obj m` is of theta type, so `hκ` and `hq' m` give its point of the ordinary model.
  have hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ (obj m).toPolarisedAbelianScheme :=
    thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex (obj m) (hθ m)
  have h1 : (q' m).left ≫ κ.left = (M.pt ℂ (𝟙 _) ⟨(obj m).toPolarisedAbelianScheme, hX⟩).1 :=
    hκ ℂ (𝟙 _) (obj m) hX (q' m).left (hq' m)
  -- `hc` at `m`: the classifying point of `obj₀ m` is the same point of the ordinary model.
  have h2 : (M.pt ℂ (𝟙 _) ⟨(obj₀ m).toPolarisedAbelianScheme, hQ₀ m⟩).1 = (q' m).left ≫ κ.left :=
    congrArg (fun f ↦ (f m).left) hc
  -- Equal points of the fine moduli are isomorphic objects (`pt_injective`).
  exact M.fine.pt_injective ℂ (𝟙 _) ⟨(obj m).toPolarisedAbelianScheme, hX⟩
    ⟨(obj₀ m).toPolarisedAbelianScheme, hQ₀ m⟩ (Subtype.ext (h1.symm.trans h2.symm))

/-- Proof of `exists_framedObjects_along_thetaLift` (unit U3, step a). -/
theorem exists_framedObjects_along_thetaLift_aux {n : ℕ}
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S),
      X.IsThetaAdapted g34Delta g34FrameIndex ↔
        ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (X₀ : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (h₀ : (q' origin).left ≫ ι = (ptH ℂ (𝟙 _) X₀).1) :
    ∃ (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
      (_ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
      (_ : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1),
      obj origin = X₀ := by
  classical
  -- G34 v1.5 §2.1 (subsec:moduli, TeX l.149-150): each point `q' m` of the theta locus lies over `πH`.
  have hw : ∀ m, ((q' m).left ≫ ι) ≫ πH = 𝟙 CSpec := fun m ↦ by
    simpa using Over.w (q' m)
  -- Fine moduli (`pt_surjective`): a framed object at each point of the lift.
  choose Y hY using fun m ↦ hH.pt_surjective ℂ (𝟙 _) ⟨(q' m).left ≫ ι, hw m⟩
  -- Lean bookkeeping: put the prescribed `X₀` at the origin, where `h₀` gives the same point.
  have hq : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (Function.update Y origin X₀ m)).1 := by
    intro m
    by_cases hm : m = origin
    · subst hm
      rw [Function.update_self]
      exact h₀
    · rw [Function.update_of_ne hm, hY m]
  -- Theta adaptation from `hιθ`, with the point `(q' m).left` of `Hθ`.
  exact ⟨Function.update Y origin X₀,
    fun m ↦ (hιθ ℂ (𝟙 _) (Function.update Y origin X₀ m)).2 ⟨(q' m).left, hq m⟩, hq,
    Function.update_self _ _ _⟩

/-- Proof of `framedFields_of_markedFibres` (unit U3, step b). -/
theorem framedFields_of_markedFibres_aux {n : ℕ} (D : MarkedFibres n) (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (h : X = D.obj m) :
    FramedZeroAt m X (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h) ≪≫
      D.objIso m) ∧
    (∀ i, FramedLevelAt m X
      (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h) ≪≫ D.objIso m) i) ∧
    FramedCubicAt m X
      (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h) ≪≫ D.objIso m) := by
  -- G34 v1.5 §2.1 (subsec:moduli, TeX l.150): at `X = D.obj m` these are the fields `zero`, `level`, `cubic`.
  subst h
  simp only [eqToIso_refl, Iso.refl_trans]
  exact ⟨D.zero m, D.level m, D.cubic m⟩

#print axioms polarisedAbelianSchemeIso_of_paperClassifyingMap_eq_aux
#print axioms exists_framedObjects_along_thetaLift_aux
#print axioms framedFields_of_markedFibres_aux

/-- Proof of `coverFibreIso_origin_eq_nativeFibreIso` (unit U4, piece a). -/
theorem coverFibreIso_origin_eq_nativeFibreIso_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (D : MarkedFibres n)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ)
    (h₀ : obj origin = D.obj origin)
    (objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (h₁ : objIso₁ origin =
      eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h₀) ≪≫
        D.objIso origin) :
    coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin =
      pullbackClassifyingFibreIso κ (M.family hn)
        (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType origin) (q' origin) (congrFun hc origin)
        (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso origin) := by
  -- thm:transfer l.371, the fibre of `𝒜` over the image of `z` at `origin`. Lean bookkeeping: both sides read the
  -- framed object at `origin` only (`coverFibreIso`, `classifyingFibreIso`, `paperClassifyingMap`), so the claim is
  -- the transport along `h₀` and `h₁`; the theta-type witnesses and point equations are propositions.
  have key : ∀ (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (hXD : X = D.obj origin)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ X.toPolarisedAbelianScheme)
      (e : Over.mk X.f ≅ ((F).univ origin).X)
      (_ : e = eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) hXD) ≪≫
        D.objIso origin)
      (hp : (Over.homMk (M.pt ℂ (𝟙 _) ⟨X.toPolarisedAbelianScheme, hX⟩).1
          (M.pt ℂ (𝟙 _) ⟨X.toPolarisedAbelianScheme, hX⟩).2 : ComplexPoint (Over.mk M.πM)) =
        q' origin ≫ κ),
      pullbackClassifyingFibreIso κ (M.family hn) _ (q' origin) hp
          (M.testIso hn ℂ (𝟙 _) ⟨X.toPolarisedAbelianScheme, hX⟩ ≪≫ e) =
        pullbackClassifyingFibreIso κ (M.family hn)
          (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType origin) (q' origin) (congrFun hc origin)
          (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso origin) := by
    intro X hXD
    subst hXD
    intro hX e he hp
    subst he
    simp only [eqToIso_refl, Iso.refl_trans]
    rfl
  exact key (obj origin) h₀
    (thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex (obj origin) (hθ origin))
    (objIso₁ origin) h₁
    (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι κ hκ obj
      (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
        (obj m) (hθ m)) q' hq') origin)

/-- U4b, ordinary base to cover (thm:transfer l.371: the fibre of `𝒜` over the image of `z`, with the constant
lattice marking of subsec:moduli l.150). A marking of the normalized transports on the ordinary base `M` gives
locally constant comparison of the pulled-back identifications on a base `M'` over `M`. Lean bookkeeping:
`fibreProductHomeomorph` moves a trivialization of the cover family to the ordinary base, the pasting isomorphism
`b1_complexFiber_baseChangeIso` identifies the two fibre transports, and a marked transport has the evaluation as
its comparison. -/
private theorem comparisonLocallyConstant_pullback_of_marked {M M' : Over CSpec} (c : M' ⟶ M)
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (q' : B → ComplexPoint M')
    (hq : q = fun m ↦ q' m ≫ c) (hq' : Continuous q')
    (e : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X)
    (hmarked : ∀ φ : ∀ m : B, ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber A (q m)).total,
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
            Point.map (G34PDBridge.totalProj M A) x.2 = q x.1},
        ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M A (q m) (φ m y))) →
      G34HModFamilyIso.G34FibreIsoMarked M A q e φ) :
    ComparisonLocallyConstant M' (b1_baseChange A c.left) q'
      (fun m ↦ pullbackClassifyingFibreIso c A (q m) (q' m) (congrFun hq m) (e m)) := by
  subst hq
  intro φ' hφ' hΦ'
  obtain ⟨Φ', hΦ'⟩ := hΦ'
  let ψ (m : B) := Point.isoMapHomeomorph (b1_complexFiber_baseChangeIso A c (q' m))
  let φ (m : B) : ComplexPoint (b1_complexFiber A (q' origin ≫ c)).total ≃ₜ
      ComplexPoint (b1_complexFiber A (q' m ≫ c)).total :=
    ((ψ origin).trans (φ' m)).trans (ψ m).symm
  have hφ : φ origin = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x ↦ ?_
    change Point.map (b1_complexFiber_baseChangeIso A c (q' origin)).inv
      (φ' origin (Point.map (b1_complexFiber_baseChangeIso A c (q' origin)).hom x)) = x
    rw [hφ']
    exact (Point.isoMapHomeomorph (b1_complexFiber_baseChangeIso A c (q' origin))).symm_apply_apply x
  let Φ : B × ComplexPoint (b1_complexFiber A (q' origin ≫ c)).total ≃ₜ
      G34HModFamilyBaseChange.FibreProduct M A (fun m ↦ q' m ≫ c) :=
    ((Homeomorph.refl B).prodCongr (ψ origin)).trans
      (Φ'.trans (G34HModFamilyBaseChange.fibreProductHomeomorph M M' c A q' hq'))
  have hΦ (m : B) (y : ComplexPoint (b1_complexFiber A (q' origin ≫ c)).total) :
      (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M A (q' m ≫ c) (φ m y)) := by
    have h₁ := G34HModFamilyBaseChange.fibreProductHomeomorph_apply M M' c A q' hq' (Φ' (m, ψ origin y))
    rw [hΦ' m (ψ origin y)] at h₁
    exact h₁.trans (Prod.ext rfl
      (G34HModFamilyBaseChange.totalFst_fibreIncl M M' c A (q' m) (φ' m (ψ origin y))))
  have hmark := hmarked φ hφ ⟨Φ, hΦ⟩
  have htr : G34HModFamilyIso.g34FibreTransport M' (b1_baseChange A c.left) q'
      (fun m ↦ pullbackClassifyingFibreIso c A (q' m ≫ c) (q' m) rfl (e m)) φ' =
      G34HModFamilyIso.g34FibreTransport M A (fun m ↦ q' m ≫ c) e φ := by
    funext m
    refine Homeomorph.ext fun x ↦ ?_
    change Point.map (pullbackClassifyingFibreIso c A (q' m ≫ c) (q' m) rfl (e m)).hom
        (φ' m (Point.map (pullbackClassifyingFibreIso c A (q' origin ≫ c) (q' origin) rfl (e origin)).inv x)) =
      Point.map (e m).hom (Point.map (b1_complexFiber_baseChangeIso A c (q' m)).inv
        (φ' m (Point.map (b1_complexFiber_baseChangeIso A c (q' origin)).hom (Point.map (e origin).inv x))))
    simp only [pullbackClassifyingFibreIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, Point.map_comp_apply]
  have hconst : markedComparison M' (b1_baseChange A c.left) q'
      (fun m ↦ pullbackClassifyingFibreIso c A (q' m ≫ c) (q' m) rfl (e m)) φ' = fun _ f l ↦ f l := by
    funext m f l
    unfold markedComparison
    rw [htr, hmark m _ l, LinearEquiv.apply_symm_apply]
    simp
  exact (congrArg IsLocallyConstant hconst).mpr (IsLocallyConstant.const _)

/-- U4b under `[Smooth M.πM]` (subsec:moduli l.150, `H_1(A_z, ℤ) = Λ`, and thm:transfer l.371). Main's
`ordinaryClassifyingMap_markedTransport_check` marks every normalized trivializing transport of the ordinary family
through `D.ordinaryIso`, the inner identification of the native `β`; `comparisonLocallyConstant_pullback_of_marked`
moves it along `κ` to the cover. Lean bookkeeping. U4b's signature carries no smoothness of `M.πM`; it comes from
`thetaTypeFineModuli_smooth_aux_of_targets`. -/
private theorem nativeFibreIso_comparisonLocallyConstant_of_smooth {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    [Smooth M.πM] {H : Scheme.{0}} {πH : H ⟶ CSpec} {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (D : MarkedFibres n)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ) :
    ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (fun m ↦ pullbackClassifyingFibreIso κ (M.family hn)
        (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m) (q' m) (congrFun hc m)
        (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso m)) :=
  comparisonLocallyConstant_pullback_of_marked κ (M.family hn) _ q' hc hhol.1 (D.ordinaryIso M hn)
    (HodgeLean.Foundations.Library.Families.PeriodMarkingRigidityChecks.ordinaryClassifyingMap_markedTransport_check
      hn M D).2

/-- Proof of `nativeFibreIso_comparisonLocallyConstant` (unit U4, piece b). -/
theorem nativeFibreIso_comparisonLocallyConstant_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec} {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (D : MarkedFibres n)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ) :
    ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (fun m ↦ pullbackClassifyingFibreIso κ (M.family hn)
        (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m) (q' m) (congrFun hc m)
        (classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType D.objIso m)) :=
  haveI : Smooth M.πM := HodgeLean.Foundations.Library.Families.thetaTypeFineModuli_smooth hn g34Delta M.fine
  nativeFibreIso_comparisonLocallyConstant_of_smooth hn M ι κ D q' hhol hc

/-- Proof of `nativeOrigin_hodgePlanes_along_lift` (unit U4). -/
theorem nativeOrigin_hodgePlanes_along_lift_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (D : MarkedFibres n)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (hc : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ)
    (h₀ : obj origin = D.obj origin)
    (objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (h₁ : objIso₁ origin =
      eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h₀) ≪≫
        D.objIso origin)
    (φ : ∀ m : B,
      ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total)
    (hφ : φ origin = Homeomorph.refl _)
    (hΦ : ∃ Φ : B × ComplexPoint (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' origin)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk ((b1_baseChange (M.family hn) κ.left).total.hom ≫
            (Over.mk (ι ≫ πH)).hom)) //
          Point.map (G34PDBridge.totalProj (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left)) x.2 =
            q' x.1},
      ∀ m y, (Φ (m, y)).1 =
        (m, G34PDBridge.fibreIncl (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) (q' m) (φ m y)))
    (hP : ∀ m : B, IsProjective (b1_complexFiber (b1_baseChange (M.family hn) κ.left) (q' m)).total.hom)
    (m : B) :
    G34PaperModuliU4cLocus.fixedHodgePlane m =
      G34PaperModuliU4cLocus.relativeHodgePlane (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
        (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin) φ m (hP m) := by
  -- thm:transfer l.371 with lem:locus l.354-360: the native identifications `β` (U4b) extend the origin
  -- identification (U4a) with locally constant comparison, so their transported marking is the identity at every
  -- `m` and the identity realizes the Hodge plane. This is the step of main's
  -- `origin_missing_hodgePlane_has_no_extension`, read from its two public suppliers.
  have hβ := (coverFibreIso_origin_eq_nativeFibreIso_aux hn M ι κ hκ D obj hθ q' hq' hc h₀ objIso₁ h₁).symm
  have hlc := nativeFibreIso_comparisonLocallyConstant_aux hn M ι κ D q' hhol hc φ hφ hΦ
  have hmark := G34PaperModuliU4cCanonical.transportedMarking_eq_id_of_locallyConstant
    (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
    (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin) φ _ hβ hφ hlc m
  have hplane := ((G34PaperModuliU4cLocus.transportedLatticeHodgeIso_iff (Over.mk (ι ≫ πH))
    (b1_baseChange (M.family hn) κ.left) q' (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso₁ origin) φ hφ hΦ m
    (hP m) LinearMap.id).mp ⟨_, hmark⟩).2.2
  simpa only [LinearMap.baseChange_id, Submodule.map_id] using hplane

/-- Identify a map into fine moduli from isomorphisms of the objects classified at each point.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 148–150, checked against source);
FLT port at `6e837e75`, `PolarisedAbelianScheme.Satisfying.IsFineModuli.pt_iso`. -/
def classifyingMap_eq_of_fibreIso_target (Z : Type*) : Prop :=
  ∀ {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    {M : Scheme.{0}} {πM : M ⟶ CSpec}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt →
    ∀ (obj : Z → PolarisedAbelianScheme.Satisfying g d n Q ℂ) (c : Z → ComplexPoint (Over.mk πM)),
      (∀ m, ∃ X : PolarisedAbelianScheme.Satisfying g d n Q ℂ,
        (c m).left = (pt ℂ (𝟙 _) X).1 ∧ PolarisedAbelianScheme.Satisfying.Iso X (obj m)) →
      c = fun m ↦ Over.homMk (pt ℂ (𝟙 _) (obj m)).1 (pt ℂ (𝟙 _) (obj m)).2

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginSteps

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginSteps.pointedReMarking_at_cover_of_hodgeOrigin_aux

end
