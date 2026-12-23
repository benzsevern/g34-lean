module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperContinuedMarkingDefs
public import HodgeLean.Foundations.Library.Families.RelativePolarizationFibreFactorsDefs
import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyPolarizationSteps
import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
import HodgeLean.Foundations.Library.Families.AbelianPeriodSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperPresentingTransport
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperFamilyInversion
import HodgeLean.Foundations.Library.Families.SymmetricFlatLineInversionDefs
import HodgeLean.Foundations.Library.Families.SymmetricFlatLineInversionProofs
import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationDefs
import HodgeLean.Foundations.Library.Families.RelativeNormalizedInversion
import HodgeLean.Foundations.Library.Families.RelativePolarizationHalfPeriod
import HodgeLean.Foundations.Library.Families.RelativePolarizationContinuity
import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps
import HodgeLean.Foundations.Library.Families.ModulesHomGlue
import HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointed
import HodgeLean.Foundations.Library.Families.FlatLineCoordinates
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools
import HodgeLean.Foundations.GeometricIntegralityC
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.BaseScalarActions
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismSteps
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionLineEndomorphisms
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismPullback
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActionSections
import HodgeLean.Foundations.Program.TorusAlgebraization
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_pullback_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isReduced_of_smooth_over_field
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace

/-! # Proofs for continuing a paper-fibre marking -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperContinuedMarking

open G34PaperHmwc G34PaperLocalMarkedPeriod G34PaperQuotient G34PaperModuli

local notation "I" => ((Fin 4 ⊕ Fin 4) × Fin 2)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E" => weil_period_E (weil_period_diag 3 1)
local notation "O" => QuadraticAlgebra ℤ (-3) 0

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

open HodgeLean.Foundations.Library.Families SatisfyingUniversalFamily
  G34PaperModuliA2W G34HModForgetFrameCarrier in
set_option maxHeartbeats 400000 in
private theorem descendedLine_fibreComparison {n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n) :
    ∃ L : Line (M.family hn).total.left,
      ∀ X : PolarisedAbelianScheme.Satisfying 8 (G34PaperModuliA2W.g34N + 1) n
          (PolarisedAbelianScheme.ThetaTypeLocally G34PaperModuliA2W.g34Delta) ℂ,
        let q := (M.pt ℂ (𝟙 _) X).1
        let e := M.testIso hn ℂ (𝟙 _) X
        Nonempty ((Scheme.Modules.pullback (pullback.fst (M.family hn).total.hom q)).obj L.module ≅
          (Scheme.Modules.pullback e.hom.left).obj X.val.pol) := by
  let hQ := thetaTypeLocally_stable (N := g34N) (n := n) g34Delta
  let hn' : IsUnit ((n : ℕ) : ℂ) := isUnit_natCast_of_three_le hn
  let A := M.fine.gluedFamily hn hQ hn'
  obtain ⟨N, hN, hloc⟩ := exists_isInvertible_locIsoOnBase_piece hn hQ hn' M.fine
  let L : Line A.total.left := ⟨N, fun x ↦ by
    obtain ⟨U, hx, ⟨α⟩⟩ := hN.exists_trivialization x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app N ≪≫ α⟩⟩⟩
  refine ⟨L, ?_⟩
  intro X
  let q := (M.pt ℂ (𝟙 _) X).1
  let e := M.fine.gluedFamily_fibreIso hn hQ hn' ℂ (𝟙 _) X
  let o : Spec ↧ℂ := (default : PrimeSpectrum ℂ)
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (q o)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec q U (by
    rintro _ ⟨z, rfl⟩
    have hz : (show PrimeSpectrum ℂ from z) = o := Subsingleton.elim _ _
    exact hz.symm ▸ hU)
  have hId : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 (Spec ↧ℂ) := by
    simp only [CommRingCat.ofHom_id, Spec.map_id]
  have hspec := (M.fine.gluedFamily_fibreIso_spec hn hQ hn' ℂ (𝟙 _) X).1
  obtain ⟨f, ⟨hsq, _, _, hpol⟩, hproj⟩ := hspec ℂ (RingHom.id ℂ) U ψ
    (by simpa only [hId, Category.id_comp] using hψ) X.val
    ((PolarisedAbelianScheme.IsPullback.congr_and_id (S' := ℂ)).2 X.val) (𝟙 X.val.A)
    ((isLocalPullbackHom_id X.val).congr_base hId.symm)
  let i := colimit.ι (gluingData hn hQ hn' M.fine).functor U
  let p := pullback.fst A.total.hom q
  have hp : e.inv.left ≫ p = f ≫ i := by
    simp only [Category.id_comp] at hproj
    exact hproj
  have hloc' := Polarisation.LocIsoOnBase.pullback_of_comp_eq X.val.f f _ hsq.w (hloc U)
  obtain ⟨α⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field X.val.f hloc'
  obtain ⟨β⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field X.val.f hpol
  have he : e.hom.left ≫ (f ≫ i) = p := by
    have hcancel : e.hom.left ≫ e.inv.left = 𝟙 _ := congrArg Over.Hom.left e.hom_inv_id
    exact (congrArg (e.hom.left ≫ ·) hp.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hcancel).trans (Category.id_comp p)))
  change Nonempty ((Scheme.Modules.pullback p).obj N ≅
    (Scheme.Modules.pullback e.hom.left).obj X.val.pol)
  exact ⟨(ModulesPullbackTriv.pc e.hom.left (f ≫ i) p he N).symm ≪≫
    (Scheme.Modules.pullback e.hom.left).mapIso
      (((Scheme.Modules.pullbackComp f i).app N).symm ≪≫ α ≪≫ β)⟩

private theorem paperFibre_baseChange_projection {Y Y' : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme Y.left) (c : Y' ⟶ Y) (x : ComplexPoint Y')
    (q : ComplexPoint Y) (hq : q = x ≫ c) :
    ((b1_complexFiber_baseChangeIso A c x).symm ≪≫
        eqToIso (congrArg (fun p : ComplexPoint Y ↦ (b1_complexFiber A p).total) hq).symm).hom.left ≫
        pullback.fst A.total.hom q.left =
      pullback.fst (b1_baseChange A c.left).total.hom x.left ≫ pullback.fst A.total.hom c.left := by
  subst q
  let f := A.total.hom
  let g := c.left
  let h := x.left
  change ((pullbackLeftPullbackSndIso f g h).hom ≫ 𝟙 _) ≫ pullback.fst f (h ≫ g) =
    pullback.fst (pullback.snd f g) h ≫ pullback.fst f g
  rw [Category.comp_id]
  exact pullbackLeftPullbackSndIso_hom_fst f g h

open HodgeLean.Foundations.Library.Families in
set_option maxHeartbeats 400000 in
private theorem fibreLine_iso_of_baseChange {Y Y' Z : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme Y.left) (c : Y' ⟶ Y) (x : ComplexPoint Y')
    (q : ComplexPoint Y) (hq : q = x ≫ c) (e : (b1_complexFiber A q).total ≅ Z)
    (L : Line A.total.left) (N : Z.left.Modules)
    (h : Nonempty ((fibreLine A L q).module ≅ (Scheme.Modules.pullback e.hom.left).obj N)) :
    Nonempty ((fibreLine (b1_baseChange A c.left)
      (L.pullback (pullback.fst A.total.hom c.left)) x).module ≅
      (Scheme.Modules.pullback (pullbackClassifyingFibreIso c A q x hq e).hom.left).obj N) := by
  obtain ⟨α⟩ := h
  let g := pullback.fst A.total.hom c.left
  let d := (b1_complexFiber_baseChangeIso A c x).symm ≪≫
    eqToIso (congrArg (fun p : ComplexPoint Y ↦ (b1_complexFiber A p).total) hq).symm
  let p := pullback.fst (b1_baseChange A c.left).total.hom x.left
  let pq := pullback.fst A.total.hom q.left
  have hp : d.hom.left ≫ pq = p ≫ g := paperFibre_baseChange_projection A c x q hq
  change Nonempty ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback g).obj L.module) ≅
    (Scheme.Modules.pullback (d.hom.left ≫ e.hom.left)).obj N)
  exact ⟨ModulesPullbackTriv.pc p g (p ≫ g) rfl L.module ≪≫
    (ModulesPullbackTriv.pc d.hom.left pq (p ≫ g) hp L.module).symm ≪≫
    (Scheme.Modules.pullback d.hom.left).mapIso α ≪≫
    (Scheme.Modules.pullbackComp d.hom.left e.hom.left).app N⟩

set_option maxHeartbeats 400000 in
/-- One relative reference line restricts to the pulled-back marked polarization
of every presenting pair over the chart.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
theorem exists_paperReferenceLine_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) :
    ∃ L : Line (K.paperFamily D hn).total.left, ∀ (s : U) (P : PaperFibrePresentation K D s.val),
      Nonempty ((fibreLine (K.paperFamily D hn) L s.val).module ≅
        (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol) := by
  let c := paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over
  let A := M.family hn
  let g := pullback.fst A.total.hom c.left
  obtain ⟨L, hL⟩ := descendedLine_fibreComparison M hn
  refine ⟨L.pullback g, ?_⟩
  intro s P
  let x := s.val
  let u := M.pt ℂ (𝟙 _) P.pair.1
  let q : ComplexPoint (Over.mk M.πM) := Over.homMk u.1 u.2
  have hq : q = x ≫ c := by
    apply Over.OverMorphism.ext
    change u.1 = x.left ≫ ((paperModuliOpens K.ptK D.obj D.thetaType D.w).ι ≫ K.forget)
    rw [← Category.assoc, ← P.classifies]
    exact (K.forget_point ℂ (𝟙 _) P.pair).symm
  let e : (b1_complexFiber A q).total ≅ Over.mk P.pair.1.val.f :=
    show (b1_baseChange A u.1).total ≅ Over.mk P.pair.1.val.f from M.testIso hn ℂ (𝟙 _) P.pair.1
  let comparison := pullbackClassifyingFibreIso c A q x hq e
  have he : comparison.hom.left = (P.fibreIso hn).hom.left := rfl
  obtain ⟨α⟩ := fibreLine_iso_of_baseChange (Y := Over.mk M.πM) (Y' := K.paper D)
    (Z := Over.mk P.pair.1.val.f) A c x q hq e L P.pair.1.val.pol (hL P.pair.1)
  exact ⟨α ≪≫ (Scheme.Modules.pullbackCongr he).app P.pair.1.val.pol⟩

#print axioms exists_paperReferenceLine_aux

open Opposite HodgeLean.Foundations.LefschetzOneOne in
private def transferCharacterCoordinates {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {L M : X.left.Modules} (i : L ≅ M)
    {u : MarkedUniformization X} {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)}
    {χ : AddChar (Fin u.rank → ℤ) ℂ} (h : HasCharacterFactorCoordinates X L u Q χ 1) :
    HasCharacterFactorCoordinates X M u Q χ 1 := by
  let j := (analytifyModules X).mapIso i.symm
  let atOpen (U : Opens (ComplexPoint X)) :=
    (SheafOfModules.evaluation (analyticRing X) (op U)).mapIso j
  let e (U : Opens (ComplexPoint X)) :
      ((analytifyModules X).obj M).val.obj (op U) ≃ₗ[(analyticRing X).obj.obj (op U)]
        ((analytifyModules X).obj L).val.obj (op U) :=
    LinearEquiv.ofBijective (atOpen U).hom.hom (ConcreteCategory.bijective_of_isIso (atOpen U).hom)
  refine ⟨fun U ↦ (e U).toAddEquiv.trans (h.sections U), ?_, ?_⟩
  · intro U V hUV s z
    have hj := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (j.hom.val.naturality (homOfLE hUV).op)) s
    change e V (((analytifyModules X).obj M).val.map (homOfLE hUV).op s) =
      ((analytifyModules X).obj L).val.map (homOfLE hUV).op (e U s) at hj
    change (h.sections V (e V (((analytifyModules X).obj M).val.map (homOfLE hUV).op s))).val z =
      (h.sections U (e U s)).val ⟨z.val, hUV z.2⟩
    rw [hj]
    exact h.restrict hUV (e U s) z
  · intro U g s z
    change (h.sections U (e U (g • s))).val z = _
    rw [(e U).map_smul]
    exact h.smul U g (e U s) z

section ReferenceLineSymmetry

/-! The symmetric whole-base reference line and the seed comparison used for `hFactors`. -/

open GoodReductionJacobian NeronModelInfra
open HodgeLean.Foundations.Library.Families (relTorus_fibreIncl)
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion (fixedLineAction regularInvolutionScalar_isLocallyConstant)
open HodgeLean.Foundations.Library.Families.SymmetricFlatLine (fixedLineActionHasScalar)
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.ComplexRosatiUnits
open HodgeLean.Foundations.Library.Families.ModulesPullbackTriv (pc pc_assoc pc_naturality)
open HodgeLean.Foundations.Library.Families.ModulesHomGlue
  (ph ph_ph ph_congr ph_comp ph_id exists_hom_of_openCover hom_ext_of_openCover)
open Scheme.Modules (pullbackId restrictFunctorIsoPullback)
open scoped BigOperators

/-- Over a reduced affine base of finite type over an algebraically closed field,
isomorphic fibres put the whole base in the closed seesaw locus.
Source: FLT at 6e837e75, `AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback`
(checked against the port), and Atiyah–Macdonald (1969), Cor. 7.10. -/
private theorem affineReferenceLine_seesaw_step {k R : Type} [Field k] [IsAlgClosed k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsReduced R]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hX : AbelianSchemePropertyBundle R f)
    (L N : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hN : Scheme.Modules.IsInvertible N)
    (hFibre : ∀ φ : R →ₐ[k] k,
      let r := Spec.map (CommRingCat.ofHom φ.toRingHom)
      Nonempty ((Scheme.Modules.pullback (pullback.fst f r)).obj L ≅
        (Scheme.Modules.pullback (pullback.fst f r)).obj N)) :
    Polarisation.LocIsoOnBase f L N := by
  obtain ⟨Z, j, hj, hjfp, hZ⟩ :=
    hX.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback G L N hL hN
  let : IsClosedImmersion j := hj
  let : LocallyOfFinitePresentation j := hjfp
  obtain ⟨Iz, _, hI⟩ :=
    HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps.exists_ideal_fg_of_isClosedImmersion j
  have hmap (φ : R →ₐ[k] k) : Iz.map φ.toRingHom = ⊥ := by
    let r := Spec.map (CommRingCat.ofHom φ.toRingHom)
    obtain ⟨e⟩ := hFibre φ
    exact (hI k φ.toRingHom).1 ((hZ k φ.toRingHom (pullback.fst f r)
      (IsPullback.of_hasPullback f r)).2
      (HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily.locIsoOnBase_of_iso
        (pullback.snd f r) e))
  have hzero : Iz = ⊥ := by
    refine le_antisymm (fun a ha ↦ ?_) bot_le
    apply Ideal.mem_bot.mpr
    apply HodgeLean.Foundations.spec_g3b_eq_zero_of_forall_algHom (k := k)
    intro φ
    have hmem := Ideal.mem_map_of_mem φ.toRingHom ha
    rw [hmap φ] at hmem
    exact Ideal.mem_bot.mp hmem
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id R)) = 𝟙 _ :=
    Spec.map_id (CommRingCat.of R)
  have hp : IsPullback (𝟙 X) f f (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
    rw [hid]
    exact IsPullback.of_horiz_isIso ⟨(Category.id_comp f).trans (Category.comp_id f).symm⟩
  have hIdMap : Iz.map (RingHom.id R) = ⊥ := by
    rw [hzero, Ideal.map_bot]
  have hloc := (hZ R (RingHom.id R) (𝟙 X) hp).1 ((hI R (RingHom.id R)).2 hIdMap)
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hloc x
  let F := Scheme.Modules.pullback (f ⁻¹ᵁ U).ι
  exact ⟨U, hx, ⟨(F.mapIso ((Scheme.Modules.pullbackId X).app L)).symm ≪≫
    e ≪≫ F.mapIso ((Scheme.Modules.pullbackId X).app N)⟩⟩

/-- Restrict the whole-base fibre symmetries to an affine chart over `ℂ`.
The affine seesaw criterion supplies local isomorphisms between the restricted
inversion pullback and the restricted reference line.
Source: FLT at 6e837e75, `AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback`
(checked against the port), and Birkenhake–Lange, *Complex Abelian Varieties*,
2nd ed. (2004), Lemma 4.6.3. -/
private theorem paperReferenceLine_affineSymmetry_step
    {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (L : Line A.total.left)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsReduced R]
    (i : Spec (CommRingCat.of R) ⟶ M.left)
    (hi : i ≫ M.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
    (hFibre : ∀ x : ComplexPoint M,
      Nonempty (((Scheme.Modules.pullback ι[(b1_complexFiber A x).total].left).obj
        (fibreLine A L x).module) ≅ (fibreLine A L x).module)) :
    let B := b1_baseChange A i
    let g := pullback.fst A.total.hom i
    Polarisation.LocIsoOnBase B.total.hom
      ((Scheme.Modules.pullback g).obj (L.pullback ι[A.total].left).module)
      ((Scheme.Modules.pullback g).obj L.module) := by
  let B := b1_baseChange A i
  let g := pullback.fst A.total.hom i
  let f := B.total.hom
  let Lneg := L.pullback ι[A.total].left
  let : GrpObj (Over.mk f) := B.group
  let G := relativeGroupLawOfGrpObj R f
  have hBundle : AbelianSchemePropertyBundle R f := by
    refine ⟨B.smooth, B.proper, ?_, ⟨G⟩⟩
    intro s
    let : IsIntegral (f.fiber s) := inferInstance
    rw [← Scheme.Hom.range_fiberι]
    exact isConnected_range (f.fiberι s).continuous
  have hL : Scheme.Modules.IsInvertible L.module := by
    constructor
    intro x
    obtain ⟨U, hx, ⟨e⟩⟩ := L.trivial x
    exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.module).symm ≪≫ e⟩⟩
  have hNeg := Scheme.Modules.IsInvertible.pullback ι[A.total].left hL
  change Polarisation.LocIsoOnBase f ((Scheme.Modules.pullback g).obj Lneg.module)
    ((Scheme.Modules.pullback g).obj L.module)
  apply affineReferenceLine_seesaw_step (k := ℂ) f G hBundle _ _
    (Scheme.Modules.IsInvertible.pullback g hNeg) (Scheme.Modules.IsInvertible.pullback g hL)
  intro φ
  let r := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hφ : CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom φ.toRingHom =
      𝟙 (CommRingCat.of ℂ) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext φ.commutes
  have hr : r ≫ i ≫ M.hom = 𝟙 _ := by
    rw [hi]
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = 𝟙 _
    rw [← Spec.map_comp, hφ, Spec.map_id]
  let x : ComplexPoint M := Over.homMk (r ≫ i) ((Category.assoc _ _ _).trans hr)
  let p := pullback.fst f r
  let p0 := pullback.fst A.total.hom x.left
  obtain ⟨d, _, hd⟩ := b1_baseChange_comp_iso A i r
  have hd' : d.hom.left ≫ p0 = p ≫ g := hd
  obtain ⟨e⟩ := hFibre x
  have e' : (fibreLine A Lneg x).module ≅ (fibreLine A L x).module :=
    (Scheme.Modules.pullbackComp p0 ι[A.total].left).app L.module ≪≫
      (Scheme.Modules.pullbackCongr (b1_baseChange_inv_fst A x.left).symm).app L.module ≪≫
      ((Scheme.Modules.pullbackComp ι[(b1_complexFiber A x).total].left p0).app L.module).symm ≪≫ e
  exact ⟨(Scheme.Modules.pullbackComp p g).app Lneg.module ≪≫
    (Scheme.Modules.pullbackCongr hd'.symm).app Lneg.module ≪≫
    ((Scheme.Modules.pullbackComp d.hom.left p0).app Lneg.module).symm ≪≫
    (Scheme.Modules.pullback d.hom.left).mapIso e' ≪≫
    (Scheme.Modules.pullbackComp d.hom.left p0).app L.module ≪≫
    (Scheme.Modules.pullbackCongr hd').app L.module ≪≫
    ((Scheme.Modules.pullbackComp p g).app L.module).symm⟩

/-- On a smooth complex base, fibre symmetry supplies local line isomorphisms
over the entire algebraic base. Each complex affine chart uses the reduced
affine seesaw criterion.
Source: FLT at 6e837e75, `AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback`
(checked against the port), and Birkenhake–Lange, *Complex Abelian Varieties*,
2nd ed. (2004), Lemma 4.6.3. -/
private theorem paperReferenceLine_locallySymmetric_step
    {M : Over (Spec ↧ℂ)} [Smooth M.hom]
    (A : RelativeAbelianScheme M.left) (L : Line A.total.left)
    (hFibre : ∀ x : ComplexPoint M,
      Nonempty (((Scheme.Modules.pullback ι[(b1_complexFiber A x).total].left).obj
        (fibreLine A L x).module) ≅ (fibreLine A L x).module)) :
    Scheme.Modules.LocallyIsoOver A.total.hom (L.pullback ι[A.total].left).module L.module := by
  intro x
  obtain ⟨R, i, hiImm, y, hy⟩ := Scheme.exists_Spec_apply_eq x
  let : IsOpenImmersion i := hiImm
  let φ := Spec.preimage (i ≫ M.hom)
  let : Algebra ℂ R := φ.hom.toAlgebra
  have hi : i ≫ M.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
    (Spec.map_preimage (i ≫ M.hom)).symm
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
    rw [← hi]
    infer_instance
  let : Algebra.FiniteType ℂ R := HasRingHomProperty.Spec_iff.mp hft
  let : _root_.IsReduced R :=
    (affine_isReduced_iff R).mp (isReduced_of_smooth_over_field (g := i ≫ M.hom) inferInstance)
  obtain ⟨V, hyV, ⟨e⟩⟩ := paperReferenceLine_affineSymmetry_step A L i hi hFibre y
  let f := A.total.hom
  let g := pullback.fst f i
  let p := pullback.snd f i
  let q := (p ⁻¹ᵁ V).ι
  let j := V.ι ≫ i
  let W := j.opensRange
  have hxW : x ∈ W := by
    change x ∈ Set.range j.base
    exact ⟨⟨y, hyV⟩, hy⟩
  have hsq : IsPullback (p ∣_ V) (q ≫ g) j f :=
    (isPullback_morphismRestrict p V).paste_vert (IsPullback.of_hasPullback f i).flip
  let z := (f ⁻¹ᵁ W).ι
  let t := (f ∣_ W) ≫ j.isoOpensRange.inv
  have ht : t ≫ j = z ≫ f := by
    change ((f ∣_ W) ≫ j.isoOpensRange.inv) ≫ j = _
    rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    exact morphismRestrict_ι f W
  let k := hsq.lift t z ht
  have hk : k ≫ (q ≫ g) = z := hsq.lift_snd t z ht
  let Lneg := (L.pullback ι[A.total].left).module
  let e' := ((Scheme.Modules.pullbackComp q g).app Lneg).symm ≪≫ e ≪≫
    (Scheme.Modules.pullbackComp q g).app L.module
  exact ⟨W, hxW, ⟨(HodgeLean.Foundations.Library.Families.ModulesPullbackTriv.pc k (q ≫ g) z hk Lneg).symm ≪≫
    (Scheme.Modules.pullback k).mapIso e' ≪≫
    HodgeLean.Foundations.Library.Families.ModulesPullbackTriv.pc k (q ≫ g) z hk L.module⟩⟩

/-- An abelian scheme has the same structure functions as its base, on every
affine open.
Source: FLT at 6e837e75, `bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected`
(checked against the port). -/
private theorem paperFamily_pushforwardUnit_isIso {S X : Scheme.{0}} (p : X ⟶ S)
    [IsProper p] [Smooth p] [GeometricallyIntegral p] : IsIso (pushforwardUnit p) := by
  let : GeometricallyConnected p := ⟨fun K _ y W fst snd h ↦ by
    let : IrreducibleSpace W :=
      GeometricallyIrreducible.geometrically_irreducibleSpace (f := p) y fst snd h
    infer_instance⟩
  apply module_isIso_of_affine_app
  intro V
  change Function.Bijective (p.app V.1)
  exact bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected p V.1

/-- On an affine chart the fibre symmetries give the unique isomorphism
of the reference line under inversion whose restriction at zero is the identity.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Lemma 4.6.3 (checked against source), and
`existsUnique_normalizedInversion_of_locIsoOnBase`. -/
private theorem paperReferenceLine_affineNormalizedInversion_step
    {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (L : Line A.total.left)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsReduced R]
    (i : Spec (CommRingCat.of R) ⟶ M.left)
    (hi : i ≫ M.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
    (hFibre : ∀ x : ComplexPoint M,
      Nonempty (((Scheme.Modules.pullback ι[(b1_complexFiber A x).total].left).obj
        (fibreLine A L x).module) ≅ (fibreLine A L x).module)) :
    let B := b1_baseChange A i
    let g := pullback.fst A.total.hom i
    ExistsUnique (fun _ : G34PaperHmwcContinuity.NormalizedInversion
      (L.pullback g) ι[B.total].left η[B.total].left ↦ True) := by
  intro B g
  let f := B.total.hom
  let Lchart := L.pullback g
  let neg := ι[B.total].left
  let z := η[B.total].left
  let L1 := (Scheme.Modules.pullback neg).obj Lchart.module
  let L2 := (Scheme.Modules.pullback g).obj (L.pullback ι[A.total].left).module
  have cmp : L1 ≅ L2 :=
    (Scheme.Modules.pullbackComp neg g).app L.module ≪≫
      (Scheme.Modules.pullbackCongr (b1_baseChange_inv_fst A i)).app L.module ≪≫
      ((Scheme.Modules.pullbackComp g ι[A.total].left).app L.module).symm
  have hLocal : Polarisation.LocIsoOnBase f L1 Lchart.module :=
    (Polarisation.LocIsoOnBase.equivalence f).trans
      (HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily.locIsoOnBase_of_iso f cmp)
      (paperReferenceLine_affineSymmetry_step A L i hi hFibre)
  let : IsIso (pushforwardUnit f) := paperFamily_pushforwardUnit_isIso f
  have hz : z ≫ f = 𝟙 _ := Over.w η[B.total]
  have hneg : neg ≫ f = f := Over.w ι[B.total]
  have hzneg : z ≫ neg = z := congrArg Over.Hom.left (GrpObj.one_inv (G := B.total))
  exact G34PaperHmwcContinuity.existsUnique_normalizedInversion_of_locIsoOnBase
    f Lchart neg hneg z hz hzneg hLocal

/-- An isomorphism of two lines can be normalized to any prescribed isomorphism
on the section. Structure-module descent gives uniqueness.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Lemma 4.6.3 (checked against source), and `baseScalarActionIso` and
`section_line_end_maps_injective`. -/
private theorem paperReferenceLine_normalizeSectionIso_step {S X : Scheme.{0}}
    (p : X ⟶ S) [IsIso (pushforwardUnit p)] (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (L N : Line X) (e : L.module ≅ N.module)
    (ρ : (Scheme.Modules.pullback s).obj L.module ≅ (Scheme.Modules.pullback s).obj N.module) :
    ∃! α : L.module ≅ N.module, (Scheme.Modules.pullback s).mapIso α = ρ := by
  let F := Scheme.Modules.pullback s
  let δ := (F.mapIso e).symm ≪≫ ρ
  obtain ⟨a, ha, _⟩ := existsUnique_scalarActionIso (N.pullback s) δ
  have hscalar : F.mapIso (baseScalarActionIso p N a) = δ := by
    apply Iso.ext
    change F.map (baseScalarActionIso p N a).hom = δ.hom
    unfold baseScalarActionIso
    rw [scalarActionIso_pullback, sectionPullback_unitAutomorphism s p hs, ha]
    rfl
  let α := e ≪≫ baseScalarActionIso p N a
  have hα : F.mapIso α = ρ := by
    apply Iso.ext
    change F.map (e.hom ≫ (baseScalarActionIso p N a).hom) = ρ.hom
    rw [Functor.map_comp]
    change (F.mapIso e).hom ≫ (F.mapIso (baseScalarActionIso p N a)).hom = ρ.hom
    rw [hscalar]
    exact Iso.hom_inv_id_assoc (F.mapIso e) ρ.hom
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  change F.mapIso β = ρ at hβ
  have hEnd : F.map (α.inv ≫ β.hom) = F.map (𝟙 N.module) := by
    rw [F.map_comp, F.map_id N.module]
    change (F.mapIso α).inv ≫ (F.mapIso β).hom = 𝟙 _
    rw [hα, hβ, Iso.inv_hom_id]
  have h := section_line_end_maps_injective s p hs N N.dual N.contraction _ _ hEnd
  apply Iso.ext
  apply (cancel_epi α.inv).mp
  exact h.trans (Iso.inv_hom_id α).symm

/-- A prescribed section isomorphism restricts along a commuting square
of sections by the canonical pullback comparisons.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Lemma 4.6.3 (checked against source), and `ModulesPullbackTriv.pc_naturality`. -/
private theorem paperReferenceLine_normalizedRestriction_step {S X T Y : Scheme}
    (s : S ⟶ X) (t : T ⟶ Y) (g : Y ⟶ X) (i : T ⟶ S) (h : t ≫ g = i ≫ s)
    (L N : X.Modules) (e : L ≅ N)
    (ρ : (Scheme.Modules.pullback s).obj L ≅ (Scheme.Modules.pullback s).obj N)
    (he : (Scheme.Modules.pullback s).mapIso e = ρ) :
    (Scheme.Modules.pullback t).mapIso ((Scheme.Modules.pullback g).mapIso e) =
      pc t g (i ≫ s) h L ≪≫ (pc i s (i ≫ s) rfl L).symm ≪≫
        (Scheme.Modules.pullback i).mapIso ρ ≪≫ pc i s (i ≫ s) rfl N ≪≫
        (pc t g (i ≫ s) h N).symm := by
  let cL := pc t g (i ≫ s) h L
  let cN := pc t g (i ≫ s) h N
  let dL := pc i s (i ≫ s) rfl L
  let dN := pc i s (i ≫ s) rfl N
  have hLeft :
      (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback g).map e.hom) ≫ cN.hom =
        cL.hom ≫ (Scheme.Modules.pullback (i ≫ s)).map e.hom :=
    pc_naturality t g (i ≫ s) h e.hom
  have hRight : (Scheme.Modules.pullback i).map ρ.hom ≫ dN.hom =
      dL.hom ≫ (Scheme.Modules.pullback (i ≫ s)).map e.hom := by
    rw [← he]
    exact pc_naturality i s (i ≫ s) rfl e.hom
  apply Iso.ext
  change (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback g).map e.hom) =
    (cL ≪≫ dL.symm ≪≫ (Scheme.Modules.pullback i).mapIso ρ ≪≫ dN ≪≫ cN.symm).hom
  apply (cancel_mono cN.hom).mp
  rw [hLeft]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, hRight, Iso.inv_hom_id_assoc]

/-- Restrict the zero section to a base open.
Source: Mathlib, `isPullback_morphismRestrict` (checked against source). -/
private def paperReferenceLine_zeroOnOpen {S : Scheme.{0}} (A : RelativeAbelianScheme S)
    (U : S.Opens) : U.toScheme ⟶ (A.total.hom ⁻¹ᵁ U).toScheme :=
  (isPullback_morphismRestrict A.total.hom U).lift (𝟙 _) (U.ι ≫ η[A.total].left)
    (by
      rw [Category.id_comp, Category.assoc, Over.w η[A.total]]
      exact (Category.comp_id U.ι).symm)

/-- The restricted section maps to the original section along the base inclusion. -/
private theorem paperReferenceLine_zeroOnOpen_ι {S : Scheme.{0}} (A : RelativeAbelianScheme S)
    (U : S.Opens) :
    paperReferenceLine_zeroOnOpen A U ≫ (A.total.hom ⁻¹ᵁ U).ι = U.ι ≫ η[A.total].left :=
  (isPullback_morphismRestrict A.total.hom U).lift_snd _ _ _

/-- Isomorphisms inducing the same prescribed zero-section map agree on
every common smaller open of the base.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Lemma 4.6.3 (checked against source), and `section_line_end_maps_injective`
with `ModulesHomGlue.ph_ph`. -/
private theorem paperReferenceLine_normalizedOpenOverlap_step {S : Scheme.{0}}
    (A : RelativeAbelianScheme S) (L N : Line A.total.left)
    (ρ : (Scheme.Modules.pullback η[A.total].left).obj L.module ≅
      (Scheme.Modules.pullback η[A.total].left).obj N.module)
    (U V W : S.Opens) (hWU : W ≤ U) (hWV : W ≤ V)
    (eU : (Scheme.Modules.pullback (A.total.hom ⁻¹ᵁ U).ι).obj L.module ≅
      (Scheme.Modules.pullback (A.total.hom ⁻¹ᵁ U).ι).obj N.module)
    (eV : (Scheme.Modules.pullback (A.total.hom ⁻¹ᵁ V).ι).obj L.module ≅
      (Scheme.Modules.pullback (A.total.hom ⁻¹ᵁ V).ι).obj N.module)
    (hU : ph eU.hom (paperReferenceLine_zeroOnOpen A U)
      (U.ι ≫ η[A.total].left) (U.ι ≫ η[A.total].left)
      (paperReferenceLine_zeroOnOpen_ι A U) (paperReferenceLine_zeroOnOpen_ι A U) =
      ph ρ.hom U.ι (U.ι ≫ η[A.total].left) (U.ι ≫ η[A.total].left) rfl rfl)
    (hV : ph eV.hom (paperReferenceLine_zeroOnOpen A V)
      (V.ι ≫ η[A.total].left) (V.ι ≫ η[A.total].left)
      (paperReferenceLine_zeroOnOpen_ι A V) (paperReferenceLine_zeroOnOpen_ι A V) =
      ph ρ.hom V.ι (V.ι ≫ η[A.total].left) (V.ι ≫ η[A.total].left) rfl rfl) :
    let p := A.total.hom
    ph eU.hom (A.total.left.homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun _ h ↦ hWU h))
      (p ⁻¹ᵁ W).ι (p ⁻¹ᵁ W).ι (Scheme.homOfLE_ι _ _) (Scheme.homOfLE_ι _ _) =
    ph eV.hom (A.total.left.homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ V from fun _ h ↦ hWV h))
      (p ⁻¹ᵁ W).ι (p ⁻¹ᵁ W).ι (Scheme.homOfLE_ι _ _) (Scheme.homOfLE_ι _ _) := by
  intro p
  let z := η[A.total].left
  let zW := paperReferenceLine_zeroOnOpen A W
  let g := (p ⁻¹ᵁ W).ι
  let j := W.ι ≫ z
  let hz := paperReferenceLine_zeroOnOpen_ι A W
  let ρW := pc zW g j hz L.module ≪≫ (pc W.ι z j rfl L.module).symm ≪≫
    (Scheme.Modules.pullback W.ι).mapIso ρ ≪≫ pc W.ι z j rfl N.module ≪≫
    (pc zW g j hz N.module).symm
  have hstep (Z : S.Opens) (hWZ : W ≤ Z)
      (e : (Scheme.Modules.pullback (p ⁻¹ᵁ Z).ι).obj L.module ≅
        (Scheme.Modules.pullback (p ⁻¹ᵁ Z).ι).obj N.module)
      (he : ph e.hom (paperReferenceLine_zeroOnOpen A Z) (Z.ι ≫ z) (Z.ι ≫ z)
        (paperReferenceLine_zeroOnOpen_ι A Z) (paperReferenceLine_zeroOnOpen_ι A Z) =
        ph ρ.hom Z.ι (Z.ι ≫ z) (Z.ι ≫ z) rfl rfl) :
      let q := A.total.left.homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ Z from fun _ h ↦ hWZ h)
      let hq : q ≫ (p ⁻¹ᵁ Z).ι = g := Scheme.homOfLE_ι _ _
      ∃ α : (Scheme.Modules.pullback g).obj L.module ≅ (Scheme.Modules.pullback g).obj N.module,
        α.hom = ph e.hom q g g hq hq ∧ (Scheme.Modules.pullback zW).mapIso α = ρW := by
    intro q hq
    let u := S.homOfLE hWZ
    have hu : u ≫ Z.ι = W.ι := Scheme.homOfLE_ι S hWZ
    let zZ := paperReferenceLine_zeroOnOpen A Z
    have hzZ : zZ ≫ (p ⁻¹ᵁ Z).ι = Z.ι ≫ z := paperReferenceLine_zeroOnOpen_ι A Z
    have hcomm : zW ≫ q = u ≫ zZ := by
      apply (cancel_mono (p ⁻¹ᵁ Z).ι).mp
      rw [Category.assoc, hq, hz, Category.assoc, hzZ, ← Category.assoc, hu]
    have h0 : u ≫ (Z.ι ≫ z) = j := by rw [← Category.assoc, hu]
    have h1 : (zW ≫ q) ≫ (p ⁻¹ᵁ Z).ι = j := by rw [Category.assoc, hq, hz]
    have h2 : (u ≫ zZ) ≫ (p ⁻¹ᵁ Z).ι = j := by rw [Category.assoc, hzZ, h0]
    let α := (pc q (p ⁻¹ᵁ Z).ι g hq L.module).symm ≪≫
      (Scheme.Modules.pullback q).mapIso e ≪≫ pc q (p ⁻¹ᵁ Z).ι g hq N.module
    have hα : α.hom = ph e.hom q g g hq hq := rfl
    have happ : ph α.hom zW j j hz hz = ph ρ.hom W.ι j j rfl rfl := by
      calc
        _ = ph e.hom (zW ≫ q) j j h1 h1 := by
          rw [hα]
          exact ph_ph e.hom q g g hq hq zW j j hz hz h1 h1
        _ = ph e.hom (u ≫ zZ) j j h2 h2 := ph_congr e.hom hcomm j j h1 h1 h2 h2
        _ = ph (ph e.hom zZ (Z.ι ≫ z) (Z.ι ≫ z) hzZ hzZ) u j j h0 h0 :=
          (ph_ph e.hom zZ (Z.ι ≫ z) (Z.ι ≫ z) hzZ hzZ u j j h0 h0 h2 h2).symm
        _ = ph (ph ρ.hom Z.ι (Z.ι ≫ z) (Z.ι ≫ z) rfl rfl) u j j h0 h0 := by rw [he]
        _ = ph ρ.hom W.ι j j rfl rfl :=
          (ph_ph ρ.hom Z.ι (Z.ι ≫ z) (Z.ι ≫ z) rfl rfl u j j h0 h0
            (by rw [hu]) (by rw [hu])).trans
              (ph_congr ρ.hom hu j j (by rw [hu]) (by rw [hu]) rfl rfl)
    refine ⟨α, hα, Iso.ext ?_⟩
    have marked := congrArg (fun a ↦ (pc zW g j hz L.module).hom ≫ a ≫
      (pc zW g j hz N.module).inv) happ
    simpa only [ph, ρW, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using marked
  obtain ⟨α, hα, hnα⟩ := hstep U hWU eU hU
  obtain ⟨β, hβ, hnβ⟩ := hstep V hWV eV hV
  let pW := p ∣_ W
  have hzero : zW ≫ pW = 𝟙 _ := (isPullback_morphismRestrict p W).lift_fst _ _ _
  let : IsIso (pushforwardUnit pW) := paperFamily_pushforwardUnit_isIso pW
  obtain ⟨_, _, hUnique⟩ := paperReferenceLine_normalizeSectionIso_step pW zW hzero
    (L.pullback g) (N.pullback g) α ρW
  exact hα.symm.trans ((congrArg Iso.hom ((hUnique α hnα).trans (hUnique β hnβ).symm)).trans hβ)

/-- Local line isomorphisms over the base of an abelian scheme glue after
prescribing their restriction along the zero section.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Lemma 4.6.3 (checked against source), and `ModulesHomGlue.exists_hom_of_openCover`. -/
private theorem paperReferenceLine_glueSectionIso_step {S : Scheme.{0}}
    (A : RelativeAbelianScheme S) (L N : Line A.total.left)
    (ρ : (Scheme.Modules.pullback η[A.total].left).obj L.module ≅
      (Scheme.Modules.pullback η[A.total].left).obj N.module)
    (hLocal : Scheme.Modules.LocallyIsoOver A.total.hom L.module N.module) :
    Nonempty (L.module ≅ N.module) := by
  let p := A.total.hom
  let z := η[A.total].left
  choose U hU hIso using hLocal
  let g (a : S) := (p ⁻¹ᵁ U a).ι
  let s (a : S) := paperReferenceLine_zeroOnOpen A (U a)
  let j (a : S) := (U a).ι ≫ z
  have hs (a : S) : s a ≫ g a = j a := paperReferenceLine_zeroOnOpen_ι A (U a)
  have hg (x : A.total.left) : ∃ a : S, x ∈ Set.range (g a).base := by
    refine ⟨p.base x, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hU (p.base x)
  have localIso (a : S) :
      ∃ e : (Scheme.Modules.pullback (g a)).obj L.module ≅
        (Scheme.Modules.pullback (g a)).obj N.module,
        ph e.hom (s a) (j a) (j a) (hs a) (hs a) =
          ph ρ.hom (U a).ι (j a) (j a) rfl rfl := by
    let f := p ∣_ (U a)
    let : IsIso (pushforwardUnit f) := paperFamily_pushforwardUnit_isIso f
    have hzero : s a ≫ f = 𝟙 _ := (isPullback_morphismRestrict p (U a)).lift_fst _ _ _
    let ρa := pc (s a) (g a) (j a) (hs a) L.module ≪≫
      (pc (U a).ι z (j a) rfl L.module).symm ≪≫
      (Scheme.Modules.pullback (U a).ι).mapIso ρ ≪≫ pc (U a).ι z (j a) rfl N.module ≪≫
      (pc (s a) (g a) (j a) (hs a) N.module).symm
    obtain ⟨e₀⟩ := hIso a
    obtain ⟨e, hₑ, _⟩ := paperReferenceLine_normalizeSectionIso_step f (s a) hzero
      (L.pullback (g a)) (N.pullback (g a)) e₀ ρa
    refine ⟨e, ?_⟩
    have he : (Scheme.Modules.pullback (s a)).map e.hom = ρa.hom :=
      congrArg Iso.hom hₑ
    unfold ph
    refine (congrArg (fun u ↦ (pc (s a) (g a) (j a) (hs a) L.module).inv ≫
      u ≫ (pc (s a) (g a) (j a) (hs a) N.module).hom) he).trans ?_
    change (pc (s a) (g a) (j a) (hs a) L.module).inv ≫
        ρa.hom ≫ (pc (s a) (g a) (j a) (hs a) N.module).hom =
      (pc (U a).ι z (j a) rfl L.module).inv ≫
        (Scheme.Modules.pullback (U a).ι).map ρ.hom ≫ (pc (U a).ι z (j a) rfl N.module).hom
    simp only [ρa, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  choose e he using localIso
  have hForward (a b : S) (T : Scheme.{0}) (q : T ⟶ A.total.left)
      (t₁ : T ⟶ (p ⁻¹ᵁ U a).toScheme) (t₂ : T ⟶ (p ⁻¹ᵁ U b).toScheme)
      (h₁ : t₁ ≫ g a = q) (h₂ : t₂ ≫ g b = q) :
      ph (e a).hom t₁ q q h₁ h₁ = ph (e b).hom t₂ q q h₂ h₂ := by
    let W := U a ⊓ U b
    let gW := (p ⁻¹ᵁ W).ι
    let r₁ := A.total.left.homOfLE
      (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U a from fun _ hx ↦ hx.1)
    let r₂ := A.total.left.homOfLE
      (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U b from fun _ hx ↦ hx.2)
    have hr₁ : r₁ ≫ g a = gW := Scheme.homOfLE_ι _ _
    have hr₂ : r₂ ≫ g b = gW := Scheme.homOfLE_ι _ _
    have hRange : Set.range q.base ⊆ Set.range gW.base := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change p.base (q.base x) ∈ U a ∧ p.base (q.base x) ∈ U b
      constructor
      · rw [← h₁]
        exact (t₁.base x).property
      · rw [← h₂]
        exact (t₂.base x).property
    let k := IsOpenImmersion.lift gW q hRange
    have hk : k ≫ gW = q := IsOpenImmersion.lift_fac _ _ _
    have hk₁ : k ≫ r₁ = t₁ := (cancel_mono (g a)).mp (by
      rw [Category.assoc, hr₁, hk, h₁])
    have hk₂ : k ≫ r₂ = t₂ := (cancel_mono (g b)).mp (by
      rw [Category.assoc, hr₂, hk, h₂])
    have hOverlap : ph (e a).hom r₁ gW gW hr₁ hr₁ = ph (e b).hom r₂ gW gW hr₂ hr₂ :=
      paperReferenceLine_normalizedOpenOverlap_step A L N ρ (U a) (U b) W
        inf_le_left inf_le_right (e a) (e b) (he a) (he b)
    calc
      _ = ph (e a).hom (k ≫ r₁) q q (by rw [hk₁, h₁]) (by rw [hk₁, h₁]) :=
        ph_congr (e a).hom hk₁.symm q q h₁ h₁ _ _
      _ = ph (ph (e a).hom r₁ gW gW hr₁ hr₁) k q q hk hk :=
        (ph_ph (e a).hom r₁ gW gW hr₁ hr₁ k q q hk hk
          (by rw [hk₁, h₁]) (by rw [hk₁, h₁])).symm
      _ = ph (ph (e b).hom r₂ gW gW hr₂ hr₂) k q q hk hk := by rw [hOverlap]
      _ = ph (e b).hom (k ≫ r₂) q q (by rw [hk₂, h₂]) (by rw [hk₂, h₂]) :=
        ph_ph (e b).hom r₂ gW gW hr₂ hr₂ k q q hk hk (by rw [hk₂, h₂]) (by rw [hk₂, h₂])
      _ = _ := ph_congr (e b).hom hk₂ q q _ _ h₂ h₂
  have hBackward (a b : S) (T : Scheme.{0}) (q : T ⟶ A.total.left)
      (t₁ : T ⟶ (p ⁻¹ᵁ U a).toScheme) (t₂ : T ⟶ (p ⁻¹ᵁ U b).toScheme)
      (h₁ : t₁ ≫ g a = q) (h₂ : t₂ ≫ g b = q) :
      ph (e a).inv t₁ q q h₁ h₁ = ph (e b).inv t₂ q q h₂ h₂ := by
    let : IsIso (ph (e a).hom t₁ q q h₁ h₁) := by
      unfold ph
      infer_instance
    apply (cancel_epi (ph (e a).hom t₁ q q h₁ h₁)).mp
    calc
      _ = 𝟙 _ := by rw [ph_comp, Iso.hom_inv_id, ph_id]
      _ = ph (e b).hom t₂ q q h₂ h₂ ≫ ph (e b).inv t₂ q q h₂ h₂ := by
        rw [ph_comp, Iso.hom_inv_id, ph_id]
      _ = _ := by rw [hForward a b T q t₁ t₂ h₁ h₂]
  obtain ⟨φ, hφ⟩ := exists_hom_of_openCover g hg L.module N.module
    (fun a ↦ (e a).hom) hForward
  obtain ⟨ψ, hψ⟩ := exists_hom_of_openCover g hg N.module L.module
    (fun a ↦ (e a).inv) hBackward
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · apply hom_ext_of_openCover g hg
    intro a
    rw [Functor.map_comp, hφ, hψ, (Scheme.Modules.pullback (g a)).map_id L.module,
      Iso.hom_inv_id]
  · apply hom_ext_of_openCover g hg
    intro a
    rw [Functor.map_comp, hφ, hψ, (Scheme.Modules.pullback (g a)).map_id N.module,
      Iso.inv_hom_id]

/-- Fibre symmetry supplies the total-space isomorphism used by R1 for the
reference line on the smooth algebraic base.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Lemma 4.6.3 (checked against source), and the affine seesaw and section gluing. -/
private theorem paperReferenceLine_globalSymmetry_step
    {M : Over (Spec ↧ℂ)} [Smooth M.hom]
    (A : RelativeAbelianScheme M.left) (L : Line A.total.left)
    (hFibre : ∀ x : ComplexPoint M,
      Nonempty (((Scheme.Modules.pullback ι[(b1_complexFiber A x).total].left).obj
        (fibreLine A L x).module) ≅ (fibreLine A L x).module)) :
    Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) := by
  let z := η[A.total].left
  let neg := ι[A.total].left
  have hz : z ≫ neg = z := congrArg Over.Hom.left (GrpObj.one_inv (G := A.total))
  exact paperReferenceLine_glueSectionIso_step A (L.pullback neg) L
    (pc z neg z hz L.module) (paperReferenceLine_locallySymmetric_step A L hFibre)

/-- The whole-base reference line has symmetric fibres, via the inversion square
for the canonical presenting isomorphism. Given the whole-base seesaw implication,
the actual reference line has the input required by the normalized inversion supplier.
Source: Severn, G34 v1.5, §2.1, TeX 149–150 (checked against source), and
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3. -/
private theorem paperReferenceLine_seesaw_step {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n) :
    let A := K.paperFamily D hn
    letI : GrpObj A.total := A.group
    (∀ L : Line A.total.left,
      (∀ x : ComplexPoint (K.paper D),
        Nonempty (((Scheme.Modules.pullback ι[paperFibre K D hn x].left).obj
          (fibreLine A L x).module) ≅ (fibreLine A L x).module)) →
      Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module)) →
    ∃ L : Line A.total.left,
      (∀ (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x),
        Nonempty ((fibreLine A L x).module ≅
          (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol)) ∧
      Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) := by
  intro A hSeesaw
  obtain ⟨L, hLine⟩ := exists_paperReferenceLine_aux K D hn (⊤ : Opens (ComplexPoint (K.paper D)))
  have hLine' (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x) :
      Nonempty ((fibreLine A L x).module ≅
        (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol) :=
    hLine ⟨x, trivial⟩ P
  refine ⟨L, hLine', hSeesaw L fun x ↦ ?_⟩
  let incl := (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι
  have hOver : (x.left ≫ incl) ≫ K.πK = 𝟙 _ := by
    rw [Category.assoc]
    exact Over.w x
  obtain ⟨X, hX⟩ := K.fine.pt_surjective ℂ (𝟙 _) ⟨x.left ≫ incl, hOver⟩
  let P : PaperFibrePresentation K D x := ⟨X, congrArg Subtype.val hX⟩
  let f := (P.fibreIso hn).hom.left
  let neg := ι[paperFibre K D hn x].left
  let negP := Polarisation.negMor P.pair.1.val.f P.pair.1.val.L
  let LP := P.pair.1.val.pol
  obtain ⟨e⟩ := hLine' x P
  obtain ⟨s⟩ := nonempty_iso_of_locIsoOnBase_field
    P.pair.1.val.f P.pair.2.symmetric
  have hInversion := G34PaperFamilyFibreComparison.paperFibrePresentation_gluedFamily_inversion
    K D hn x P
  refine ⟨(Scheme.Modules.pullback neg).mapIso e ≪≫
    (Scheme.Modules.pullbackComp neg f).app LP ≪≫
    (Scheme.Modules.pullbackCongr hInversion).app LP ≪≫
    ((Scheme.Modules.pullbackComp f negP).app LP).symm ≪≫
    (Scheme.Modules.pullback f).mapIso s ≪≫ e.symm⟩

/-- The paper reference line from C2 supplies total-space symmetry for the C3
factor comparison, using the canonical inversion square for each presentation.
Source: Severn, G34 v1.5, §2.1, TeX 149–150 (checked against source), and
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3. -/
private theorem paperReferenceLine_symmetricReference_step {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n) [Smooth (K.paper D).hom] :
    let A := K.paperFamily D hn
    ∃ L : Line A.total.left,
      (∀ (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x),
        Nonempty ((fibreLine A L x).module ≅
          (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol)) ∧
      Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) :=
  paperReferenceLine_seesaw_step K D hn
    (fun L hFibre ↦ paperReferenceLine_globalSymmetry_step (K.paperFamily D hn) L hFibre)

private theorem referenceFibre_isAmpleBySections {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (L : Line (K.paperFamily D hn).total.left)
    (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x)
    (e : (fibreLine (K.paperFamily D hn) L x).module ≅
      (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol) :
    IsAmpleBySections (fibreLine (K.paperFamily D hn) L x).module (paperFibre K D hn x).hom := by
  let c := P.fibreIso hn
  letI := ((Over.forget _).mapIso c).isIso_hom
  have hsq : IsPullback c.hom.left (paperFibre K D hn x).hom P.pair.1.val.f
      (Spec.map (CommRingCat.ofHom (RingHom.id ℂ))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨(Over.w c.hom).trans (Category.comp_id _).symm⟩
  have hVeryAmple := P.pair.1.val.pol_veryAmple.pullback_of_isPullback (RingHom.id ℂ)
    c.hom.left hsq
  obtain ⟨N, presentation, hclosed⟩ := hVeryAmple
  let F := (fibreLine (K.paperFamily D hn) L x).module
  obtain ⟨presentation', hpresentation, _⟩ :=
    presentation.exists_of_iso (e.symm ≪≫ (Scheme.Modules.tensorPowOneIso F).symm)
  exact ⟨1, one_pos, N, presentation', hpresentation ▸ hclosed⟩

/-- The values needed by C3 at the target are determined by those at the seed.
Source: Severn, G34 v1.5, `lem:constancy`, TeX 209–214 (checked against source),
and the imaginary lattice pairing in Birkenhake–Lange (2004), §2.1. -/
private theorem paperReferenceLine_factorValues_step {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) [PreconnectedSpace U]
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom) :
    letI : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom := hP
    ∀ (u : ∀ b : U, MarkedUniformization (paperFibre K D hn b.val))
      (ν : ∀ b : U, Λ ≃+ (Fin (u b).rank → ℤ))
      (Q : ∀ b : U, LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
      (χ : ∀ b : U, AddChar (Fin (u b).rank → ℤ) ℂ),
      (∀ b, b2_IsRiemannForm _ (u b).filtration (Q b)) →
      (∀ l m : Λ, Continuous fun b ↦ b5_H _ (u b).filtration (u b).weightOne (Q b)
        (b5_lattice _ (u b).filtration (ν b l)) (b5_lattice _ (u b).filtration (ν b m))) →
      (∀ l : Λ, IsLocallyConstant fun b ↦ χ b (ν b l) * (b5_chi _ (Q b) (ν b l) : ℂ)) →
      ∀ y b : U,
        (∀ l m : Λ, Q y (ν y l) (ν y m) = 3 * E l m) →
        (∀ l : Λ, χ y (ν y l) * (b5_chi _ (Q y) (ν y l) : ℂ) =
          if lineRefinement l = 0 then 1 else -1) →
        (∀ l m : Λ, Q b (ν b l) (ν b m) = 3 * E l m) ∧
        (∀ l : Λ, χ b (ν b l) * (b5_chi _ (Q b) (ν b l) : ℂ) =
          if lineRefinement l = 0 then 1 else -1) := by
  let : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom := hP
  intro u ν Q χ hQ hH hsign y b hFormSeed hSignSeed
  constructor
  · intro l m
    let q (s : U) : ℤ := Q s (ν s l) (ν s m)
    have hContinuous : Continuous q := by
      apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
      have hIm := Complex.continuous_im.comp (hH l m)
      have hEval := funext fun s ↦
        b5_imaginary_lattice _ (u s).filtration (u s).weightOne (Q s) (hQ s) (ν s l) (ν s m)
      change Continuous (fun s ↦ (Q s (ν s l) (ν s m) : ℝ))
      exact hEval ▸ hIm
    have hConstant : IsLocallyConstant q := (IsLocallyConstant.iff_continuous q).mpr hContinuous
    exact (hConstant.apply_eq_of_preconnectedSpace b y).trans (hFormSeed l m)
  · intro l
    exact ((hsign l).apply_eq_of_preconnectedSpace b y).trans (hSignSeed l)

open HodgeLean.Foundations.LefschetzOneOne (rationalChernClass) in
open HodgeLean.Foundations.LefschetzOneOne.StageTwo (analyticLineClass framePicardMap) in
set_option maxHeartbeats 400000 in
/-- The two marked covers of the actual seed line have the same form and full semicharacter at the
common periods. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3,
Lemma 4.6.3 and Prop. 4.7.2 (checked against source). -/
private theorem paperReferenceLine_seedPairing_step
    (hS2 : ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        (L : Line X.left) (u : MarkedUniformization X)
        (e : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
        (hloop : ∀ v (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (e v)) =
          abelianLatticeLoop X v (t : UnitAddCircle))
        (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
        (hQ : b2_IsRiemannForm _ u.filtration Q) (hχ : ∀ l, ‖χ l‖ = 1)
        (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
        (φ : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
        (hzero : η[X].left ≫ ι[X].left = η[X].left)
        (hnormal : fixedLineAction L ι[X].left η[X].left hzero φ = Iso.refl _)
        (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left)
        (hhalf : p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l))
        (c : ℂ) (hscalar : fixedLineActionHasScalar L ι[X].left p.left hp φ c),
        χ l * (b5_chi _ Q l : ℂ) = c)
    (hS3 : ∀ (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M)
        (L : Line A.total.left),
        letI : GrpObj A.total := A.group
        let F := (b1_complexFiber A σ).total
        let T := equalizer ι[A.total] (𝟙 A.total)
        let j := equalizer.ι ι[A.total] (𝟙 A.total)
        let torsion := Over.mk (T.hom ≫ M.hom)
        let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
          Over.homMk j.left (by
            change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
            rw [← Category.assoc, Over.w j])
        ∀ (φ : (Scheme.Modules.pullback ι[A.total].left).obj L.module ≅ L.module)
          (hzero : η[A.total].left ≫ ι[A.total].left = η[A.total].left)
          (hfixed : j.left ≫ ι[A.total].left = j.left) (a : unit T.left ≅ unit T.left),
          fixedLineAction L ι[A.total].left η[A.total].left hzero φ = Iso.refl _ →
          fixedLineAction L ι[A.total].left j.left hfixed φ =
            scalarActionIso (L.pullback j.left).module a →
          ∀ (x : ComplexPoint torsion) (p : ComplexPoint F),
            Point.map incl x = relTorus_fibreIncl M A σ p →
            ∃ (ψ : (Scheme.Modules.pullback ι[F].left).obj (fibreLine A L σ).module ≅
                (fibreLine A L σ).module)
              (hzeroF : η[F].left ≫ ι[F].left = η[F].left)
              (hp : p.left ≫ ι[F].left = p.left),
              fixedLineAction (fibreLine A L σ) ι[F].left η[F].left hzeroF ψ = Iso.refl _ ∧
              fixedLineActionHasScalar (fibreLine A L σ) ι[F].left p.left hp ψ
                (Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x))
    (hChern : ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        (L : Line X.left) (u : MarkedUniformization X) (e : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
        (hloop : ∀ v (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (e v)) =
          abelianLatticeLoop X v (t : UnitAddCircle))
        (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
        (hQ : b2_IsRiemannForm _ u.filtration Q)
        (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
        (w v : abelianPeriodLattice X),
        bh4_periodPair X w v
            (rationalChernClass X
              (framePicardMap X (analyticLineClass X
                (HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine X L)))) =
          (Q (e w) (e v) : ℚ))
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M)
    (L : Line A.total.left) (hP : IsProjective (b1_complexFiber A σ).total.hom) :
    letI : GrpObj A.total := A.group
    let F := (b1_complexFiber A σ).total
    letI : IsProjective F.hom := hP
    letI : IsIntegral F.left := b1_baseChange_isIntegral_of_field A σ.left
    let T := equalizer ι[A.total] (𝟙 A.total)
    let j := equalizer.ι ι[A.total] (𝟙 A.total)
    let torsion := Over.mk (T.hom ≫ M.hom)
    let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
      Over.homMk j.left (by
        change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
        rw [← Category.assoc, Over.w j])
    Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) →
    ∀ (u₀ u₁ : MarkedUniformization F)
      (e₀ : abelianPeriodLattice F ≃+ (Fin u₀.rank → ℤ))
      (e₁ : abelianPeriodLattice F ≃+ (Fin u₁.rank → ℤ)),
      (∀ v (t : ℝ), u₀.cover ((t : ℂ) • b5_lattice _ u₀.filtration (e₀ v)) =
        abelianLatticeLoop F v (t : UnitAddCircle)) →
      (∀ v (t : ℝ), u₁.cover ((t : ℂ) • b5_lattice _ u₁.filtration (e₁ v)) =
        abelianLatticeLoop F v (t : UnitAddCircle)) →
      ∀ (Q₀ : LinearMap.BilinForm ℤ (Fin u₀.rank → ℤ))
        (Q₁ : LinearMap.BilinForm ℤ (Fin u₁.rank → ℤ))
        (χ₀ : AddChar (Fin u₀.rank → ℤ) ℂ) (χ₁ : AddChar (Fin u₁.rank → ℤ) ℂ),
        b2_IsRiemannForm _ u₀.filtration Q₀ → b2_IsRiemannForm _ u₁.filtration Q₁ →
        (∀ l, ‖χ₀ l‖ = 1) → (∀ l, ‖χ₁ l‖ = 1) →
        HasCharacterFactorCoordinates F (fibreLine A L σ).module u₀ Q₀ χ₀ 1 →
        HasCharacterFactorCoordinates F (fibreLine A L σ).module u₁ Q₁ χ₁ 1 →
        ∀ (w v : abelianPeriodLattice F) (x : ComplexPoint torsion),
          Point.map incl x = relTorus_fibreIncl M A σ
            (u₀.cover ((2 : ℂ)⁻¹ • b5_lattice _ u₀.filtration (e₀ w))) →
          Q₀ (e₀ w) (e₀ v) = Q₁ (e₁ w) (e₁ v) ∧
          χ₀ (e₀ w) * (b5_chi _ Q₀ (e₀ w) : ℂ) =
            χ₁ (e₁ w) * (b5_chi _ Q₁ (e₁ w) : ℂ) := by
  let : GrpObj A.total := A.group
  intro F
  let : IsProjective F.hom := hP
  let : IsIntegral F.left := b1_baseChange_isIntegral_of_field A σ.left
  intro T j torsion incl hsymm u₀ u₁ e₀ e₁ hloop₀ hloop₁
    Q₀ Q₁ χ₀ χ₁ hQ₀ hQ₁ hχ₀ hχ₁ hcoords₀ hcoords₁ w v x hx
  let N := fibreLine A L σ
  have hForm₀ := hChern F N u₀ e₀ hloop₀ Q₀ χ₀ hQ₀ hcoords₀ w v
  have hForm₁ := hChern F N u₁ e₁ hloop₁ Q₁ χ₁ hQ₁ hcoords₁ w v
  constructor
  · exact_mod_cast hForm₀.symm.trans hForm₁
  · let p := u₀.cover ((2 : ℂ)⁻¹ • b5_lattice _ u₀.filtration (e₀ w))
    have hcast : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    have hp₁ : p = u₁.cover ((2 : ℂ)⁻¹ • b5_lattice _ u₁.filtration (e₁ w)) := by
      have h := (hloop₀ w ((2 : ℝ)⁻¹)).trans (hloop₁ w ((2 : ℝ)⁻¹)).symm
      rw [hcast] at h
      exact h
    obtain ⟨_, _, φ, hzero, hfixed, a, hnormal, hscalar, _, _⟩ :=
      relativeSymmetricLine_inversionFixedAction M A L hsymm
    obtain ⟨ψ, hzeroF, hp, hnormalF, hscalarF⟩ :=
      hS3 M A σ L φ hzero hfixed a hnormal hscalar x p hx
    exact (hS2 F N u₀ e₀ hloop₀ Q₀ χ₀ hQ₀ hχ₀ hcoords₀ ψ hzeroF hnormalF
      (e₀ w) p hp rfl _ hscalarF).trans
      (hS2 F N u₁ e₁ hloop₁ Q₁ χ₁ hQ₁ hχ₁ hcoords₁ ψ hzeroF hnormalF
        (e₁ w) p hp hp₁ _ hscalarF).symm

set_option maxHeartbeats 400000 in
/-- At the seed, the continued lattice indexes the seed periods, and the seed
factor chart gives unitary coordinates on the actual reference fibre.
Source: Severn, G34 v1.5, §2.1 and `lem:constancy`, TeX 149–151 and 209–214
(checked against source), and the character factor in Birkenhake–Lange (2004), Thm. 2.2.3. -/
private theorem paperReferenceLine_seedInputs_step {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (L : Line (K.paperFamily D hn).total.left)
    (hLine : Nonempty ((fibreLine (K.paperFamily D hn) L y.val).module ≅
      (Scheme.Modules.pullback (seed.presentation.fibreIso hn).hom.left).obj
        seed.presentation.pair.1.val.pol)) :
    letI := seed.projective
    (∀ l : Λ, continuedLattice K D hn U y seed hP product y l = seed.lattice l) ∧
    (∀ l, ‖seed.character l‖ = 1) ∧
    Nonempty (HasCharacterFactorCoordinates (paperFibre K D hn y.val)
      (fibreLine (K.paperFamily D hn) L y.val).module seed.uniformization
      seed.form seed.character 1) := by
  let : IsProjective (paperFibre K D hn y.val).hom := seed.projective
  obtain ⟨e⟩ := hLine
  obtain ⟨coords⟩ := seed.cubic
  refine ⟨?_, ?_, ⟨transferCharacterCoordinates e.symm coords⟩⟩
  · intro l
    exact (product.lattice y).apply_symm_apply (seed.lattice l)
  · intro j
    have h := congrArg norm (seed.refinement (seed.coordinates.symm j))
    rw [AddEquiv.apply_symm_apply, Complex.norm_mul, Circle.norm_coe, mul_one] at h
    split at h <;> simpa only [norm_one, norm_neg] using h

open HodgeLean.Foundations.LefschetzOneOne (rationalChernClass) in
open HodgeLean.Foundations.LefschetzOneOne.StageTwo (analyticLineClass framePicardMap) in
set_option maxHeartbeats 400000 in
/-- The relative inputs supply the factor goal on the line quantified in C3.
The half-period and Chern pairing hypotheses match the supplier declarations.
Source: Severn, G34 v1.5, `subsec:moduli` and `lem:constancy`, TeX 149–151
and 209–214 (checked against source). -/
private theorem paperReferenceLine_cubicFactors_step {n : ℕ} {M : OrdinaryModel n}
    (hS2 : ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        (L : Line X.left) (u : MarkedUniformization X)
        (e : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
        (hloop : ∀ v (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (e v)) =
          abelianLatticeLoop X v (t : UnitAddCircle))
        (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
        (hQ : b2_IsRiemannForm _ u.filtration Q) (hχ : ∀ l, ‖χ l‖ = 1)
        (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
        (φ : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
        (hzero : η[X].left ≫ ι[X].left = η[X].left)
        (hnormal : fixedLineAction L ι[X].left η[X].left hzero φ = Iso.refl _)
        (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left)
        (hhalf : p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l))
        (c : ℂ) (hscalar : fixedLineActionHasScalar L ι[X].left p.left hp φ c),
        χ l * (b5_chi _ Q l : ℂ) = c)
    (hS3 : ∀ (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M)
        (L : Line A.total.left),
        letI : GrpObj A.total := A.group
        let F := (b1_complexFiber A σ).total
        let T := equalizer ι[A.total] (𝟙 A.total)
        let j := equalizer.ι ι[A.total] (𝟙 A.total)
        let torsion := Over.mk (T.hom ≫ M.hom)
        let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
          Over.homMk j.left (by
            change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
            rw [← Category.assoc, Over.w j])
        ∀ (φ : (Scheme.Modules.pullback ι[A.total].left).obj L.module ≅ L.module)
          (hzero : η[A.total].left ≫ ι[A.total].left = η[A.total].left)
          (hfixed : j.left ≫ ι[A.total].left = j.left) (a : unit T.left ≅ unit T.left),
          fixedLineAction L ι[A.total].left η[A.total].left hzero φ = Iso.refl _ →
          fixedLineAction L ι[A.total].left j.left hfixed φ =
            scalarActionIso (L.pullback j.left).module a →
          ∀ (x : ComplexPoint torsion) (p : ComplexPoint F),
            Point.map incl x = relTorus_fibreIncl M A σ p →
            ∃ (ψ : (Scheme.Modules.pullback ι[F].left).obj (fibreLine A L σ).module ≅
                (fibreLine A L σ).module)
              (hzeroF : η[F].left ≫ ι[F].left = η[F].left)
              (hp : p.left ≫ ι[F].left = p.left),
              fixedLineAction (fibreLine A L σ) ι[F].left η[F].left hzeroF ψ = Iso.refl _ ∧
              fixedLineActionHasScalar (fibreLine A L σ) ι[F].left p.left hp ψ
                (Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x))
    (hChern : ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
        (L : Line X.left) (u : MarkedUniformization X) (e : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
        (hloop : ∀ v (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (e v)) =
          abelianLatticeLoop X v (t : UnitAddCircle))
        (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
        (hQ : b2_IsRiemannForm _ u.filtration Q)
        (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
        (w v : abelianPeriodLattice X),
        bh4_periodPair X w v
            (rationalChernClass X
              (framePicardMap X (analyticLineClass X
                (HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine X L)))) =
          (Q (e w) (e v) : ℚ))
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (U : Opens (ComplexPoint (K.paper D))) [ContractibleSpace U] [T2Space U]
    [ParacompactSpace U] (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hHalfPeriod : relativeSymmetricLine_markedHalfPeriodComparison_target)
    (L : Line (K.paperFamily D hn).total.left)
    (hLine : ∀ (s : U) (P : PaperFibrePresentation K D s.val),
      Nonempty ((fibreLine (K.paperFamily D hn) L s.val).module ≅
        (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol)) :
    letI : ∀ s : U, IsProjective (paperFibre K D hn s.val).hom := hP
    ∀ (u : ∀ s : U, MarkedUniformization (paperFibre K D hn s.val))
      (ν : ∀ s : U, Λ ≃+ (Fin (u s).rank → ℤ)),
      (∀ (s : U) l (t : ℝ),
        (u s).cover ((t : ℂ) • b5_lattice _ (u s).filtration (ν s l)) =
          abelianLatticeLoop (paperFibre K D hn s.val) (continuedLattice K D hn U y seed hP product s l)
            (t : UnitAddCircle)) →
      ∀ (b : U) (P : PaperFibrePresentation K D b.val),
        ∃ (Q : LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
          (χ : AddChar (Fin (u b).rank → ℤ) ℂ),
          b2_IsRiemannForm _ (u b).filtration Q ∧
          Nonempty (HasCharacterFactorCoordinates (paperFibre K D hn b.val)
            (fibreLine (K.paperFamily D hn) L b.val).module (u b) Q χ 1) ∧
          (∀ l m, Q (ν b l) (ν b m) = 3 * E l m) ∧
          ∀ l, χ (ν b l) * (b5_chi _ Q (ν b l) : ℂ) =
            if lineRefinement l = 0 then 1 else -1 := by
  let : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom := hP
  intro u ν hloop b P
  let : IsProjective (paperFibre K D hn y.val).hom := seed.projective
  let A := K.paperFamily D hn
  let : GrpObj A.total := A.group
  obtain ⟨Lref, hRef, hsymm⟩ := paperReferenceLine_symmetricReference_step K D hn
  have hAmp (b : U) : IsAmpleBySections (fibreLine A Lref b.val).module
      (paperFibre K D hn b.val).hom := by
    let incl := (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι
    have hOver : (b.val.left ≫ incl) ≫ K.πK = 𝟙 _ := by
      rw [Category.assoc]
      exact Over.w b.val
    obtain ⟨X, hX⟩ := K.fine.pt_surjective ℂ (𝟙 _) ⟨b.val.left ≫ incl, hOver⟩
    let P : PaperFibrePresentation K D b.val := ⟨X, congrArg Subtype.val hX⟩
    obtain ⟨e⟩ := hRef b.val P
    exact referenceFibre_isAmpleBySections K D hn Lref b.val P e
  let r := seed.lattice.trans (product.lattice y).symm
  let ν' (b : U) := r.symm.trans (ν b)
  have hloops (b : U) (w : abelianPeriodLattice (paperFibre K D hn y.val)) (t : ℝ) :
      (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (ν' b w)) =
        abelianLatticeLoop (paperFibre K D hn b.val) (product.lattice b w)
          (t : UnitAddCircle) := by
    have hIndex : continuedLattice K D hn U y seed hP product b (r.symm w) =
        product.lattice b w :=
      show product.lattice b (r (r.symm w)) = product.lattice b w from
        congrArg (product.lattice b) (r.apply_symm_apply w)
    calc
      _ = abelianLatticeLoop (paperFibre K D hn b.val)
          (continuedLattice K D hn U y seed hP product b (r.symm w)) (t : UnitAddCircle) :=
        hloop b (r.symm w) t
      _ = _ := congrArg (fun v ↦ abelianLatticeLoop (paperFibre K D hn b.val) v
        (t : UnitAddCircle)) hIndex
  obtain ⟨_, _, φ, hzero, hfixed, a, hnormal, hscalar, _, hsq⟩ :=
    relativeSymmetricLine_inversionFixedAction (K.paper D) A Lref hsymm
  obtain ⟨Q, χ, hQ, hχ, hcoords⟩ :=
    relativeAmpleLine_fibreAppellHumbert (K.paper D) A (fun s : U ↦ s.val) Lref hP hAmp u
  obtain ⟨τ, hτ⟩ := relativeMarkedHalfPeriod_lifts (K.paper D) A (fun s : U ↦ s.val)
    hP (paperFibre K D hn y.val) product u ν' hloops
  obtain ⟨hH, hsign⟩ := hHalfPeriod (K.paper D) A (fun s : U ↦ s.val) Lref hP
    (paperFibre K D hn y.val) product u ν' hloops φ hzero hfixed a τ Q χ
    hnormal hscalar hτ hQ hχ hcoords
  have hHermitian (l m : Λ) : Continuous fun s ↦ b5_H _ (u s).filtration (u s).weightOne (Q s)
      (b5_lattice _ (u s).filtration (ν s l)) (b5_lattice _ (u s).filtration (ν s m)) := by
    simpa only [ν', AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using hH (r l) (r m)
  have hSignConstant (l : Λ) : IsLocallyConstant fun s ↦
      χ s (ν s l) * (b5_chi _ (Q s) (ν s l) : ℂ) := by
    have ha := (regularInvolutionScalar_isLocallyConstant _ hsq).1
    have hlift := ha.comp_continuous (τ (r l)).continuous
    have hLocal : IsLocallyConstant fun s ↦
        χ s (ν' s (r l)) * (b5_chi _ (Q s) (ν' s (r l)) : ℂ) := by
      rw [funext (fun s ↦ hsign s (r l))]
      exact hlift
    simpa only [ν', AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using hLocal
  obtain ⟨hSeedLattice, hSeedUnitary, ⟨coordsSeed⟩⟩ :=
    paperReferenceLine_seedInputs_step K D hn U y seed hP product Lref
      (hRef y.val seed.presentation)
  obtain ⟨coordsY⟩ := hcoords y
  let X := paperFibre K D hn y.val
  let e₀ := seed.lattice.symm.trans (ν y)
  let e₁ := seed.lattice.symm.trans seed.coordinates
  have hloop₀ (w : abelianPeriodLattice X) (t : ℝ) :
      (u y).cover ((t : ℂ) • b5_lattice _ (u y).filtration (e₀ w)) =
        abelianLatticeLoop X w (t : UnitAddCircle) := by
    have hIndex : continuedLattice K D hn U y seed hP product y (seed.lattice.symm w) = w :=
      (hSeedLattice (seed.lattice.symm w)).trans (seed.lattice.apply_symm_apply w)
    calc
      _ = abelianLatticeLoop X (continuedLattice K D hn U y seed hP product y
          (seed.lattice.symm w)) (t : UnitAddCircle) := hloop y (seed.lattice.symm w) t
      _ = _ := congrArg (fun v ↦ abelianLatticeLoop X v (t : UnitAddCircle)) hIndex
  have hloop₁ (w : abelianPeriodLattice X) (t : ℝ) :
      seed.uniformization.cover ((t : ℂ) • b5_lattice _ seed.uniformization.filtration (e₁ w)) =
        abelianLatticeLoop X w (t : UnitAddCircle) := by
    simpa only [e₁, AddEquiv.trans_apply, AddEquiv.apply_symm_apply] using
      seed.coverCycles (seed.lattice.symm w) t
  have hSeedValues (l m : Λ) :
      Q y (ν y l) (ν y m) = seed.form (seed.coordinates l) (seed.coordinates m) ∧
      χ y (ν y l) * (b5_chi _ (Q y) (ν y l) : ℂ) =
        seed.character (seed.coordinates l) * (b5_chi _ seed.form (seed.coordinates l) : ℂ) := by
    have hLift := hτ y (r l)
    have hCoord : ν' y (r l) = e₀ (seed.lattice l) :=
      (congrArg (ν y) (r.symm_apply_apply l)).trans
        (congrArg (ν y) (seed.lattice.symm_apply_apply l)).symm
    rw [hCoord] at hLift
    have hPair := paperReferenceLine_seedPairing_step hS2 hS3 hChern (K.paper D) A y.val
      Lref (hP y) hsymm (u y) seed.uniformization e₀ e₁ hloop₀ hloop₁
      (Q y) seed.form (χ y) seed.character (hQ y) seed.riemann (hχ y) hSeedUnitary
      coordsY coordsSeed (seed.lattice l) (seed.lattice m) (τ (r l) y) hLift
    simpa only [e₀, e₁, AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using hPair
  obtain ⟨hForm, hSign⟩ := paperReferenceLine_factorValues_step K D hn U hP
    u ν Q χ hQ hHermitian hSignConstant y b
    (fun l m ↦ (hSeedValues l m).1.trans (seed.polarization l m))
    (fun l ↦ (hSeedValues l l).2.trans (seed.refinement l))
  obtain ⟨eRef⟩ := hRef b.val P
  obtain ⟨eL⟩ := hLine b P
  obtain ⟨coordsB⟩ := hcoords b
  exact ⟨Q b, χ b, hQ b, ⟨transferCharacterCoordinates (eRef ≪≫ eL.symm) coordsB⟩, hForm, hSign⟩

end ReferenceLineSymmetry

set_option maxHeartbeats 400000 in
/-- The actual cubic line has degree-one factors with the form and retained
refinement of the seed in the continued coordinates.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
theorem continuedReferenceLine_cubicFactors_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (U : Opens (ComplexPoint (K.paper D))) [ContractibleSpace U] [T2Space U]
    [ParacompactSpace U] (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hbase : ∀ x, product.fibre y x = x)
    (hmul : ∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z)
    (hHalfPeriod : relativeSymmetricLine_markedHalfPeriodComparison_target)
    (L : Line (K.paperFamily D hn).total.left)
    (hLine : ∀ (s : U) (P : PaperFibrePresentation K D s.val),
      Nonempty ((fibreLine (K.paperFamily D hn) L s.val).module ≅
        (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol)) :
    letI : ∀ s : U, IsProjective (paperFibre K D hn s.val).hom := hP
    ∀ (u : ∀ s : U, MarkedUniformization (paperFibre K D hn s.val))
      (ν : ∀ s : U, Λ ≃+ (Fin (u s).rank → ℤ)),
      (∀ (s : U) l (t : ℝ),
        (u s).cover ((t : ℂ) • b5_lattice _ (u s).filtration (ν s l)) =
          abelianLatticeLoop (paperFibre K D hn s.val) (continuedLattice K D hn U y seed hP product s l)
            (t : UnitAddCircle)) →
      ∀ (b : U) (P : PaperFibrePresentation K D b.val), P.IsSymmetric hn →
        ∃ (Q : LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
          (χ : AddChar (Fin (u b).rank → ℤ) ℂ),
          b2_IsRiemannForm _ (u b).filtration Q ∧
          Nonempty (HasCharacterFactorCoordinates (paperFibre K D hn b.val)
            ((Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol)
            (u b) Q χ 1) ∧
          (∀ l m, Q (ν b l) (ν b m) = 3 * E l m) ∧
          ∀ l, χ (ν b l) * (b5_chi _ Q (ν b l) : ℂ) =
            if lineRefinement l = 0 then 1 else -1 := by
  letI : ∀ s : U, IsProjective (paperFibre K D hn s.val).hom := hP
  intro u ν hloop b P hsymm
  obtain ⟨e⟩ := hLine b P
  have hFactors :
      ∃ (Q : LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
        (χ : AddChar (Fin (u b).rank → ℤ) ℂ),
        b2_IsRiemannForm _ (u b).filtration Q ∧
        Nonempty (HasCharacterFactorCoordinates (paperFibre K D hn b.val)
          (fibreLine (K.paperFamily D hn) L b.val).module (u b) Q χ 1) ∧
        (∀ l m, Q (ν b l) (ν b m) = 3 * E l m) ∧
        ∀ l, χ (ν b l) * (b5_chi _ Q (ν b l) : ℂ) =
          if lineRefinement l = 0 then 1 else -1 :=
    paperReferenceLine_cubicFactors_step
      normalizedInversion_halfPeriodScalar
      normalizedInversion_fibreScalar_of_fixedLift
      chernPairing_of_characterFactorCoordinates
      K D hn U y seed hP product hHalfPeriod L hLine u ν hloop b P
  obtain ⟨Q, χ, hQ, ⟨hχ⟩, hE, href⟩ := hFactors
  exact ⟨Q, χ, hQ, ⟨transferCharacterCoordinates e hχ⟩, hE, href⟩

#print axioms continuedReferenceLine_cubicFactors_aux

open HodgeLean.Topology.RationalSheafComparison (sheafPullback) in
open HodgeLean.RealDefs HodgeLean.Foundations.CupProductOfNatural in
private theorem map_periodLoop_of_mul {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : ComplexPoint X → ComplexPoint Y) (hf : Continuous f)
    (hmul : ∀ x y, f (x * y) = f x * f y)
    (a : abelianPeriodLattice X) (b : abelianPeriodLattice Y)
    (hperiod : ∀ x : HQ Y 1, abelianPeriod X (sheafPullback (TopCat.ofHom ⟨f, hf⟩) 1 x) a =
      abelianPeriod Y x b) (t : UnitAddCircle) :
    f (abelianLatticeLoop X a t) = abelianLatticeLoop Y b t := by
  let g := MonoidHom.mk' f hmul
  have hg : TopCat.ofHom ⟨g, hf⟩ = TopCat.ofHom ⟨f, hf⟩ := rfl
  refine HodgeLean.Foundations.Library.Families.map_abelianLatticeLoop_of_preservesPeriods
    g hf a b (fun x ↦ ?_) t
  rw [sheafPullbackLinear_apply, hg]
  exact hperiod x

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The continued lattice intertwines the order generator and carries the ordered
level basis to the presenting level sections.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
theorem continuedLattice_order_level_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (U : Opens (ComplexPoint (K.paper D))) [ContractibleSpace U] [T2Space U]
    [ParacompactSpace U] (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hbase : ∀ x, product.fibre y x = x)
    (hmul : ∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z)
    (b : U) (P : PaperFibrePresentation K D b.val) :
    let lattice := continuedLattice K D hn U y seed hP product b
    (let j : O := ⟨0, 1⟩
     let a : Over.mk P.pair.1.val.f ⟶ Over.mk P.pair.1.val.f :=
       Over.homMk (P.pair.2.act j) (P.pair.2.act_over j)
     let e := P.fibreIso hn
     RespectsGenerator (fun g t ↦ Point.map (e.hom ≫ a ≫ e.inv) (g t))
       (fun l (t : UnitAddCircle) ↦ abelianLatticeLoop (paperFibre K D hn b.val) (lattice l) t)) ∧
    ∀ i : Fin (2 * 8),
      let e := P.fibreIso hn
      let p := P.pair.1.val.P i
      let l := Pi.basisFun ℤ I (Fintype.equivOfCardEq (by decide) i)
      Point.map e.inv (Over.homMk p.1 p.2) =
        abelianLatticeLoop (paperFibre K D hn b.val) (lattice l) (((n : ℝ)⁻¹ : ℝ) : UnitAddCircle) := by
  let X := paperFibre K D hn y.val
  letI : IsProjective X.hom := seed.projective
  letI : ∀ s : U, IsProjective (paperFibre K D hn s.val).hom := hP
  let transport := product.fibre b
  let lattice := continuedLattice K D hn U y seed hP product b
  have hloop (l : Λ) (t : UnitAddCircle) :
      transport (abelianLatticeLoop X (seed.lattice l) t) =
        abelianLatticeLoop (paperFibre K D hn b.val) (lattice l) t := by
    let w := (product.lattice y).symm (seed.lattice l)
    have h (s : U) : product.fibre s (abelianLatticeLoop X w t) =
        abelianLatticeLoop (paperFibre K D hn s.val) (product.lattice s w) t :=
      map_periodLoop_of_mul (X := X) (Y := paperFibre K D hn s.val) (product.fibre s)
        (product.fibre s).continuous (hmul s) w (product.lattice s w)
        (fun x ↦ product.preservesPeriods s x w) t
    have hy : abelianLatticeLoop X w t = abelianLatticeLoop X (seed.lattice l) t := by
      have hy' := h y
      change product.fibre y (abelianLatticeLoop X w t) =
        abelianLatticeLoop X (product.lattice y w) t at hy'
      simpa only [hbase, w, AddEquiv.apply_symm_apply] using hy'
    exact (congrArg transport hy.symm).trans (h b)
  let j : O := ⟨0, 1⟩
  let seedIso := seed.presentation.fibreIso hn
  let targetIso := P.fibreIso hn
  let seedAct : Over.mk seed.presentation.pair.1.val.f ⟶ Over.mk seed.presentation.pair.1.val.f :=
    Over.homMk (seed.presentation.pair.2.act j) (seed.presentation.pair.2.act_over j)
  let targetAct : Over.mk P.pair.1.val.f ⟶ Over.mk P.pair.1.val.f :=
    Over.homMk (P.pair.2.act j) (P.pair.2.act_over j)
  let seedLevel (i : Fin (2 * 8)) :=
    Point.map seedIso.inv (Over.homMk (seed.presentation.pair.1.val.P i).1 (seed.presentation.pair.1.val.P i).2)
  let targetLevel (i : Fin (2 * 8)) :=
    Point.map targetIso.inv (Over.homMk (P.pair.1.val.P i).1 (P.pair.1.val.P i).2)
  have hPresenting :
      (∀ x, Point.map (targetIso.hom ≫ targetAct ≫ targetIso.inv) (transport x) =
        transport (Point.map (seedIso.hom ≫ seedAct ≫ seedIso.inv) x)) ∧
      (∀ i, targetLevel i = transport (seedLevel i)) := by
    obtain ⟨act, level, hrealizes⟩ :=
      G34PaperPresentingTransport.exists_paperPresentingEvaluation K D hn U
    exact G34PaperPresentingTransport.paperPresenting_transport K D hn U y seed hP product
      hbase hmul act level hrealizes b P
  constructor
  · change ∀ l : Λ, (fun t : UnitAddCircle ↦
        Point.map (targetIso.hom ≫ targetAct ≫ targetIso.inv)
          (abelianLatticeLoop (paperFibre K D hn b.val) (lattice l) t)) =
        (fun t ↦ abelianLatticeLoop (paperFibre K D hn b.val) (lattice (weil_period_omega l)) t)
    intro l
    funext t
    change Point.map (targetIso.hom ≫ targetAct ≫ targetIso.inv)
      (abelianLatticeLoop (paperFibre K D hn b.val) (lattice l) t) =
      abelianLatticeLoop (paperFibre K D hn b.val) (lattice (weil_period_omega l)) t
    rw [← hloop l t, hPresenting.1]
    have hs : Point.map (seedIso.hom ≫ seedAct ≫ seedIso.inv)
        (abelianLatticeLoop X (seed.lattice l) t) =
        abelianLatticeLoop X (seed.lattice (weil_period_omega l)) t := congrFun (seed.order l) t
    exact (congrArg transport hs).trans (hloop _ t)
  · intro i
    exact (hPresenting.2 i).trans ((congrArg transport (seed.level i)).trans (hloop _ _))

#print axioms continuedLattice_order_level_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperContinuedMarking
