module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedGenerator
import HodgeLean.Foundations.Program.WeilSpreadingFrame
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuity
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityChecks

/-! # HMWC (III) path, units P7a, P7b, P8a, P8b: the framed fields and generators (bodies)

Bodies of the statements of `G34PaperHmwcFramed.lean`. Open (proofs): `transportedGenerator_rosati_aux`
and `analyticGenerator_of_transportedRosati_aux` (P8a split: the field `rosati`, and the remaining fields of
`AnalyticGenerator`, for the conjugate by `e` of the universal generator). Filled: `isClopen_framedLevelLocus_aux`
(P7a core, through the units A1–A5 of `G34PaperHmwcContinuity` and the contract `levelCoordinates_feed_clopenLocus`),
`isClopen_framedCubicLocus_aux` (P7b core, departure 2 of the level audit: the retained symmetric line, from the
HMWC continuity units A1–A5 and B1–B6b through the contracts of `G34PaperHmwcContinuityChecks`),
`exists_transportedGenerator_aux` (P8a: the universal generator `exists_universalGenerator` conjugated by `e`),
`framedLevel_at_cover_aux` and `framedCubic_at_cover_aux` (the clopen loci contain `origin`, and `B` is connected),
`prescribedNative_of_transportedGenerator_aux` (P8b) and `exists_prescribedAnalyticGenerators_aux` (P8a and P8b at
every `m`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- A6.1, the level core over a packaged cover: A1 makes the comparison pointed, A3 and A2 give the marked product
and the affine charts along the continuous lift, and A4 with A5 make each level locus a fibre of a locally constant
function (the contract `levelCoordinates_feed_clopenLocus`). -/
private theorem isClopen_framedLevelLocus_of_cover {n : ℕ} {hn : 3 ≤ n}
    (C : G34PaperHmwcContinuity.Cover hn)
    [LocallyOfFiniteType C.base.hom] [Smooth C.base.hom] (hq : Continuous C.lift)
    (hz : ∀ m, FramedZeroAt m (C.obj m) (C.objIso m))
    (hlc : ComparisonLocallyConstant C.base C.family C.lift C.fibreIso) (i : Fin (2 * 8)) :
    IsClopen {m : B | FramedLevelAt m (C.obj m) (C.objIso m) i} := by
  have hp := G34PaperHmwcContinuity.Checks.pointedCover_at_normalizedProduct
    G34PaperHmwcContinuity.pointedCover_multiplication C hz
  obtain ⟨P⟩ := G34PaperHmwcContinuity.Checks.normalizedMarkedProduct_at_level
    G34PaperHmwcContinuity.exists_normalizedMarkedProduct C hq hp
  exact G34PaperHmwcContinuity.Checks.levelCoordinates_feed_clopenLocus
    G34PaperHmwcContinuity.levelCoordinates_isLocallyConstant
    G34PaperHmwcContinuity.prescribedLevelCoordinates_of_comparison C P
    (G34PaperHmwcContinuity.Checks.classifiedAffineFamily_at_levelAndChern
      G34PaperHmwcContinuity.exists_classifiedAffineFamily C hq) hp hlc i

/-- P7a core: along a holomorphic theta lift `q'` over a smooth theta cover, if `objIso` is pointed and the marked
comparison of the cover's identifications is locally constant for every normalized trivializing transport, then for
every `i` the locus of `m` where `objIso m` carries the `i`-th level point of `obj m` to its theta value is clopen.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150: the universal abelian scheme with its level structure) and §6,
Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of Thm. thm:transfer (TeX line 369: the trivial flat bundle over
the simply connected polydisc); all checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), §1.1 (torsion points of `V/Λ` are `n⁻¹Λ/Λ`; citation not checked against the text). -/
theorem isClopen_framedLevelLocus_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom] [Smooth (Over.mk (ι ≫ πH)).hom]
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
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (hzero : ∀ m, FramedZeroAt m (obj m) (objIso m))
    (hlc : ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso))
    (i : Fin (2 * 8)) :
    IsClopen {m : B | FramedLevelAt m (obj m) (objIso m) i} := by
  exact isClopen_framedLevelLocus_of_cover (hn := hn)
    (C := ⟨M, H, πH, ptH, hH, Hθ, ι, κ, hκ, obj, hθ, q', hq', objIso⟩) hhol.1 hzero hlc i

/-- P7a, the field `level`: under the hypotheses of `isClopen_framedLevelLocus_aux`, if the level points are matched
at `origin`, they are matched at every `m`, because `B` is connected.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of
Thm. thm:transfer (TeX line 369); all checked against source. Mathlib `IsClopen.eq_univ`. -/
theorem framedLevel_at_cover_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom] [Smooth (Over.mk (ι ≫ πH)).hom]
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
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (hzero : ∀ m, FramedZeroAt m (obj m) (objIso m))
    (hlc : ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso))
    (h0 : ∀ i, FramedLevelAt origin (obj origin) (objIso origin) i) :
    ∀ m i, FramedLevelAt m (obj m) (objIso m) i := by
  have := wtr_domain_simplyConnectedSpace 4
  intro m i
  have huniv := (isClopen_framedLevelLocus_aux hn M hH ι κ hκ obj hθ q' hq' hhol objIso hzero hlc i).eq_univ
    ⟨origin, h0 i⟩
  have hm : m ∈ {m : B | FramedLevelAt m (obj m) (objIso m) i} := huniv ▸ Set.mem_univ m
  exact hm

/-- P8b, the field `native` at one point: if the transport by `e` of a continuous `j` acts on degree-one rational
cohomology by `((F).univ m).W.J`, then so does the conjugate by `e` of every morphism `a` with `Point.map a = j`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source); field `native` of
`PrescribedAnalyticGenerators`; `Point.continuousMap` of a composite. -/
theorem prescribedNative_of_transportedGenerator_aux {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f)) (hj : Continuous j)
    (hJ : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom ((Point.continuousMap e.hom).comp
        ((⟨j, hj⟩ : C(ComplexPoint (Over.mk X.f), ComplexPoint (Over.mk X.f))).comp
          (Point.continuousMap e.inv)))) 1 = ((F).univ m).W.J)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : Point.map a = j) :
    CupProductOfNatural.sheafPullbackLinear
      (TopCat.ofHom (Point.continuousMap (e.inv ≫ a ≫ e.hom))) 1 = ((F).univ m).W.J := by
  subst ha
  have hmap : Point.continuousMap (e.inv ≫ a ≫ e.hom) = (Point.continuousMap e.hom).comp
      ((⟨Point.map a, hj⟩ : C(ComplexPoint (Over.mk X.f), ComplexPoint (Over.mk X.f))).comp
        (Point.continuousMap e.inv)) :=
    ContinuousMap.ext fun z ↦ (Category.assoc z e.inv (a ≫ e.hom)).symm.trans
      (Category.assoc (z ≫ e.inv) a e.hom).symm
  rw [hmap]
  exact hJ

section CoverHelpers

open G34PaperHmwcContinuity TopologicalSpace
open scoped CategoryTheory.MonObj

/-- On a cover with a continuous lift, a pointed comparison, a marked product with graph transport and symmetric
polarisations, every point has an affine chart whose symmetric restriction carries a half-period action (A2, then
the B3a and B3b assemblies through `finiteEtaleHalfPeriodAction_at_symmetricChart`). -/
private theorem exists_halfPeriodActionCharts_of_cover {n : ℕ} {hn : 3 ≤ n} (C : Cover hn)
    [LocallyOfFiniteType C.base.hom] (hq : Continuous C.lift) (P : MarkedProduct C)
    (hp : ∀ m, IsMonHom (C.fibreIso m).hom) (hP : GraphTransport C P)
    (hsym : ∀ m, Polarisation.IsSymmetric (C.obj m).f (C.obj m).L (C.obj m).pol) :
    ∀ m : B, ∃ (U : Opens B) (_ : m ∈ U) (D : AffineFamily C U) (E : SymmetricFamily D),
      Nonempty (HalfPeriodAction E) := by
  intro m
  obtain ⟨U, hmU, ⟨D⟩⟩ := exists_classifiedAffineFamily C hq m
  obtain ⟨E, hE⟩ := Checks.finiteEtaleHalfPeriodAction_at_symmetricChart
    exists_normalizedSymmetricFamily exists_finiteEtaleHalfPeriodAction C P hp hP D
    (fun w ↦ hsym w.val)
  exact ⟨U, hmU, D, E, hE⟩

/-- The cubic locus of a cover is clopen: A1 makes the comparison pointed, A3 gives the marked product, A5 its graph
transport; B1 and B2 give the locally constant Chern test, and B4, B5 and B6 the sign test on the half-period
charts of `exists_halfPeriodActionCharts_of_cover`. -/
private theorem isClopen_framedCubicLocus_of_cover {n : ℕ} {hn : 3 ≤ n} (C : Cover hn)
    [LocallyOfFiniteType C.base.hom] [Smooth C.base.hom] (hq : Continuous C.lift)
    (hz : ∀ m, FramedZeroAt m (C.obj m) (C.objIso m))
    (hlc : ComparisonLocallyConstant C.base C.family C.lift C.fibreIso)
    (hsym : ∀ m, Polarisation.IsSymmetric (C.obj m).f (C.obj m).L (C.obj m).pol) :
    IsClopen {m : B | FramedCubicAt m (C.obj m) (C.objIso m)} := by
  have hp : ∀ m, IsMonHom (C.fibreIso m).hom := (pointedCover_multiplication C hz).1
  obtain ⟨P⟩ := exists_normalizedMarkedProduct C hq hp
  have hP : GraphTransport C P := (prescribedLevelCoordinates_of_comparison C P hp hlc).1
  exact Checks.signs_feed_cubicLocus framedCubicAt_iff_chernPairing_and_signs
    exists_locallyConstantTransportedSigns graphCubicLine_halfPeriodActions
    graphCubicSigns_isLocallyConstant C hp
    (exists_halfPeriodActionCharts_of_cover C hq P hp hP hsym)
    (Checks.chernPairings_feed_cubicLocus transportedChernPairing_isLocallyConstant
      graphCubicLine_chernPairing C P (exists_classifiedAffineFamily C hq) hP)

end CoverHelpers

/-- P7b core: under the hypotheses of `isClopen_framedLevelLocus_aux`, with symmetric polarisations on the framed
fibres, the locus of `m` where `objIso m` carries the polarisation of `obj m` to the cubic chart line is clopen.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of
Thm. thm:transfer (TeX line 369); all checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), §4.6 (symmetric line bundles with a given class form a torsor under the 2-torsion points; citation not
checked against the text). -/
theorem isClopen_framedCubicLocus_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom] [Smooth (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (hsym : ∀ m, Polarisation.IsSymmetric (obj m).f (obj m).L (obj m).pol)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (hzero : ∀ m, FramedZeroAt m (obj m) (objIso m))
    (hlc : ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso)) :
    IsClopen {m : B | FramedCubicAt m (obj m) (objIso m)} := by
  exact isClopen_framedCubicLocus_of_cover (hn := hn)
    (C := ⟨M, H, πH, ptH, hH, Hθ, ι, κ, hκ, obj, hθ, q', hq', objIso⟩) hhol.1 hzero hlc hsym

/-- P7b, the field `cubic`: under the hypotheses of `isClopen_framedCubicLocus_aux`, if the cubic line is matched at
`origin`, it is matched at every `m`, because `B` is connected.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of
Thm. thm:transfer (TeX line 369); all checked against source. Mathlib `IsClopen.eq_univ`. -/
theorem framedCubic_at_cover_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom] [Smooth (Over.mk (ι ≫ πH)).hom]
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex)
    (hsym : ∀ m, Polarisation.IsSymmetric (obj m).f (obj m).L (obj m).pol)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q')
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (hzero : ∀ m, FramedZeroAt m (obj m) (objIso m))
    (hlc : ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
      (coverFibreIso hn M ι κ hκ obj hθ q' hq' objIso))
    (h0 : FramedCubicAt origin (obj origin) (objIso origin)) :
    ∀ m, FramedCubicAt m (obj m) (objIso m) := by
  have := wtr_domain_simplyConnectedSpace 4
  intro m
  have huniv := (isClopen_framedCubicLocus_aux hn M hH ι κ hκ obj hθ hsym q' hq' hhol objIso hzero
    hlc).eq_univ ⟨origin, h0⟩
  have hm : m ∈ {m : B | FramedCubicAt m (obj m) (objIso m)} := huniv ▸ Set.mem_univ m
  exact hm

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedProofs
