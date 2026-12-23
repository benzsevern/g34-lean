module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramed
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcTransport
public import HodgeLean.Adapters.TorusCohomology

/-! # Applications of the framed-field statements (HMWC units P7a, P7b, P8a, P8b)

These read the open core statements of `G34PaperHmwcFramedProofs`, so this module stays off main until they are
filled; the checks without them are in `G34PaperHmwcFramedChecks`.

- `framedLevel_of_comparisonLocallyConstant_at_cover`: the `objIso` of unit P6 feeds P7a (`framedLevel_at_cover`),
  so the cover's identification and `coverFibreIso` agree.
- `prescribedFramedFibres_of_originMatch`: P7a and P7b give a `PrescribedFramedFibres` from a match at `origin`.
- `markedAnalyticCover_of_originMatch`: P7a, P7b, P8 (`exists_prescribedAnalyticGenerators`) and the cover of unit
  P6 (`markedRouteCover_of_comparisonLocallyConstant`) give a `MarkedAnalyticCover`, the consumer of unit P9.
- `prescribedNative_at_origin_ne_zero`: P8b applied at `origin` never gives the zero operator.
- `analyticGenerator_of_universalGenerator`: the two transport steps of the P8a split
  (`transportedGenerator_rosati`, `analyticGenerator_of_transportedRosati`) applied to the universal generator give an
  analytic generator of `X` at every pointed `e` with the cubic match.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.FramedOpenChecks

open G34PaperModuliA2W G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- The `objIso` of unit P6 feeds P7a: if it is pointed and its level points are matched at `origin`, they are
matched everywhere.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354; checked
against source); `comparisonLocallyConstant_at_cover`, `framedLevel_at_cover`. -/
theorem framedLevel_of_comparisonLocallyConstant_at_cover {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (hι : IsClosedImmersion ι)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom] [Smooth (Over.mk (ι ≫ πH)).hom]
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S),
      X.IsThetaAdapted g34Delta g34FrameIndex ↔
        ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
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
    (hiso : ∀ m, Nonempty (Over.mk (obj m).f ≅ ((F).univ m).X)) :
    ∃ objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X,
      (∀ m, FramedZeroAt m (obj m) (objIso m)) →
      (∀ i, FramedLevelAt origin (obj origin) (objIso origin) i) →
      ∀ m i, FramedLevelAt m (obj m) (objIso m) i := by
  obtain ⟨objIso, hlc⟩ := comparisonLocallyConstant_at_cover hn M hH ι hι hιθ κ hκ obj hθ q' hq' hhol hiso
  exact ⟨objIso, fun hzero h0 ↦ framedLevel_at_cover hn M hH ι κ hκ obj hθ q' hq' hhol objIso hzero hlc h0⟩

/-- P7a and P7b: theta-adapted framed fibres along a holomorphic theta lift, with an `objIso` that is pointed, has
locally constant marked comparison and is matched at `origin`, are prescribed framed fibres.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354; checked
against source); `framedLevel_at_cover`, `framedCubic_at_cover`. -/
theorem prescribedFramedFibres_of_originMatch {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    (hlevel0 : ∀ i, FramedLevelAt origin (obj origin) (objIso origin) i)
    (hcubic0 : FramedCubicAt origin (obj origin) (objIso origin)) :
    ∃ D : PrescribedFramedFibres n, D.obj = obj :=
  ⟨⟨obj, hθ, objIso, hzero, framedLevel_at_cover hn M hH ι κ hκ obj hθ q' hq' hhol objIso hzero hlc hlevel0,
    framedCubic_at_cover hn M hH ι κ hκ obj hθ hsym q' hq' hhol objIso hzero hlc hcubic0⟩, rfl⟩

/-- The consumer of unit P9 from an origin match: along a holomorphic theta lift over a smooth theta cover, with
symmetric polarisations and an `objIso` that is pointed, has locally constant marked comparison and is matched at
`origin`, there is a `MarkedAnalyticCover`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141), §2.1 (subsec:moduli, TeX lines 149–150) and §6
(lem:locus, TeX lines 352–354; thm:transfer, TeX lines 369 and 371); checked against source;
`framedLevel_at_cover`, `framedCubic_at_cover`, `exists_prescribedAnalyticGenerators`,
`markedRouteCover_of_comparisonLocallyConstant`. -/
theorem markedAnalyticCover_of_originMatch {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    (hlevel0 : ∀ i, FramedLevelAt origin (obj origin) (objIso origin) i)
    (hcubic0 : FramedCubicAt origin (obj origin) (objIso origin)) :
    Nonempty (MarkedAnalyticCover hn M) := by
  let D : PrescribedFramedFibres n :=
    ⟨obj, hθ, objIso, hzero, framedLevel_at_cover hn M hH ι κ hκ obj hθ q' hq' hhol objIso hzero hlc hlevel0,
      framedCubic_at_cover hn M hH ι κ hκ obj hθ hsym q' hq' hhol objIso hzero hlc hcubic0⟩
  obtain ⟨J⟩ := exists_prescribedAnalyticGenerators D hsym
  have hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ (obj m).toPolarisedAbelianScheme :=
    fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex (obj m) (hθ m)
  obtain ⟨C⟩ : Nonempty (MarkedRouteCover (Over.mk M.πM) (M.family hn) (G34PDBridge.paperClassifyingMap M.pt obj hQ)
      (classifyingFibreIso (M.family hn) (M.testIso hn) obj hQ objIso)) :=
    markedRouteCover_of_comparisonLocallyConstant κ q' hhol.1
      (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι κ hκ obj hQ q' hq') hlc
  exact ⟨⟨D, J, C⟩⟩

/-- P8b at `origin` never yields the zero operator: the native equation of `prescribedNative_of_transportedGenerator`
gives `W.J`, which is nonzero at `origin`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
`prescribedNative_of_transportedGenerator`; `WeilAction.J_sq`, `TorusCohomology.finrank_eq`. -/
theorem prescribedNative_at_origin_ne_zero {n : ℕ} (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ origin).X)
    (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f)) (hj : Continuous j)
    (hJ : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom ((Point.continuousMap e.hom).comp
        ((⟨j, hj⟩ : C(ComplexPoint (Over.mk X.f), ComplexPoint (Over.mk X.f))).comp
          (Point.continuousMap e.inv)))) 1 = ((F).univ origin).W.J)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : Point.map a = j) :
    CupProductOfNatural.sheafPullbackLinear
      (TopCat.ofHom (Point.continuousMap (e.inv ≫ a ≫ e.hom))) 1 ≠ 0 := by
  rw [prescribedNative_of_transportedGenerator origin X e j hj hJ a ha]
  let T := torusCohomology_cupProductOf ((F).univ origin).X
  have hr : 0 < Module.finrank ℚ (HQ ((F).univ origin).X 1) := by
    rw [T.finrank_eq, (boundary_g34_universalFamily.member origin).polarized.dim_eq]
    decide
  have := Module.nontrivial_of_finrank_pos hr
  obtain ⟨v, hv⟩ := exists_ne (0 : HQ ((F).univ origin).X 1)
  intro h
  have hs : ((F).univ origin).W.J (((F).univ origin).W.J v) = (-3 : ℚ) • v :=
    congrArg (fun f : HQ ((F).univ origin).X 1 →ₗ[ℚ] HQ ((F).univ origin).X 1 ↦ f v)
      ((F).univ origin).W.J_sq
  rw [h, LinearMap.zero_apply] at hs
  exact hv ((smul_eq_zero.mp hs.symm).resolve_left (by norm_num))

/-- The P8a split composes: the universal generator at `m`, conjugated by a pointed `e` with the cubic match on a
symmetric `X`, is an analytic generator of `X` (`transportedGenerator_rosati` feeds
`analyticGenerator_of_transportedRosati`).
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
`G34PaperHmwcFramedGenerator.exists_universalGenerator`, `transportedGenerator_rosati`,
`analyticGenerator_of_transportedRosati`. -/
theorem analyticGenerator_of_universalGenerator {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) (hzero : FramedZeroAt m X e) (hcubic : FramedCubicAt m X e)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol) :
    ∃ u : AbelianEnd ((F).univ m).X,
      Nonempty (AnalyticGenerator 4 X.toPolarisedAbelianScheme (Point.map (e.hom ≫ u.hom ≫ e.inv))) := by
  obtain ⟨u, hu⟩ := G34PaperHmwcFramedGenerator.exists_universalGenerator m
  exact ⟨u, analyticGenerator_of_transportedRosati m X e hzero hsym u hu
    (transportedGenerator_rosati m X e hzero hcubic hsym u hu)⟩

-- The two signed-generator steps of the P8a split, evaluated on the universal generator at `origin`.
example {n : ℕ} (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ origin).X)
    (hzero : FramedZeroAt origin X e) (hcubic : FramedCubicAt origin X e)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol) :
    ∃ u : AbelianEnd ((F).univ origin).X,
      Nonempty (AnalyticGenerator 4 X.toPolarisedAbelianScheme (Point.map (e.hom ≫ u.hom ≫ e.inv))) := by
  obtain ⟨u, hu⟩ := G34PaperHmwcFramedGenerator.exists_universalGenerator origin
  have hR := transportedGenerator_rosati origin X e hzero hcubic hsym u hu
  exact ⟨u, analyticGenerator_of_transportedRosati origin X e hzero hsym u hu hR⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.FramedOpenChecks
