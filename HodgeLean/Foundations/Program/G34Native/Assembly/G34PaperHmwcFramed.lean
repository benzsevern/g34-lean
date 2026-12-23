module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedTransportProofs

/-! # HMWC (III) path, units P7a, P7b, P8a, P8b: the framed fields and generators

Statements for the fields `framed : PrescribedFramedFibres n` and `generators : PrescribedAnalyticGenerators
framed` of `MarkedAnalyticCover` (`G34PaperHmwcMarkedRoute.lean`), consumed by
`G34PaperHmwcProofs.exists_markedAnalyticCover_aux`.

- P7a `isClopen_framedLevelLocus` (core) and `framedLevel_at_cover` (the field `level` from a match at `origin`).
- P8a `exists_transportedGenerator`: the fields `map`, `data` at one point, from the universal generator
  (`G34PaperHmwcFramedGenerator.exists_universalGenerator`) and its two transport steps
  `transportedGenerator_rosati` (the field `rosati`) and `analyticGenerator_of_transportedRosati` (the other fields).
- P8b `prescribedNative_of_transportedGenerator`: the field `native` at one point, from P8a's cohomology equation.
- `exists_prescribedAnalyticGenerators`: P8a and P8b at every point, the field `generators`.
- P7b `isClopen_framedCubicLocus` (core, the retained symmetric line of departure 2) and `framedCubic_at_cover`
  (the field `cubic` from a match at `origin`).

Scope: implication from the three core statements (open in `G34PaperHmwcFramedProofs`) to the fields `level`,
`cubic` and `generators`, along a holomorphic theta lift over a smooth theta cover with an `objIso` that is pointed
and has locally constant marked comparison (unit P6). Not claimed: the existence of an `objIso` that is also matched
at `origin` (U4c-2 fixes `objIso origin` but not its level points or line), symmetry of the polarisations of the
framed fibres, or the field `zero` from U4c's pointedness. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuliA2W G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- P7a core: along a holomorphic theta lift `q'` over a smooth theta cover, if `objIso` is pointed and the marked
comparison of the cover's identifications is locally constant for every normalized trivializing transport, then for
every `i` the locus of `m` where `objIso m` carries the `i`-th level point of `obj m` to its theta value is clopen.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150: the universal abelian scheme with its level structure) and §6,
Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of Thm. thm:transfer (TeX line 369: the trivial flat bundle over
the simply connected polydisc); all checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), §1.1 (torsion points of `V/Λ` are `n⁻¹Λ/Λ`; citation not checked against the text). -/
theorem isClopen_framedLevelLocus {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    IsClopen {m : B | FramedLevelAt m (obj m) (objIso m) i} :=
  G34PaperHmwcFramedProofs.isClopen_framedLevelLocus_aux hn M hH ι κ hκ obj hθ q' hq' hhol objIso hzero hlc i

/-- P7a, the field `level`: under the hypotheses of `isClopen_framedLevelLocus`, if the level points are matched
at `origin`, they are matched at every `m`, because `B` is connected.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of
Thm. thm:transfer (TeX line 369); all checked against source. Mathlib `IsClopen.eq_univ`. -/
theorem framedLevel_at_cover {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    ∀ m i, FramedLevelAt m (obj m) (objIso m) i :=
  G34PaperHmwcFramedProofs.framedLevel_at_cover_aux hn M hH ι κ hκ obj hθ q' hq' hhol objIso hzero hlc h0

/-- P8a, the field `rosati` for the transported universal generator: if `e` is pointed, carries the polarisation of
`X` to the cubic chart line, the polarisation of `X` is symmetric, and `u` is an endomorphism of the universal fibre
acting on degree-one rational cohomology by `((F).univ m).W.J`, then every morphism `a` acting on points as
`e.hom ≫ u.hom ≫ e.inv` satisfies the signed Rosati line comparison on the Mumford line of `X`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150);
checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §5.1 (Rosati involution)
and §2.5 (normalized line bundles on a product; citation not checked against the text). -/
theorem transportedGenerator_rosati {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) (hzero : FramedZeroAt m X e) (hcubic : FramedCubicAt m X e)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol) (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J) :
    ∀ a : Over.mk X.f ⟶ Over.mk X.f, Point.map a = Point.map (e.hom ≫ u.hom ≫ e.inv) →
      ∀ positive : Bool,
        Nonempty (HodgeLean.Foundations.Library.Analytic.AnalyticLineComparison
          (Over.mk (CategoryTheory.Limits.pullback.fst X.f X.f ≫ X.f))
          (rosatiSecondLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a positive))
          (rosatiFirstLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a (!positive)))) :=
  G34PaperHmwcFramedProofs.transportedGenerator_rosati_aux m X e hzero hcubic hsym u hu

/-- P8a, the remaining fields: if `e` is pointed, the polarisation of `X` is symmetric, `u` is an endomorphism of
the universal fibre acting on degree-one rational cohomology by `((F).univ m).W.J`, and the signed Rosati line
comparison holds for the conjugate `e.hom ≫ u.hom ≫ e.inv`, then this conjugate acts on the points of `X` as an
analytic generator of signature `4`. Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1
(subsec:moduli, TeX lines 149–150); checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §1.2 (analytic and rational representations) and §1.4 (a pointed holomorphic map of complex tori is a
homomorphism); citation not checked against the text. -/
theorem analyticGenerator_of_transportedRosati {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hzero : FramedZeroAt m X e) (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J)
    (hR : ∀ a : Over.mk X.f ⟶ Over.mk X.f, Point.map a = Point.map (e.hom ≫ u.hom ≫ e.inv) →
      ∀ positive : Bool,
        Nonempty (HodgeLean.Foundations.Library.Analytic.AnalyticLineComparison
          (Over.mk (CategoryTheory.Limits.pullback.fst X.f X.f ≫ X.f))
          (rosatiSecondLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a positive))
          (rosatiFirstLine X.toPolarisedAbelianScheme
            (signedGenerator X.toPolarisedAbelianScheme a (!positive))))) :
    Nonempty (AnalyticGenerator 4 X.toPolarisedAbelianScheme (Point.map (e.hom ≫ u.hom ≫ e.inv))) :=
  G34PaperHmwcFramedProofs.analyticGenerator_of_transportedRosati_aux m X e hzero hsym u hu hR

/-- P8a, the fields `map` and `data` at one point: if `e` is pointed, carries the polarisation of `X` to the cubic
chart line, and the polarisation of `X` is symmetric, then `X` has an analytic generator `j` of signature `4` whose
transport by `e` acts on degree-one rational cohomology by `((F).univ m).W.J`. Source: G34 v1.5, Definition 2.1
(def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150); checked against source.
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2 (analytic representation; homomorphisms of
complex tori from lattice maps) and §5.1 (Rosati involution); citation not checked against the text. -/
theorem exists_transportedGenerator {n : ℕ} (m : B) (X : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (e : Over.mk X.f ≅ ((F).univ m).X) (hzero : FramedZeroAt m X e) (hcubic : FramedCubicAt m X e)
    (hsym : Polarisation.IsSymmetric X.f X.L X.pol) :
    ∃ (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f)) (hj : Continuous j),
      Nonempty (AnalyticGenerator 4 X.toPolarisedAbelianScheme j) ∧
      CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom ((Point.continuousMap e.hom).comp
        ((⟨j, hj⟩ : C(ComplexPoint (Over.mk X.f), ComplexPoint (Over.mk X.f))).comp
          (Point.continuousMap e.inv)))) 1 = ((F).univ m).W.J :=
  G34PaperHmwcFramedProofs.exists_transportedGenerator_aux m X e hzero hcubic hsym

/-- P8b, the field `native` at one point: if the transport by `e` of a continuous `j` acts on degree-one rational
cohomology by `((F).univ m).W.J`, then so does the conjugate by `e` of every morphism `a` with `Point.map a = j`.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source); field `native` of
`PrescribedAnalyticGenerators`; `Point.continuousMap` of a composite. -/
theorem prescribedNative_of_transportedGenerator {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f)) (hj : Continuous j)
    (hJ : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom ((Point.continuousMap e.hom).comp
        ((⟨j, hj⟩ : C(ComplexPoint (Over.mk X.f), ComplexPoint (Over.mk X.f))).comp
          (Point.continuousMap e.inv)))) 1 = ((F).univ m).W.J)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : Point.map a = j) :
    CupProductOfNatural.sheafPullbackLinear
      (TopCat.ofHom (Point.continuousMap (e.inv ≫ a ≫ e.hom))) 1 = ((F).univ m).W.J :=
  G34PaperHmwcFramedProofs.prescribedNative_of_transportedGenerator_aux m X e j hj hJ a ha

/-- P8a and P8b at every point: prescribed framed fibres with symmetric polarisations carry prescribed analytic
generators.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150);
checked against source; `exists_transportedGenerator`, `prescribedNative_of_transportedGenerator`. -/
theorem exists_prescribedAnalyticGenerators {n : ℕ} (D : PrescribedFramedFibres n)
    (hsym : ∀ m, Polarisation.IsSymmetric (D.obj m).f (D.obj m).L (D.obj m).pol) :
    Nonempty (PrescribedAnalyticGenerators D) :=
  G34PaperHmwcFramedProofs.exists_prescribedAnalyticGenerators_aux D hsym

/-- P7b core: under the hypotheses of `isClopen_framedLevelLocus`, with symmetric polarisations on the framed
fibres, the locus of `m` where `objIso m` carries the polarisation of `obj m` to the cubic chart line is clopen.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of
Thm. thm:transfer (TeX line 369); all checked against source. Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), §4.6 (symmetric line bundles with a given class form a torsor under the 2-torsion points; citation not
checked against the text). -/
theorem isClopen_framedCubicLocus {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    IsClopen {m : B | FramedCubicAt m (obj m) (objIso m)} :=
  G34PaperHmwcFramedProofs.isClopen_framedCubicLocus_aux hn M hH ι κ hκ obj hθ hsym q' hq' hhol objIso hzero hlc

/-- P7b, the field `cubic`: under the hypotheses of `isClopen_framedCubicLocus`, if the cubic line is matched at
`origin`, it is matched at every `m`, because `B` is connected.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of
Thm. thm:transfer (TeX line 369); all checked against source. Mathlib `IsClopen.eq_univ`. -/
theorem framedCubic_at_cover {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
    ∀ m, FramedCubicAt m (obj m) (objIso m) :=
  G34PaperHmwcFramedProofs.framedCubic_at_cover_aux hn M hH ι κ hκ obj hθ hsym q' hq' hhol objIso hzero hlc h0

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.isClopen_framedLevelLocus
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.framedLevel_at_cover
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.transportedGenerator_rosati
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.analyticGenerator_of_transportedRosati
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.exists_transportedGenerator
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.prescribedNative_of_transportedGenerator
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.exists_prescribedAnalyticGenerators
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.isClopen_framedCubicLocus
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.framedCubic_at_cover
