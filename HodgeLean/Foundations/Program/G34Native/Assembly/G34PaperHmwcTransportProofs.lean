module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcMarkedRoute
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivialization
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cTransport
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cReMarkingSteps

/-! # HMWC (III) path, units P5 and P6: the marked transport over the theta cover (bodies)

Bodies of the statements of `G34PaperHmwcTransport.lean`. P5 (`exists_markedTransportData_aux`): the data
`fibre`, `total`, `at_origin`, `on_fibre` of `MarkedPullbackTransport` over a smooth base along a continuous map,
from `relTorus_pullback_trivialization` (whose `relTorus_totalProj`/`relTorus_fibreIncl` are
`G34PDBridge.totalProj`/`fibreIncl`). P6 (`comparisonLocallyConstant_at_cover_aux`): the `locallyConstant` field
along a holomorphic theta lift, from U4c (`g34ReMarking_of_targets`) and the adapter
`pullbackClassifyingFibreIso_eq_forgetFrameFibreIso_aux`. The cover (`exists_markedRouteCover_at_cover_aux`) puts them
together. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcTransportProofs

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- P5, the transport data: over a smooth `M`, along a continuous `q : B → M(ℂ)`, the fibre homeomorphisms
normalized at `origin` and the trivialization of the pulled-back family, in the spelling of
`MarkedPullbackTransport`.
Source: G34 v1.5, §6, proof of Thm. thm:transfer (TeX line 369: the trivial flat bundle over a simply
connected polydisc; checked against source); `relTorus_pullback_trivialization` (Voisin, Hodge Theory and Complex
Algebraic Geometry I, 2002, Proposition 9.3; citation not checked against the text). -/
theorem exists_markedTransportData_aux (M : Over CSpec) [Smooth M.hom] (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M) (hq : Continuous q) :
    ∃ (fibre : ∀ m, ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber A (q m)).total)
      (total : B × ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
          Point.map (G34PDBridge.totalProj M A) x.2 = q x.1}),
      fibre origin = Homeomorph.refl _ ∧
      ∀ m y, (total (m, y)).1 = (m, G34PDBridge.fibreIncl M A (q m) (fibre m y)) := by
  letI := G34HModFamilyIso.contractibleSpace_domain
  exact Library.Families.relTorus_pullback_trivialization M A q hq origin

/-- P5 with P6's field: over a smooth `M`, along a continuous `q`, comparison local constancy for the fibre
identifications `e` gives a `MarkedPullbackTransport`.
Source: G34 v1.5, §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of Thm. thm:transfer (TeX line
369; checked against source); `exists_markedTransportData_aux`; `ComparisonLocallyConstant`. -/
theorem markedPullbackTransport_of_comparisonLocallyConstant_aux (M : Over CSpec) [Smooth M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (e : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X)
    (hlc : ComparisonLocallyConstant M A q e) :
    Nonempty (MarkedPullbackTransport M A q e) := by
  obtain ⟨fibre, total, h0, hΦ⟩ := exists_markedTransportData_aux M A q hq
  exact ⟨⟨fibre, total, h0, hΦ, hlc fibre h0 ⟨total, hΦ⟩⟩⟩

/-- P6 adapter: at a theta lift `q'` of `obj` through the forget-frame map `c`, the cover's fibre identification
`pullbackClassifyingFibreIso c 𝒜 … (classifyingFibreIso 𝒜 e𝒜 obj hQ objIso m)` is U4c's
`forgetFrameFibreIso … objIso`.
Source: G34 v1.5, §6, proof of Thm. thm:transfer (TeX line 371: the fibre `A_z` of `𝒜` over the image of
`z`; checked against source); `pullbackClassifyingFibreIso`, `forgetFrameFibreIso`. -/
theorem pullbackClassifyingFibreIso_eq_forgetFrameFibreIso_aux {g N n : ℕ} {δ : Fin g → ℕ}
    [∀ i, NeZero (δ i)] {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) {M : Scheme.{0}} {πM : M ⟶ CSpec}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (𝒜 : RelativeAbelianScheme (Over.mk πM).left)
    (e𝒜 : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (b1_baseChange 𝒜 (pt S s X).1).total ≅ Over.mk X.val.f)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) :
    (fun m ↦ pullbackClassifyingFibreIso c 𝒜 (G34PDBridge.paperClassifyingMap pt obj hQ m) (q' m)
        (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι c hc obj hQ q' hq') m)
        (classifyingFibreIso 𝒜 e𝒜 obj hQ objIso m)) =
      forgetFrameFibreIso ι 𝒜 e𝒜 c hc obj hQ q' hq' objIso := by
  rfl

/-- P6, the `locallyConstant` field: along a holomorphic theta lift `q'` of theta-adapted framed fibres `obj`
through the forget-frame map `κ` to the ordinary model, some choice of `objIso` makes the marked comparison of the
cover's fibre identifications locally constant for every normalized trivializing transport.
Source: G34 v1.5, §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of Thm. thm:transfer (TeX lines
369 and 371; checked against source); `g34ReMarking_of_targets` (U4c);
`pullbackClassifyingFibreIso_eq_forgetFrameFibreIso_aux`. -/
theorem comparisonLocallyConstant_at_cover_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (hι : IsClosedImmersion ι)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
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
      ComparisonLocallyConstant (Over.mk (ι ≫ πH)) (b1_baseChange (M.family hn) κ.left) q'
        (fun m ↦ pullbackClassifyingFibreIso κ (M.family hn)
          (G34PDBridge.paperClassifyingMap M.pt obj
            (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
              (obj m) (hθ m)) m) (q' m)
          (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι κ hκ obj
            (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
              (obj m) (hθ m)) q' hq') m)
          (classifyingFibreIso (M.family hn) (M.testIso hn) obj
            (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
              (obj m) (hθ m)) objIso m)) := by
  obtain ⟨objIso, hlc⟩ := g34ReMarking_of_targets hn g34FrameIndex comparisonLocallyConstant_of_transport
    reMarking_atTransport_of_hodgePlanes hH ι hι hιθ M.fine κ hκ obj hθ q' hq' hhol hiso
  refine ⟨objIso, ?_⟩
  rw [pullbackClassifyingFibreIso_eq_forgetFrameFibreIso_aux]
  exact hlc

/-- A marked route cover from comparison local constancy: a base `M'` over the ordinary base `M`, smooth over
`ℂ`, with a continuous lift `p` of `q` and comparison local constancy for the pulled-back fibre identifications, is a
`MarkedRouteCover` of `(M, A, q, e)`.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6, proof of Thm. thm:transfer (TeX lines 369 and
371; checked against source); `markedPullbackTransport_of_comparisonLocallyConstant_aux`. -/
theorem markedRouteCover_of_comparisonLocallyConstant_aux {M M' : Over CSpec} [Smooth M'.hom]
    {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    {e : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    (c : M' ⟶ M) (p : B → ComplexPoint M') (hp : Continuous p) (h : q = fun m ↦ p m ≫ c)
    (hlc : ComparisonLocallyConstant M' (b1_baseChange A c.left) p
      (fun m ↦ pullbackClassifyingFibreIso c A (q m) (p m) (congrFun h m) (e m))) :
    Nonempty (MarkedRouteCover M A q e) := by
  obtain ⟨T⟩ := markedPullbackTransport_of_comparisonLocallyConstant_aux M' (b1_baseChange A c.left) p hp _ hlc
  exact ⟨⟨M', c, p, h, T⟩⟩

/-- P5 and P6 at the theta cover: over a smooth theta cover `Over.mk (ι ≫ πH)`, along a holomorphic theta lift
`q'` of theta-adapted framed fibres `obj`, some choice of `objIso` gives a `MarkedRouteCover` of the ordinary glued
family at the paper's classifying map with `classifyingFibreIso … objIso`, the field `cover` of
`MarkedAnalyticCover`.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150), §6, Lemma 6.1 (lem:locus, TeX lines 352–354) and proof of
Thm. thm:transfer (TeX lines 369 and 371; checked against source);
`comparisonLocallyConstant_at_cover_aux`, `markedRouteCover_of_comparisonLocallyConstant_aux`. -/
theorem exists_markedRouteCover_at_cover_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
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
      Nonempty (MarkedRouteCover (Over.mk M.πM) (M.family hn)
        (G34PDBridge.paperClassifyingMap M.pt obj
          (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
            (obj m) (hθ m)))
        (classifyingFibreIso (M.family hn) (M.testIso hn) obj
          (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
            (obj m) (hθ m)) objIso)) := by
  obtain ⟨objIso, hlc⟩ := comparisonLocallyConstant_at_cover_aux hn M hH ι hι hιθ κ hκ obj hθ q' hq' hhol hiso
  exact ⟨objIso, markedRouteCover_of_comparisonLocallyConstant_aux κ q' hhol.1
    (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι κ hκ obj _ q' hq') hlc⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcTransportProofs
