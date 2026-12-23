module

public import HodgeLean.Foundations.Program.WeilSpreadingFrame
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliWire1
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameFibre
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2W
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
public import HodgeLean.Foundations.Program.G34Native.Assembly.SameFamilySpread
public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlapDefs
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyFibre
public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameCarrierTheta
public import HodgeLean.Foundations.Library.Mathlib.ZmtIsoDefs

/-! # Data for the rows 47 and 48 supplier at the paper family

The prescribed theta index and ordered full level are retained before forgetting the frame. The
Weil model is the fine moduli of the same fibres with their retained order action. Hilbert words
are resolved over its paper component, with the comparison into the fixed G34 Betti system.
Scope: implication from `exists_finiteWeilModel`, `exists_markedRoute`,
`continuous_weilClassifyingMap_at_markedRoute`, `exists_paperHilbertSpaces`,
`exists_resolvedHilbertWords`, `flatHilbertSlotFamily` and `wordClass_transportFrame`
to W4 rows 47 and 48 (`hCycleLocallyConstant` and `hCycleClass`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.ComplexPoint (cycleComponentSheafClass)
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Families.WeilModuli
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "E" => (Fin (4 ^ 2) → ℂ)
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta
local notation "PAS" => PolarisedAbelianScheme.Satisfying 8 (g34N + 1)
local notation "Pair" => WeilPair O star 4 8 (g34N + 1)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "Polys" => {P : Polynomial ℚ // Polynomial.natDegree P = 4}

/-- The ordinary theta-type fine moduli over which the paper forgets the order action.
Source: G34 v1.5, §2.1 (checked against source); FLT at 6e837e75, theorem
`PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective`. -/
structure OrdinaryModel (n : ℕ) where
  M : Scheme.{0}
  πM : M ⟶ CSpec
  pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
    PAS n Theta S → SchemeHomOver s πM
  fine : PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n Theta M πM pt
  separated : IsSeparated πM
  quasiCompact : QuasiCompact πM
  finitePresentation : LocallyOfFinitePresentation πM

/-- The glued universal family of the ordinary fine moduli.
Source: G34 v1.5, §2.1 (checked against source); `IsFineModuli.gluedFamily`. -/
def OrdinaryModel.family {n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n) :
    RelativeAbelianScheme M.M :=
  M.fine.gluedFamily hn (G34HModForgetFrameCarrier.thetaTypeLocally_stable g34Delta)
    (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn)

/-- The fibre identification of the glued universal family at an affine test object.
Source: G34 v1.5, §2.1 (checked against source); `IsFineModuli.gluedFamily_fibreIso`. -/
def OrdinaryModel.testIso {n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec) (X : PAS n Theta S) :
    (b1_baseChange (M.family hn) (M.pt S s X).1).total ≅ Over.mk X.val.f :=
  M.fine.gluedFamily_fibreIso hn (G34HModForgetFrameCarrier.thetaTypeLocally_stable g34Delta)
    (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn) S s X

open BoundaryPeriodTorus in
/-- The theta-framed boundary fibres with the ordered level sections and retained action.
The equation on degree one identifies the square-root generator in the native marking.
Source: G34 v1.5, §2.1 and Definition 2.1 (checked against source); Birkenhake–Lange,
2nd ed. (2004), Th. 8.3.2. -/
structure MarkedFibres (n : ℕ) where
  obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ
  adapted : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex
  objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X
  zero : ∀ m, ((obj m).L.one (𝟙 CSpec)).1 ≫ (objIso m).hom.left =
    (theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift 0)))).left
  level : ∀ m (i : Fin (2 * 8)),
    let v := (n : ℂ)⁻¹ • graphPeriodShift m
      (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2)
        (Fintype.equivOfCardEq (by decide) i))
    ((obj m).P i).1 ≫ (objIso m).hom.left =
      (theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift v)))).left
  cubic : ∀ m,
    let c := graphCubeFrameAt m
    let j := (c.chart.2.2 ⟨m, c.center_mem⟩).choose
    Nonempty (((Scheme.Modules.pullback (objIso m).inv.left).obj (obj m).pol) ≅
      (Scheme.Modules.pullback (j ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom)).obj
        (ProjSpace.twistingSheaf ℂ c.n))
  w : ∀ m, WeilStructure O star 4 (obj m).toPolarisedAbelianScheme
  generator : ∀ m,
    let j : O := ⟨0, 1⟩
    let a : Over.mk (obj m).f ⟶ Over.mk (obj m).f := Over.homMk ((w m).act j) ((w m).act_over j)
    CupProductOfNatural.sheafPullbackLinear
      (TopCat.ofHom (Point.continuousMap ((objIso m).inv ≫ a ≫ (objIso m).hom))) 1 =
      ((F).univ m).W.J

/-- Theta type of the prescribed framed fibres via the existing A2-W input.
Source: G34 v1.5, §2.1 (checked against source); `thetaTypeLocally_of_thetaAdapted_complex`. -/
theorem MarkedFibres.thetaType {n : ℕ} (D : MarkedFibres n) (m : B) :
    PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ (D.obj m).toPolarisedAbelianScheme :=
  thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex (D.obj m) (D.adapted m)

/-- The ordinary route (ii) fibre identification from the canonical glued-family identification.
Source: G34 v1.5, §6, theorem thm:transfer (checked against source); `classifyingFibreIso`. -/
def MarkedFibres.ordinaryIso {n : ℕ} (D : MarkedFibres n) (M : OrdinaryModel n) (hn : 3 ≤ n)
    (m : B) : (b1_complexFiber (S := Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m)).total ≅ ((F).univ m).X :=
  G34HModForgetFrameCarrier.classifyingFibreIso (M.family hn) (M.testIso hn) D.obj D.thetaType
    D.objIso m

/-- The W3 Weil fine moduli and its finite forgetful morphism, at the same level and theta type.
Source: G34 v1.5, §2.1 (checked against source); Lan (2021), Cor. 1.4.1.12 and
Rem. 1.4.3.9. -/
structure WeilModel {n : ℕ} (M : OrdinaryModel n) where
  K : Scheme.{0}
  πK : K ⟶ CSpec
  ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
    Pair n Theta S → SchemeHomOver s πK
  fine : WeilPair.IsFineModuli O star 4 8 (g34N + 1) n Theta K πK ptK
  [noetherian : TopologicalSpace.NoetherianSpace K]
  forget : K ⟶ M.M
  forget_over : forget ≫ M.πM = πK
  finite : IsFinite forget
  forget_point : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
    (u : Pair n Theta S), (ptK S s u).1 ≫ forget = (M.pt S s u.1).1

attribute [instance] WeilModel.noetherian

/-- Identify a fibre after base change from the fibre over its original classifying point.
Source: G34 v1.5, §6, theorem thm:transfer (checked against source);
`b1_complexFiber_baseChangeIso` and Mathlib `eqToIso`. -/
def pullbackClassifyingFibreIso {M M' X : Over CSpec} (c : M' ⟶ M)
    (A : RelativeAbelianScheme M.left) (q : ComplexPoint M) (q' : ComplexPoint M')
    (h : q = q' ≫ c) (e : (b1_complexFiber A q).total ≅ X) :
    (b1_complexFiber (S := M') (b1_baseChange A c.left) q').total ≅ X :=
  (b1_complexFiber_baseChangeIso A c q').symm ≪≫
    eqToIso (congrArg (fun p : ComplexPoint M ↦ (b1_complexFiber A p).total) h).symm ≪≫ e

section Paper

variable {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)

/-- The paper component of the Weil fine moduli, selected by the marked origin.
Source: G34 v1.5, §2.1 (checked against source); `paperModuli`. -/
abbrev WeilModel.paper : Over CSpec := paperModuli K.ptK D.obj D.thetaType D.w

/-- The paper universal family given by pulling back the ordinary glued family.
Source: G34 v1.5, §2.1 (checked against source); `paperForget` and `b1_baseChange`. -/
abbrev WeilModel.paperFamily (hn : 3 ≤ n) : RelativeAbelianScheme (K.paper D).left :=
  b1_baseChange (M.family hn) (paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over).left

/-- The classifying map into the selected component, using continuity into the Weil moduli.
Source: G34 v1.5, §2.1 and §6, theorem thm:transfer (checked against source);
`paperModuliClassifyingMap` and `weilClassifyingMap_mem_component`. -/
abbrev WeilModel.paperPoint (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) :
    B → ComplexPoint (K.paper D) :=
  paperModuliClassifyingMap K.ptK D.obj D.thetaType D.w
    (weilClassifyingMap_mem_component K.ptK D.obj D.thetaType D.w hc)

/-- The comparison of the paper universal fibre with the same marked fibre, using the
base-change isomorphism and the ordinary classifying point.
Source: G34 v1.5, §6, theorem thm:transfer (checked against source);
`paperClassifyingMap_eq_comp_paperForget` and `b1_complexFiber_baseChangeIso`. -/
def WeilModel.paperIso (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : B) :
    (b1_complexFiber (K.paperFamily D hn) (K.paperPoint D hc m)).total ≅ ((F).univ m).X := by
  let c : K.paper D ⟶ Over.mk M.πM := paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over
  let q' : ComplexPoint (K.paper D) := K.paperPoint D hc m
  let q : ComplexPoint (Over.mk M.πM) := G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType m
  have hq : q = q' ≫ c :=
    congrFun (paperClassifyingMap_eq_comp_paperForget (pt := M.pt) K.ptK K.forget K.forget_over
      K.forget_point D.obj D.thetaType D.w (weilClassifyingMap_mem_component K.ptK D.obj D.thetaType D.w hc)) m
  exact pullbackClassifyingFibreIso c (M.family hn) q q' hq (D.ordinaryIso M hn m)

end Paper

/-- Hilbert representatives for the given ambient, including the finiteness instances used
to form its complex points and the identification with the chosen marked fibres.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
structure HilbertModel (M : Over CSpec) (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X) where
  [finiteType : LocallyOfFiniteType M.hom]
  [quasiCompact : QuasiCompact M.hom]
  [separated : IsSeparated M.hom]
  fibreDimension : SmoothOfRelativeDimension 8 A.total.hom
  spaces : MarkedRelativeHilbertSpaces F M A q
  sameIso : spaces.fibreIso = fibreIso

section Words

variable {M : Over CSpec} {A : RelativeAbelianScheme M.left}
  {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}

/-- The chosen Hilbert representative with the instance arguments of its given ambient.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source); `MarkedRelativeHilbertSpaces.hilbert`. -/
abbrev HilbertModel.representative (H : HilbertModel M A q fibreIso) :=
  @MarkedRelativeHilbertSpaces.hilbert F M H.finiteType H.quasiCompact H.separated A q H.spaces

/-- A word of Hilbert points in one fibre, preserving repetitions and order.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
structure HilbertWord (H : HilbertModel M A q fibreIso) (m : B) where
  length : ℕ
  poly : Fin length → Polys
  point : ∀ j, Spread.HilbertPoint (H.representative (poly j).1 (poly j).2).space (q m)

/-- Analytic pullbacks of smooth resolutions of the Hilbert word loci. Each source resolves
a reduced irreducible component of the relative Hilbert product, with its given slot maps.
The projection and point map identify its analytic parameter space with the pullback along `q`
in the product topology. Coverage retains the Hilbert points of each word, including singletons.
Source: G34 v1.5, §6, Lemma 6.1 `lem:locus`, `weil-qsqrt3-v1.5.tex` lines 351–361,
especially the resolution and slot paragraph at line 359 (checked against source). -/
structure ResolvedWords (H : HilbertModel M A q fibreIso) where
  index : Type
  [countable : Countable index]
  dim : index → ℕ
  space : index → Type
  [topology : ∀ i, TopologicalSpace (space i)]
  [t2 : ∀ i, T2Space (space i)]
  [charts : ∀ i, ChartedSpace (Fin (dim i) → ℂ) (space i)]
  [manifold : ∀ i, IsManifold 𝓘(ℂ, Fin (dim i) → ℂ) ω (space i)]
  projection : ∀ i, space i → B
  proper : ∀ i, IsProperMap (projection i)
  holomorphic : ∀ i, ContMDiff 𝓘(ℂ, Fin (dim i) → ℂ) 𝓘(ℂ, E) ω (projection i)
  length : index → ℕ
  poly : ∀ i, Fin (length i) → Polys
  source : index → Over CSpec
  smooth : ∀ i, Smooth (source i).hom
  quasiCompact : ∀ i, QuasiCompact (source i).hom
  separated : ∀ i, IsSeparated (source i).hom
  toBase : ∀ i, source i ⟶ M
  point : ∀ i, space i → ComplexPoint (source i)
  continuous_point : ∀ i, Continuous (point i)
  pointOver : ∀ i p, Point.map (toBase i) (point i p) = q (projection i p)
  slot : ∀ i j, (source i).left ⟶ (H.representative (poly i j).1 (poly i j).2).space.left
  slotOver : ∀ i j, slot i j ≫ (H.representative (poly i j).1 (poly i j).2).space.hom =
    (toBase i).left
  resolvesComponent : ∀ i,
    ∃ (P : Over M.left)
      (π : ∀ j : Fin (length i), P ⟶ (H.representative (poly i j).1 (poly i j).2).space),
      Nonempty (IsLimit (Fan.mk P π)) ∧
      ∃ (I : P.left.IdealSheafData) (hI : IsIntegral I.subscheme)
        (hS : IsIntegral (source i).left) (r : (source i).left ⟶ I.subscheme),
        Set.range I.subschemeι ∈ irreducibleComponents P.left ∧
        IsProper r ∧ @zmtiso_IsBirational _ _ hS hI r ∧
        r ≫ I.subschemeι ≫ P.hom = (toBase i).left ∧
        ∀ j, r ≫ I.subschemeι ≫ (π j).left = slot i j
  analyticPullback : ∀ i,
    ∃ e : space i ≃ₜ {x : B × ComplexPoint (source i) // q x.1 = Point.map (toBase i) x.2},
      ∀ p, (e p).1 = (projection i p, point i p)
  covers : ∀ m (a : HilbertWord H m), ∃ (i : index) (p : space i) (hp : projection i p = m),
    hp ▸ (⟨length i, poly i, fun j ↦
      Spread.sameFamilyResolvedPoint (toBase i) (point i p) (slot i j) (pointOver i p) (slotOver i j)⟩ :
        HilbertWord H (projection i p)) = a

attribute [instance] ResolvedWords.countable ResolvedWords.topology ResolvedWords.t2
  ResolvedWords.charts ResolvedWords.manifold

/-- Restrict the universal Hilbert ideal along the corresponding letter of the resolved word.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source);
`Spread.sameFamilyRestrictedIdeal`. -/
def ResolvedWords.ideal {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (i : R.index) (p : R.space i) (j : Fin (R.length i)) :
    ((F).univ (R.projection i p)).X.left.IdealSheafData :=
  Spread.sameFamilyRestrictedIdeal fibreIso (fun P hP ↦ (H.representative P hP).space)
    (fun P hP ↦ (H.representative P hP).universal) (p := R.poly i j)
    (Spread.sameFamilyResolvedPoint (R.toBase i) (R.point i p) (R.slot i j) (R.pointOver i p) (R.slotOver i j))

/-- The P-d ambient for one resolved letter, with the given resolved source and the pullback
of the exact universal ideal. The heterogeneous equalities identify the dependent fields
after identifying the source and its map to the paper moduli.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
structure ResolvedSlotFamily {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (i : R.index) (j : Fin (R.length i)) where
  ambient : G34PDBridge.G34PDSlotAmbient M A q fibreIso (R.projection i) (fun p ↦ R.ideal i p j)
  sameSource : ambient.S = (R.source i).left
  sameMap : HEq ambient.g (R.toBase i).left
  samePoints : HEq ambient.σ (R.point i)
  pullbackIdeal : HEq ambient.K
    ((H.representative (R.poly i j).1 (R.poly i j).2).universal.comap
      (pullback.map A.total.hom (R.toBase i).left A.total.hom
        (H.representative (R.poly i j).1 (R.poly i j).2).space.hom
        (𝟙 _) (R.slot i j) (𝟙 _) (by simp) (by rw [Category.comp_id, R.slotOver i j])))

end Words

/-- The frame type of the W4 class comparison.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source); `topBettiMark`. -/
abbrev TransportFrame :=
  ∀ m : B, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] topBettiL.fiber origin

/-- Transport in the fixed Betti local system to the marked origin.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source); `topBettiL`. -/
def transportFrame : TransportFrame := by
  letI := wtr_domain_simplyConnectedSpace 4
  exact fun m ↦ (topBettiMark m).trans
    (topBettiL.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath m origin)))

/-- Every path gives the chosen transport frame on the simply connected period domain.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source); Mathlib
`SimplyConnectedSpace` and `wtr_domain_simplyConnectedSpace`. -/
theorem transportFrame_eq (m : B) (path : Path.Homotopic.Quotient m origin) :
    transportFrame m = (topBettiMark m).trans (topBettiL.transport path) := by
  letI := wtr_domain_simplyConnectedSpace 4
  unfold transportFrame
  exact congrArg (fun δ : Path.Homotopic.Quotient m origin ↦ (topBettiMark m).trans (topBettiL.transport δ))
    (Subsingleton.elim (α := Path.Homotopic.Quotient m origin)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath m origin)) path)

/-- The class of the sum of the fibre cycles of the flat families on the resolution.
The sum is taken in the cycle group before applying the class map and transporting to the origin.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
def resolvedCycleClass {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (slots : ∀ i j, ResolvedSlotFamily R i j) (i : R.index) (p : R.space i) : topBettiL.fiber origin :=
  let m := R.projection i p
  let X := ((F).univ m).X
  let d := f1_weilDegree ((F).univ m)
  transportFrame m (cycleClassOnCyclesOfComponents (fun x hx ↦ cycleComponentSheafClass X x hx)
    (∑ j : Fin (R.length i), let s := (slots i j).ambient
      codimensionFundamentalCycle (s.K.comap ((s.φ p).hom ≫ pullback.fst _ (s.σ p).left)) d))

/-- The W4 word-class equation with the projection, length and ideals fixed by the resolution family.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
def WordClassAgreement {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (cycleClass : ∀ i, R.space i → topBettiL.fiber origin) : Prop :=
  ∀ (frame : TransportFrame),
    (∀ m (path : Path.Homotopic.Quotient m origin),
      frame m = (topBettiMark m).trans (topBettiL.transport path)) →
    ∀ i p, cycleClass i p = frame (R.projection i p)
      (∑ j : Fin (R.length i),
        let A := (F).univ (R.projection i p)
        Top.restrictedHilbertClass A.X (f1_weilDegree A) (R.ideal i p j))

/-- Rows 47 and 48 on one resolution family.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
def SuppliesRows {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {fibreIso : ∀ m : B, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    {H : HilbertModel M A q fibreIso} (R : ResolvedWords H)
    (cycleClass : ∀ i, R.space i → topBettiL.fiber origin) : Prop :=
  (∀ i, IsLocallyConstant (cycleClass i)) ∧ WordClassAgreement R cycleClass

/-- The binder-free row supplier at full level `n` on the prescribed paper family.
Source: G34 v1.5, §2.1 and §6, proof of Lemma 6.1 (checked against source). -/
def Statement (n : ℕ) (hn : 3 ≤ n) : Prop :=
  ∃ (M : OrdinaryModel n) (D : MarkedFibres n) (K : WeilModel M)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    (H : HilbertModel (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc))
    (R : ResolvedWords H)
    (slots : ∀ i j, ResolvedSlotFamily R i j),
    SuppliesRows R (resolvedCycleClass R slots)

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.transportFrame_eq
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.MarkedFibres.thetaType
