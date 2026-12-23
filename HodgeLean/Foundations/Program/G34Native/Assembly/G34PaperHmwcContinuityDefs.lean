module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedDefs
public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleSections
public import HodgeLean.Foundations.Library.AlgebraicGeometry.RelativeGroupLawKernel

/-! # The marked HMWC continuity interfaces

These interfaces express the local data used by the two clopen cores. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity

open G34PaperHmwc G34PaperModuliA2W G34HModForgetFrameCarrier BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

/-- The common moduli and comparison data for the framed fibres.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371. -/
structure Cover {n : ℕ} (hn : 3 ≤ n) where
  M : OrdinaryModel n
  H : Scheme.{0}
  πH : H ⟶ CSpec
  ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
    FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH
  fine : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH
  Hθ : Scheme.{0}
  thetaInclusion : Hθ ⟶ H
  κ : Over.mk (thetaInclusion ≫ πH) ⟶ Over.mk M.πM
  forget : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
    (X : FramedPolarisedAbelianScheme 8 g34N n S)
    (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
    (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ thetaInclusion = (ptH S s X).1 →
      y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1
  obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ
  thetaType : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex
  lift : B → ComplexPoint (Over.mk (thetaInclusion ≫ πH))
  classifies : ∀ m, (lift m).left ≫ thetaInclusion = (ptH ℂ (𝟙 _) (obj m)).1
  objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X

variable {n : ℕ} {hn : 3 ≤ n}

/-- The algebraic base of the cover used in both rows.
Source: G34 v1.5, §2.1, TeX line 150. -/
abbrev Cover.base (C : Cover hn) : Over CSpec := Over.mk (C.thetaInclusion ≫ C.πH)

/-- The ordinary universal scheme pulled back to the theta cover.
Source: G34 v1.5, §6, proof of thm:transfer, TeX line 371. -/
abbrev Cover.family (C : Cover hn) : RelativeAbelianScheme C.base.left :=
  b1_baseChange (C.M.family hn) C.κ.left

/-- The fibre isomorphism of the comparison premise. Source: G34 v1.5, §6, proof of thm:transfer,
TeX lines 369–371. -/
abbrev Cover.fibreIso (C : Cover hn) (m : B) :
    (b1_complexFiber C.family (C.lift m)).total ≅ ((F).univ m).X :=
  coverFibreIso hn C.M C.thetaInclusion C.κ C.forget C.obj C.thetaType C.lift C.classifies C.objIso m

/-- The fibre isomorphism into the classified framed carrier.
Source: G34 v1.5, §6, proof of thm:transfer, TeX line 371. -/
abbrev Cover.toFramed (C : Cover hn) (m : B) :
    (b1_complexFiber C.family (C.lift m)).total ≅ Over.mk (C.obj m).f :=
  C.fibreIso m ≪≫ (C.objIso m).symm

/-- The period loop evaluated at the real parameter t. The value at 1/k is a division point.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371. -/
def graphPeriodPoint (m : B) (t : ℝ) (l : Λ) : ComplexPoint ((F).univ m).X :=
  theta m (QuotientAddGroup.mk ((filtration m).mkQ
    (graphQuotientLift ((t : ℂ) • graphPeriodShift m l))))

/-- The basis vector used by the prescribed level mark.
Source: G34 v1.5, §2.1, TeX line 150; FramedLevelAt. -/
abbrev levelVector (i : Fin (2 * 8)) : Λ :=
  Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i)

example (C : Cover hn) (m : B) :
    (C.toFramed m).hom ≫ (C.objIso m).hom = (C.fibreIso m).hom := by
  calc
    _ = (C.fibreIso m).hom ≫ ((C.objIso m).inv ≫ (C.objIso m).hom) :=
      Category.assoc _ _ _
    _ = _ := (congrArg ((C.fibreIso m).hom ≫ ·) (C.objIso m).inv_hom_id).trans (Category.comp_id _)

/-- An affine family through which the lift factors on U. Its two pullback squares identify the
total space with the ordinary cover and the fibres with the given framed objects. The last equation
pins the identification to the actual cover comparison.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371. -/
structure AffineFamily (C : Cover hn) (U : Opens B) where
  S : CommRingCat.{0}
  s : Spec S ⟶ CSpec
  finiteType : LocallyOfFiniteType s
  chart : Over.mk s ⟶ C.base
  X : FramedPolarisedAbelianScheme 8 g34N n S
  classified : chart.left ≫ C.thetaInclusion = (C.ptH S s X).1
  q : C(U, ComplexPoint (Over.mk s))
  lift_eq : ∀ w, Point.map chart (q w) = C.lift w.val
  total : X.A ⟶ C.family.total.left
  total_pullback : IsPullback total X.f C.family.total.hom chart.left
  fibre : ∀ w : U, (C.obj w.val).A ⟶ X.A
  fibre_pullback : ∀ w, IsPullback (fibre w) (C.obj w.val).f X.f (q w).left
  fibre_mul : ∀ (w : U) {T : Scheme.{0}} (t : T ⟶ CSpec)
    (x y : SchemeHomOver t (C.obj w.val).f),
    ((C.obj w.val).L.mul t x y).1 ≫ fibre w =
      (X.L.mul (t ≫ (q w).left)
        ⟨x.1 ≫ fibre w, by rw [Category.assoc, (fibre_pullback w).w, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ fibre w, by rw [Category.assoc, (fibre_pullback w).w, ← Category.assoc, y.2]⟩).1
  level : ∀ w i, ((C.obj w.val).P i).1 ≫ fibre w = (q w).left ≫ (X.P i).1
  line : ∀ w, Nonempty (((Scheme.Modules.pullback (fibre w)).obj X.pol) ≅ (C.obj w.val).pol)
  comparison : ∀ w, fibre w ≫ total = (C.toFramed w.val).inv.left ≫
    pullback.fst C.family.total.hom (C.lift w.val).left

/-- A normalized product of groups with its integral marking and periods.
Source: G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371. -/
structure MarkedProduct (C : Cover hn) where
  projective : ∀ m, IsProjective (b1_complexFiber C.family (C.lift m)).total.hom
  mark : IntegralProductMarking C.family C.lift ((F).univ origin).X projective
  normalized : ∀ x, mark.fibre origin x = Point.map (C.fibreIso origin).inv x
  mul : ∀ m x y, mark.fibre m (x * y) = mark.fibre m x * mark.fibre m y

/-- Agreement of the product marking with the graph marking, on the period loops themselves.
Source: G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371. -/
def GraphTransport (C : Cover hn) (P : MarkedProduct C) : Prop :=
  ∀ m t l, Point.map (C.fibreIso m).hom (P.mark.fibre m (graphPeriodPoint origin t l)) =
    graphPeriodPoint m t l

/-- The ordinary fibre's point corresponding to the i-th framed level point.
Source: G34 v1.5, §2.1, TeX line 150. -/
def Cover.levelPoint (C : Cover hn) (m : B) (i : Fin (2 * 8)) :
    ComplexPoint (b1_complexFiber C.family (C.lift m)).total :=
  Point.map (C.toFramed m).inv (Over.homMk ((C.obj m).P i).1 ((C.obj m).P i).2)

/-- The actual transported line in the left side of FramedCubicAt.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371. -/
def Cover.transportedLine (C : Cover hn) (m : B) : Line ((F).univ m).X.left :=
  (lineOfInvertible (C.obj m).pol_isInvertible).pullback (C.objIso m).inv.left

/-- The actual hyperplane pullback in the right side of FramedCubicAt.
Source: G34 v1.5, §2.1, TeX line 150; FramedCubicAt. -/
def graphCubicLine (m : B) : Line ((F).univ m).X.left :=
  let c := graphCubeFrameAt m
  let j := (c.chart.2.2 ⟨m, c.center_mem⟩).choose
  (lineOfInvertible (ProjSpace.isInvertible_twistingSheaf ℂ c.n)).pullback
    (j ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom)

example (C : Cover hn) (m : B) :
    FramedCubicAt m (C.obj m) (C.objIso m) ↔
      Nonempty ((C.transportedLine m).module ≅ (graphCubicLine m).module) := Iff.rfl

/-- The Chern class evaluated on the ordered graph periods.
Source: G34 v1.5, Definition 2.1, TeX lines 139–150 and §6, proof of thm:transfer, TeX line 371. -/
def graphChernPairing (m : B) (L : Line ((F).univ m).X.left) (l v : Λ) : ℚ :=
  let X := ((F).univ m).X
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres m
  bh4_periodPair X (marking l) (marking v)
    (rationalChernClass X (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))))

/-- One algebraic inversion lift, with identity restriction along zero.
Source: G34 v1.5, §2.1, TeX line 150, for the family; Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), Lemma 4.6.3, for normalization. -/
structure NormalizedInversion {Y Z : Scheme} (L : Line Y) (neg : Y ⟶ Y) (zero : Z ⟶ Y) where
  iso : (Scheme.Modules.pullback neg).obj L.module ≅ L.module
  zero_fixed : zero ≫ neg = zero
  normalized : fixedLineAction L neg zero zero_fixed iso = Iso.refl _

/-- The graph half-period signs of a specified normalized inversion.
Source: G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371, for the marking.
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 4.6.3, for the signs. -/
def GraphSignValues (m : B) (L : Line ((F).univ m).X.left)
    (N : NormalizedInversion L ι[((F).univ m).X].left η[((F).univ m).X].left)
    (sign : Λ → ℂ) : Prop :=
  let X := ((F).univ m).X
  ∀ l, ∃ h : (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left ≫ ι[X].left =
      (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left,
    (sign l = 1 ∨ sign l = -1) ∧
    (fixedLineAction L ι[X].left (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left h N.iso =
      Iso.refl _ ↔ sign l = 1)

/-- The normalized fibre actions at the graph half-periods of an actual line.
Source: G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371, for the marking.
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 4.6.3, for the signs. -/
def GraphSigns (m : B) (L : Line ((F).univ m).X.left) (sign : Λ → ℂ) : Prop :=
  let X := ((F).univ m).X
  ∃ N : NormalizedInversion L ι[X].left η[X].left, GraphSignValues m L N sign

/-- The symmetric closed affine restriction through which the same period lift factors.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369. -/
structure SymmetricRestriction {C : Cover hn} {U : Opens B} (D : AffineFamily C U) where
  family : AffineFamily C U
  quotient : D.S ⟶ family.S
  surjective : Function.Surjective quotient.hom
  base_eq : Spec.map quotient ≫ D.s = family.s
  chart_eq : Spec.map quotient ≫ D.chart.left = family.chart.left
  lift_eq : ∀ w, (family.q w).left ≫ Spec.map quotient = (D.q w).left
  pullback : FramedPolarisedAbelianScheme.IsPullback quotient.hom D.X family.X
  symmetric : Polarisation.IsSymmetric family.X.f family.X.L family.X.pol

/-- The affine family restricted to a closed subscheme, with its normalized inversion
and a factorization of the same period lift.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369. -/
structure SymmetricFamily {C : Cover hn} {U : Opens B} (D : AffineFamily C U) where
  family : AffineFamily C U
  quotient : D.S ⟶ family.S
  surjective : Function.Surjective quotient.hom
  base_eq : Spec.map quotient ≫ D.s = family.s
  chart_eq : Spec.map quotient ≫ D.chart.left = family.chart.left
  lift_eq : ∀ w, (family.q w).left ≫ Spec.map quotient = (D.q w).left
  pullback : FramedPolarisedAbelianScheme.IsPullback quotient.hom D.X family.X
  inversion : NormalizedInversion (lineOfInvertible family.X.pol_isInvertible)
    (Polarisation.negMor family.X.f family.X.L) (family.X.L.one (𝟙 _)).1

/-- The scheme of 2-torsion as a complex scheme using the symmetric chart's structural map.
Source: G34 v1.5, §2.1, TeX line 150, and Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), Proposition 1.2.5. -/
abbrev AffineFamily.twoTorsion {C : Cover hn} {U : Opens B} (D : AffineFamily C U) : Over CSpec :=
  Over.mk (D.X.L.schemeKerStr 2 ≫ D.s)

/-- The regular normalized action on the finite étale kernel over the restricted affine base.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 4.6.3. -/
structure HalfPeriodKernelAction {C : Cover hn} {U : Opens B} {D : AffineFamily C U}
    (E : SymmetricFamily D) where
  finite : IsFinite (E.family.X.L.schemeKerStr 2)
  etale : Etale (E.family.X.L.schemeKerStr 2)
  fixed : RelativeGroupLawKernel.kerι E.family.X.L 2 ≫
    Polarisation.negMor E.family.X.f E.family.X.L = RelativeGroupLawKernel.kerι E.family.X.L 2
  action : unit E.family.twoTorsion.left ≅ unit E.family.twoTorsion.left
  action_eq : fixedLineAction (lineOfInvertible E.family.X.pol_isInvertible)
    (Polarisation.negMor E.family.X.f E.family.X.L) (RelativeGroupLawKernel.kerι E.family.X.L 2)
    fixed E.inversion.iso =
    scalarActionIso ((lineOfInvertible E.family.X.pol_isInvertible).pullback
      (RelativeGroupLawKernel.kerι E.family.X.L 2)).module action
  squares : ∀ x : ComplexPoint E.family.twoTorsion,
    (Point.evaluate ⊤ (frameScalar action ⊤ : Γ(E.family.twoTorsion.left, ⊤)) x) ^ 2 = 1

/-- Continuous marked half-period lifts over the restricted affine classifying map.
Source: G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371. -/
structure MarkedHalfPeriodLifts {C : Cover hn} {U : Opens B} {D : AffineFamily C U}
    (E : SymmetricFamily D) where
  lift : Λ → C(U, ComplexPoint E.family.twoTorsion)
  lift_over : ∀ w l, (lift l w).left ≫ E.family.X.L.schemeKerStr 2 = (E.family.q w).left
  identifies : ∀ w l, (lift l w).left ≫ RelativeGroupLawKernel.kerι E.family.X.L 2 =
    (graphPeriodPoint w.val ((2 : ℝ)⁻¹) l).left ≫ (C.objIso w.val).inv.left ≫ E.family.fibre w

/-- The finite étale kernel over the symmetric affine base, with the regular action of its
normalized inversion and continuous lifts of the same marked half-periods.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371;
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Lemma 4.6.3. -/
structure HalfPeriodAction {C : Cover hn} {U : Opens B} {D : AffineFamily C U}
    (E : SymmetricFamily D) where
  finite : IsFinite (E.family.X.L.schemeKerStr 2)
  etale : Etale (E.family.X.L.schemeKerStr 2)
  fixed : RelativeGroupLawKernel.kerι E.family.X.L 2 ≫
    Polarisation.negMor E.family.X.f E.family.X.L = RelativeGroupLawKernel.kerι E.family.X.L 2
  action : unit E.family.twoTorsion.left ≅ unit E.family.twoTorsion.left
  action_eq : fixedLineAction (lineOfInvertible E.family.X.pol_isInvertible)
    (Polarisation.negMor E.family.X.f E.family.X.L) (RelativeGroupLawKernel.kerι E.family.X.L 2)
    fixed E.inversion.iso =
    scalarActionIso ((lineOfInvertible E.family.X.pol_isInvertible).pullback
      (RelativeGroupLawKernel.kerι E.family.X.L 2)).module action
  squares : ∀ x : ComplexPoint E.family.twoTorsion,
    (Point.evaluate ⊤ (frameScalar action ⊤ : Γ(E.family.twoTorsion.left, ⊤)) x) ^ 2 = 1
  lift : Λ → C(U, ComplexPoint E.family.twoTorsion)
  lift_over : ∀ w l, (lift l w).left ≫ E.family.X.L.schemeKerStr 2 = (E.family.q w).left
  identifies : ∀ w l, (lift l w).left ≫ RelativeGroupLawKernel.kerι E.family.X.L 2 =
    (graphPeriodPoint w.val ((2 : ℝ)⁻¹) l).left ≫ (C.objIso w.val).inv.left ≫ E.family.fibre w

example (C : Cover hn) : C.base.hom = C.thetaInclusion ≫ C.πH := rfl

example (C : Cover hn) : C.family = b1_baseChange (C.M.family hn) C.κ.left := rfl

example (m : B) (l : Λ) :
    graphPeriodPoint m ((2 : ℝ)⁻¹) l =
      theta m (QuotientAddGroup.mk ((filtration m).mkQ
        (graphQuotientLift ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • graphPeriodShift m l)))) := rfl

example (i : Fin (2 * 8)) :
    levelVector i (Fintype.equivOfCardEq (by decide) i) = 1 := by
  simp [levelVector, Pi.basisFun_apply]

example (C : Cover hn) {U : Opens B} (D : AffineFamily C U) (w : U) :
    Point.map D.chart (D.q w) = C.lift w.val := by
  exact D.lift_eq w

example (C : Cover hn) (P : MarkedProduct C) (x : ComplexPoint ((F).univ origin).X) :
    P.mark.fibre origin x = Point.map (C.fibreIso origin).inv x := by
  exact P.normalized x

example (C : Cover hn) (P : MarkedProduct C) (h : GraphTransport C P) (m : B) (l : Λ) :
    Point.map (C.fibreIso m).hom (P.mark.fibre m (graphPeriodPoint origin 1 l)) =
      graphPeriodPoint m 1 l := by
  exact h m 1 l

example (C : Cover hn) (m : B) (i : Fin (2 * 8)) :
    C.levelPoint m i =
      Point.map (C.toFramed m).inv (Over.homMk ((C.obj m).P i).1 ((C.obj m).P i).2) := rfl

example (m : B) (L : Line ((F).univ m).X.left) (l : Λ) :
    graphChernPairing m L l 0 = 0 := by
  simp only [graphChernPairing, map_zero, bh4_periodPair, LinearMap.coe_mk,
    AddHom.coe_mk, AddMonoidHom.map_zero]

example (m : B) (L : Line ((F).univ m).X.left) (s : Λ → ℂ)
    (N : NormalizedInversion L ι[((F).univ m).X].left η[((F).univ m).X].left)
    (h : GraphSignValues m L N s) :
    GraphSigns m L s ∧ (s 0 = 1 ∨ s 0 = -1) := by
  obtain ⟨_, hzero, _⟩ := h 0
  exact ⟨⟨N, h⟩, hzero⟩

example {C : Cover hn} {U : Opens B} {D : AffineFamily C U} (R : SymmetricRestriction D) :
    Polarisation.IsSymmetric R.family.X.f R.family.X.L R.family.X.pol ∧
      ∀ w, (R.family.q w).left ≫ Spec.map R.quotient = (D.q w).left :=
  ⟨R.symmetric, R.lift_eq⟩

example {C : Cover hn} {U : Opens B} {D : AffineFamily C U} (E : SymmetricFamily D) :
    fixedLineAction _ _ _ E.inversion.zero_fixed E.inversion.iso = Iso.refl _ :=
  E.inversion.normalized

example {C : Cover hn} {U : Opens B} (D : AffineFamily C U) :
    D.twoTorsion.hom = D.X.L.schemeKerStr 2 ≫ D.s := rfl

example {C : Cover hn} {U : Opens B} {D : AffineFamily C U} {E : SymmetricFamily D}
    (K : HalfPeriodKernelAction E) :
    IsFinite (E.family.X.L.schemeKerStr 2) ∧ Etale (E.family.X.L.schemeKerStr 2) :=
  ⟨K.finite, K.etale⟩

example {C : Cover hn} {U : Opens B} {D : AffineFamily C U} {E : SymmetricFamily D}
    (M : MarkedHalfPeriodLifts E) (w : U) :
    (M.lift 0 w).left ≫ E.family.X.L.schemeKerStr 2 = (E.family.q w).left := by
  exact M.lift_over w 0

example {C : Cover hn} {U : Opens B} {D : AffineFamily C U} {E : SymmetricFamily D}
    (A : HalfPeriodAction E) (w : U) :
    (A.lift 0 w).left ≫ RelativeGroupLawKernel.kerι E.family.X.L 2 =
      (graphPeriodPoint w.val ((2 : ℝ)⁻¹) 0).left ≫ (C.objIso w.val).inv.left ≫ E.family.fibre w :=
  A.identifies w 0

#print axioms Cover
#print axioms graphPeriodPoint
#print axioms AffineFamily
#print axioms MarkedProduct
#print axioms GraphTransport
#print axioms Cover.levelPoint
#print axioms Cover.transportedLine
#print axioms graphCubicLine
#print axioms graphChernPairing
#print axioms NormalizedInversion
#print axioms GraphSignValues
#print axioms SymmetricRestriction
#print axioms HalfPeriodKernelAction
#print axioms MarkedHalfPeriodLifts
#print axioms GraphSigns
#print axioms SymmetricFamily
#print axioms HalfPeriodAction

/-- A1. The pointed comparison preserves the ordinary fibre group law and the framed multiplication.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371.
-/
abbrev PointedCoverMultiplication : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn),
    (∀ m, FramedZeroAt m (C.obj m) (C.objIso m)) →
    (∀ m, IsMonHom (C.fibreIso m).hom) ∧
    ∀ (m : B) (x y : SchemeHomOver (𝟙 CSpec) (C.obj m).f),
      Point.map (C.objIso m).hom
        (Over.homMk ((C.obj m).L.mul (𝟙 CSpec) x y).1 ((C.obj m).L.mul (𝟙 CSpec) x y).2) =
      Point.map (C.objIso m).hom (Over.homMk x.1 x.2) *
        Point.map (C.objIso m).hom (Over.homMk y.1 y.2)

/-- A2. The framed line and ordered sections come from the same local universal affine family.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 371.
-/
abbrev ClassifiedAffineFamilies : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) [LocallyOfFiniteType C.base.hom],
    Continuous C.lift → ∀ m : B, ∃ U : Opens B, m ∈ U ∧ Nonempty (AffineFamily C U)

/-- A3. A pointed comparison has a normalized group product carrying the integral periods.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
abbrev NormalizedMarkedProducts : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) [Smooth C.base.hom],
    Continuous C.lift → (∀ m, IsMonHom (C.fibreIso m).hom) →
    Nonempty (MarkedProduct C)

/-- A4. The actual level sections have locally constant coordinates in the fixed origin torsion subgroup.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
abbrev LocallyConstantLevelCoordinates : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (P : MarkedProduct C),
    (∀ m : B, ∃ U : Opens B, m ∈ U ∧ Nonempty (AffineFamily C U)) →
    ∀ i : Fin (2 * 8),
      IsLocallyConstant (fun m ↦ (P.mark.fibre m).symm (C.levelPoint m i)) ∧
        ∀ m, ((P.mark.fibre m).symm (C.levelPoint m i)) ^ n = 1

/-- A5. The rational comparison identifies the integral period loops and the prescribed level coordinate.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev PrescribedLevelCoordinates : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (P : MarkedProduct C),
    (∀ m, IsMonHom (C.fibreIso m).hom) →
    ComparisonLocallyConstant C.base C.family C.lift C.fibreIso →
    GraphTransport C P ∧ ∀ m i, FramedLevelAt m (C.obj m) (C.objIso m) i ↔
      (P.mark.fibre m).symm (C.levelPoint m i) =
        graphPeriodPoint origin ((n : ℝ)⁻¹) (levelVector i)

/-- B1. Chern evaluation for the actual transported universal line is locally constant on the marked periods.
Source: G34 v1.5, §2.1, TeX lines 139–150 and §6, lemma lem:locus, TeX lines 352–354 and proof of thm:transfer, line 369.
-/
abbrev FlatTransportedChernPairing : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (P : MarkedProduct C),
    (∀ m : B, ∃ U : Opens B, m ∈ U ∧ Nonempty (AffineFamily C U)) →
    GraphTransport C P →
    IsLocallyConstant (fun m ↦ graphChernPairing m (C.transportedLine m))

/-- B2. The hyperplane pullback has the graph Riemann form with its tensor cube factor.
Source: G34 v1.5, §2.1, TeX lines 139–150 and §6, proof of thm:transfer, TeX line 371.
-/
abbrev CubicChernPairing : Prop :=
  ∀ m l v, graphChernPairing m (graphCubicLine m) l v =
    3 * (weil_period_E (weil_period_diag 3 1) l v : ℚ)

/-- B3a.1. Fibrewise symmetry gives a symmetric closed affine restriction.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
abbrev SymmetricRestrictions : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) {U : Opens B} (D : AffineFamily C U),
    (∀ w : U, Polarisation.IsSymmetric
      (C.obj w.val).f (C.obj w.val).L (C.obj w.val).pol) →
    Nonempty (SymmetricRestriction D)

/-- B3a.2. The symmetric restriction carries a normalized relative inversion.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
abbrev RestrictedNormalizedInversions : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    {D : AffineFamily C U} (R : SymmetricRestriction D),
    Nonempty (NormalizedInversion (lineOfInvertible R.family.X.pol_isInvertible)
      (Polarisation.negMor R.family.X.f R.family.X.L)
      (R.family.X.L.one (𝟙 _)).1)

/-- B3a. The lifted chart factors through a closed affine restriction with a normalized relative inversion.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX line 369.
-/
abbrev NormalizedSymmetricFamilies : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) {U : Opens B} (D : AffineFamily C U),
    (∀ w : U, Polarisation.IsSymmetric (C.obj w.val).f (C.obj w.val).L (C.obj w.val).pol) →
    Nonempty (SymmetricFamily D)

/-- B3b.1. The relative kernel is finite étale and carries the regular normalized action.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev HalfPeriodKernelActions : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    {D : AffineFamily C U} (E : SymmetricFamily D),
    Nonempty (HalfPeriodKernelAction E)

/-- B3b.2. The transported graph half-periods lift continuously to the relative kernel.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev ContinuousMarkedHalfPeriodLifts : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (P : MarkedProduct C),
    (∀ m, IsMonHom (C.fibreIso m).hom) → GraphTransport C P →
    ∀ {U : Opens B} {D : AffineFamily C U} (E : SymmetricFamily D),
      Nonempty (MarkedHalfPeriodLifts E)

/-- B3b. The multiplication-by-two kernel of the symmetric affine family carries the regular action and marked lifts.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev FiniteEtaleHalfPeriodActions : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (P : MarkedProduct C),
    (∀ m, IsMonHom (C.fibreIso m).hom) →
    GraphTransport C P →
    ∀ {U : Opens B} {D : AffineFamily C U} (E : SymmetricFamily D), Nonempty (HalfPeriodAction E)

/-- B4. The marked Chern pairing and normalized signs determine exact cubic-line agreement.
Source: G34 v1.5, §2.1, TeX lines 139–150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev CubicAgreementCriterion : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (m : B) (s t : Λ → ℂ),
    GraphSigns m (C.transportedLine m) s → GraphSigns m (graphCubicLine m) t →
    (FramedCubicAt m (C.obj m) (C.objIso m) ↔
      graphChernPairing m (C.transportedLine m) = graphChernPairing m (graphCubicLine m) ∧ s = t)

/-- B5. The normalized sign functions of the transported universal line are locally constant in the graph marking.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev FlatTransportedSigns : Prop :=
  ∀ {n : ℕ} {hn : 3 ≤ n} (C : Cover hn),
    (∀ m, IsMonHom (C.fibreIso m).hom) →
    (∀ m : B, ∃ (U : Opens B) (_ : m ∈ U) (D : AffineFamily C U) (E : SymmetricFamily D),
      Nonempty (HalfPeriodAction E)) →
    ∃ s : B → Λ → ℂ, IsLocallyConstant s ∧ ∀ m, GraphSigns m (C.transportedLine m) (s m)

/-- B6a.1. The actual hyperplane pullback carries normalized algebraic inversion.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev CubicNormalizedInversions : Prop :=
  ∀ m : B, let X := ((F).univ m).X
    Nonempty (NormalizedInversion (graphCubicLine m) ι[X].left η[X].left)

/-- B6a.2. The normalized inversion has the stated values in the cubic graph gauge.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev CubicGraphSignValues : Prop :=
  ∀ m : B, let X := ((F).univ m).X
    ∀ N : NormalizedInversion (graphCubicLine m) ι[X].left η[X].left,
      GraphSignValues m (graphCubicLine m) N
        (fun l ↦ graphPolarizationFactor m l
          (-((2 : ℂ)⁻¹ • graphPeriodShift m l)) ^ 3)

/-- B6a. The chart line has normalized inversion, with the cubic graph factor at each negative half-period as its sign.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev CubicHalfPeriodActions : Prop :=
  ∀ m, GraphSigns m (graphCubicLine m) (fun l ↦
    graphPolarizationFactor m l (-((2 : ℂ)⁻¹ • graphPeriodShift m l)) ^ 3)

/-- B6b. Evaluating the cubic graph factor at negative half-periods gives the same function on every fibre.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371.
-/
abbrev FlatCubicSigns : Prop :=
  IsLocallyConstant (fun m : B ↦ fun l : Λ ↦
    graphPolarizationFactor m l (-((2 : ℂ)⁻¹ • graphPeriodShift m l)) ^ 3)

#print axioms PointedCoverMultiplication
#print axioms ClassifiedAffineFamilies
#print axioms NormalizedMarkedProducts
#print axioms LocallyConstantLevelCoordinates
#print axioms PrescribedLevelCoordinates
#print axioms FlatTransportedChernPairing
#print axioms CubicChernPairing
#print axioms SymmetricRestrictions
#print axioms RestrictedNormalizedInversions
#print axioms NormalizedSymmetricFamilies
#print axioms HalfPeriodKernelActions
#print axioms ContinuousMarkedHalfPeriodLifts
#print axioms FiniteEtaleHalfPeriodActions
#print axioms CubicAgreementCriterion
#print axioms FlatTransportedSigns
#print axioms CubicNormalizedInversions
#print axioms CubicGraphSignValues
#print axioms CubicHalfPeriodActions
#print axioms FlatCubicSigns

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity
