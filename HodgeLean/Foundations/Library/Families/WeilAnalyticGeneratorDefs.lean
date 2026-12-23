module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import HodgeLean.Foundations.Library.Analytic.GAGACoherentGlobalSectionsDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_locIsoOnBase_iff_nonempty_iso_of_field
public import HodgeLean.Adapters.GagaMaps
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # Analytic generators of a retained quadratic order -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian TopologicalSpace
open CerednikDrinfeld.QM
open HodgeLean.Foundations
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator

open WeilModuli
open HodgeLean.Foundations.Library.Analytic

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- The algebraic generator of the retained order, as a morphism over the complex point.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
def generator {g d n sig : ℕ} {X : PolarisedAbelianScheme g d n ℂ}
    (w : WeilStructure O star sig X) : Over.mk X.f ⟶ Over.mk X.f :=
  Over.homMk (w.act ⟨0, 1⟩) (w.act_over ⟨0, 1⟩)

/-- The quadratic relation on the actual group of complex points, written as
`j²(P) + [3]P = 0` in the FLT group law.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
def SquareRelation {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f)) : Prop :=
  ∀ p, X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver (j (j p)))
      (X.L.nsmul (𝟙 CSpec) 3 (overHomToSchemeHomOver p)) = X.L.one (𝟙 CSpec)

/-- The two signs of an algebraized generator, using the given group law for inversion.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
FLT at 6e837e75, `Polarisation.RosatiCompatible`. -/
def signedGenerator {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (positive : Bool) : Over.mk X.f ⟶ Over.mk X.f :=
  if positive then a else a ≫ Over.homMk (Polarisation.negMor X.f X.L) (Polarisation.negMor_over X.f X.L)

/-- Pull the Mumford line back with the given endomorphism on the second factor.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
def rosatiSecondLine {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) : (pullback X.f X.f).Modules :=
  (Scheme.Modules.pullback
    (pullback.lift (pullback.fst X.f X.f) (pullback.snd X.f X.f ≫ a.left)
      (by
        have ha : a.left ≫ X.f = X.f := Over.w a
        rw [Category.assoc, ha]
        exact pullback.condition))).obj
    (Polarisation.mumfordBundle X.f X.L X.pol)

/-- Pull the Mumford line back with the given endomorphism on the first factor.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
def rosatiFirstLine {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) : (pullback X.f X.f).Modules :=
  (Scheme.Modules.pullback
    (pullback.lift (pullback.fst X.f X.f ≫ a.left) (pullback.snd X.f X.f)
      (by
        have ha : a.left ≫ X.f = X.f := Over.w a
        rw [Category.assoc, ha]
        exact pullback.condition))).obj
    (Polarisation.mumfordBundle X.f X.L X.pol)

/-- Rosati skewness on the actual Mumford line for the signed generator.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
def GeneratorRosati {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) : Prop :=
  Polarisation.RosatiCompatible X.f X.L X.pol (fun b ↦ (signedGenerator X a b).left)
    (fun b ↦ Over.w (signedGenerator X a b)) Bool.not

/-- A holomorphic group endomorphism with the retained quadratic relation and balanced
Lie signature. The exponential equation identifies the specified linear map with its
Lie action. Line symmetry and the signed generator's Mumford-line comparison refer to
the chosen polarisation on the same abelian scheme.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
Serre, GAGA (1956), §3, Proposition 13. -/
structure AnalyticGenerator {g d n : ℕ} (sig : ℕ) (X : PolarisedAbelianScheme g d n ℂ)
    (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f)) where
  [integral : IsIntegral (Over.mk X.f).left]
  [smooth : Smooth (Over.mk X.f).hom]
  [projective : IsProjective (Over.mk X.f).hom]
  holomorphic : ContMDiff 𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ)
    𝓘(ℂ, Fin (dim (Over.mk X.f).left) → ℂ) ω j
  map_mul : ∀ p q,
    overHomToSchemeHomOver (j (schemeHomOverToOverHom
      (X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver p) (overHomToSchemeHomOver q)))) =
    X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver (j p)) (overHomToSchemeHomOver (j q))
  square : SquareRelation X j
  lieAction : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ)
  exponential :
    letI := X.L.grpObjOverMk
    ∀ v, j (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
      (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (lieAction v)).toMul
  trace_zero : LinearMap.trace ℂ (Fin (dim (Over.mk X.f).left) → ℂ) lieAction = 0
  dim_eq : dim (Over.mk X.f).left = 2 * sig
  symmetric : Polarisation.IsSymmetric X.f X.L X.pol
  rosati : ∀ a : Over.mk X.f ⟶ Over.mk X.f, Point.map a = j → ∀ positive : Bool,
    AnalyticLineComparison (Over.mk (pullback.fst X.f X.f ≫ X.f))
      (rosatiSecondLine X (signedGenerator X a positive))
      (rosatiFirstLine X (signedGenerator X a (!positive)))

/-- Extend the already algebraized generator with its signed line comparison to the
retained quadratic order action. This needs the geometric tangent trace comparison
and the extension of Rosati from the signed generator to all elements of the order.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
structure OrderInstallation : Prop where
  install {g d n sig : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f))
    (h : AnalyticGenerator sig X j) (a : Over.mk X.f ⟶ Over.mk X.f)
    (ha : Point.map a = j) (hR : GeneratorRosati X a) :
    ∃ w : WeilStructure O star sig X, generator w = a

/-- Realization of the given analytic generator as the generator of a Weil structure.
Source: Serre, GAGA (1956), §3, Proposition 13; G34 v1.5, Definition 2.1
(def:weiltype, TeX lines 139–141, checked against source). -/
structure Algebraization : Prop where
  realize {g d n sig : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
      (j : ComplexPoint (Over.mk X.f) → ComplexPoint (Over.mk X.f))
      (h : AnalyticGenerator sig X j) :
      ∃ w : WeilStructure O star sig X, Point.map (generator w) = j

/-- GAGA for the underlying morphism and degree-zero GAGA on the Mumford Hom line
supply the inputs to the algebraic order extension.
Source: Serre, GAGA (1956), §3, no. 12, Theorem 1 and Proposition 13;
G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source). -/
theorem Algebraization.of_orderInstallation (G : GAGALineGlobalSectionSurjectivity)
    (H : OrderInstallation) : Algebraization := by
  constructor
  intro g d n sig X j h
  letI : IsIntegral (Over.mk X.f).left := h.integral
  letI : Smooth (Over.mk X.f).hom := h.smooth
  letI : IsProjective (Over.mk X.f).hom := h.projective
  obtain ⟨a, ha⟩ := HodgeLean.Adapters.gagam_algebraize (Over.mk X.f) (Over.mk X.f) j h.holomorphic
  have hR : GeneratorRosati X a := by
    intro b
    change Polarisation.LocIsoOnBase (pullback.fst X.f X.f ≫ X.f)
      (rosatiSecondLine X (signedGenerator X a b)) (rosatiFirstLine X (signedGenerator X a (!b)))
    exact (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).mpr ((h.rosati a ha b).nonempty_iso G)
  obtain ⟨w, hw⟩ := H.install X j h a ha hR
  exact ⟨w, (congrArg Point.map hw).trans ha⟩

/-- The square relation of the generator is necessary for every Weil structure.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141, checked against source);
the ring action fields of `WeilStructure`. -/
theorem squareRelation_of_weilStructure {g d n sig : ℕ} {X : PolarisedAbelianScheme g d n ℂ}
    (w : WeilStructure O star sig X) : SquareRelation X (Point.map (generator w)) := by
  intro p
  let t := 𝟙 CSpec
  let u : SchemeHomOver t X.f := overHomToSchemeHomOver p
  let act (x : O) := pushPt (w.act x) (w.act_over x) u
  letI := X.L.pointGroup t
  have hadd (x y : O) : act (x + y) = act x * act y := w.act_add x y t u
  have hone : act 1 = u := by
    apply Subtype.ext
    change u.1 ≫ w.act 1 = u.1
    rw [w.act_one, Category.comp_id]
  have hzero : act 0 = X.L.one t := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one (act 0)).symm)
  have hnat (k : ℕ) : act (k : O) = X.L.nsmul t k u := by
    induction k with
    | zero => simpa only [Nat.cast_zero, RelativeGroupLaw.nsmul_zero] using hzero
    | succ k ih =>
      rw [Nat.cast_succ, hadd, ih, hone, RelativeGroupLaw.nsmul_succ]
      rfl
  let j : O := ⟨0, 1⟩
  have hsq : overHomToSchemeHomOver (Point.map (generator w) (Point.map (generator w) p)) =
      act (j * j) := by
    apply Subtype.ext
    change (p.left ≫ w.act j) ≫ w.act j = p.left ≫ w.act (j * j)
    rw [w.act_mul, Category.assoc]
  rw [hsq, ← hnat 3]
  change act (j * j) * act (3 : O) = X.L.one t
  rw [← hadd, show j * j + (3 : O) = 0 by decide, hzero]

end HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator

#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator.squareRelation_of_weilStructure
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator.Algebraization.of_orderInstallation
