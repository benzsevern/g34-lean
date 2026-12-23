module

public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelianDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationDefs
public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackLines
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActions
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonFunctorial
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PresentationChernIsomorphism
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI

/-! # The ample line in a continued integral marking
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Topology.RationalSheafComparison (sheafPullback)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- The restriction of the given line to the actual abelian fibre. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §8.1 (citation not checked against the text). -/
abbrev fibreLine {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (L : Line A.total.left) (σ : ComplexPoint M) : Line (b1_complexFiber A σ).total.left :=
  L.pullback (pullback.fst A.total.hom σ.left)

/-- The rational Chern class of the actual restricted line via its analytic representative.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), Theorems 11.30–11.32
(citation not checked against the text), and `rationalChernClass`. -/
def fibreChernClass {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (L : Line A.total.left) (σ : ComplexPoint M)
    (hP : IsProjective (b1_complexFiber A σ).total.hom) : HQ (b1_complexFiber A σ).total 2 :=
  let Y := (b1_complexFiber A σ).total
  letI : IsProjective Y.hom := hP
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A σ.left
  rationalChernClass Y (framePicardMap Y (analyticLineClass Y
    (AnalyticPullback.analytifiedLine Y (fibreLine A L σ))))

/-- A lattice marking from the specified topological product. The period compatibility ties the
integral equivalences to the product identifications on degree one.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and §1.3
(checked against source). G34 v1.5, proof of `thm:transfer` (checked against source). -/
structure IntegralProductMarking {B : Type} [TopologicalSpace B]
    {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) where
  fibre : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total
  product : B × ComplexPoint X ≃ₜ
    {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
      Point.map (relTorus_totalProj M A) x.2 = q x.1}
  on_fibre : ∀ b y, (product (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (fibre b y))
  lattice : letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    ∀ b, abelianPeriodLattice X ≃+ abelianPeriodLattice (b1_complexFiber A (q b)).total
  preservesPeriods : letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    ∀ b (x : HQ (b1_complexFiber A (q b)).total 1) (w : abelianPeriodLattice X),
      abelianPeriod X (sheafPullback (TopCat.ofHom ⟨fibre b, (fibre b).continuous⟩) 1 x) w =
        abelianPeriod (b1_complexFiber A (q b)).total x (lattice b w)

/-- Evaluate the given fibre line on two classes from the same reference lattice.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.3, Lemma 1.3.1
(checked against source), and `bh4_periodPair`. -/
def markedChernPairing {B : Type} [TopologicalSpace B]
    {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left) (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) (b : B) (w v : abelianPeriodLattice X) : ℚ :=
  letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
  letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
    fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
  bh4_periodPair (b1_complexFiber A (q b)).total (mark.lattice b w) (mark.lattice b v)
    (fibreChernClass A L (q b) (hP b))

/-- In a product marking the fibre Chern numbers of a relatively ample line are the values of
one integral alternating form. Pairing with the marked lattice tori determines that form.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.3, Lemma 1.3.1
and §4.2 (checked against source). G34 v1.5, `lem:constancy` (checked against source). -/
def relativePolarization_markedRiemannForm_eq_target : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
    (∀ b, IsAmpleBySections (fibreLine A L (q b)).module (b1_complexFiber A (q b)).total.hom) →
    ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
      (mark : IntegralProductMarking A q X hP),
      ∃ Q : abelianPeriodLattice X →+ abelianPeriodLattice X →+ ℤ,
        (∀ w, Q w w = 0) ∧
        ∀ b w v, (Q w v : ℚ) = markedChernPairing A q L hP mark b w v

/-- The signs in the Appell–Humbert factors of one relatively symmetric ample line come from
one function on the continued lattice modulo two. The fibre cover compatibility fixes which
lattice periods the characters are evaluated on.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3 and
§4.6 (checked against source). G34 v1.5, §2.1 (checked against source). -/
def relativeSymmetricLine_markedRefinement_eq_target : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
    (∀ b, IsAmpleBySections (fibreLine A L (q b)).module (b1_complexFiber A (q b)).total.hom) →
    letI : GrpObj A.total := A.group
    Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) →
    ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
      (mark : IntegralProductMarking A q X hP),
      letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
      letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
        fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
      ∀ (u : ∀ b, MarkedUniformization (b1_complexFiber A (q b)).total)
        (ν : ∀ b, abelianPeriodLattice X ≃+ (Fin (u b).rank → ℤ)),
        (∀ b w (t : ℝ), (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (ν b w)) =
          abelianLatticeLoop (b1_complexFiber A (q b)).total (mark.lattice b w)
            (t : UnitAddCircle)) →
        let Λ := abelianPeriodLattice X
        let twice : Submodule ℤ Λ := LinearMap.range ((2 : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ))
        ∃ sign : (Λ ⧸ twice) → ZMod 2,
          ∀ b, ∃ (Q : LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
            (χ : AddChar (Fin (u b).rank → ℤ) ℂ),
            b2_IsRiemannForm _ (u b).filtration Q ∧
            Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
              (fibreLine A L (q b)).module (u b) Q χ 1) ∧
            ∀ w, χ (ν b w) * (b5_chi _ Q (ν b w) : ℂ) =
              if sign (Submodule.Quotient.mk w) = 0 then 1 else -1

#print axioms fibreLine
#print axioms fibreChernClass
#print axioms IntegralProductMarking
#print axioms markedChernPairing
#print axioms relativePolarization_markedRiemannForm_eq_target
#print axioms relativeSymmetricLine_markedRefinement_eq_target

/-- Marked Appell–Humbert data of the actual fibre restrictions. The entries of the Hermitian
form are evaluated on the marked periods, which span the real cover. The normalized
semicharacter of a symmetric line is read on the marked half-periods.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3,
Lemma 4.6.3 and Proposition 4.7.2 (checked against source). -/
def relativeSymmetricLine_markedAppellHumbertContinuous_target : Prop :=
  ∀ {B : Type} [TopologicalSpace B]
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
    (∀ b, IsAmpleBySections (fibreLine A L (q b)).module (b1_complexFiber A (q b)).total.hom) →
    letI : GrpObj A.total := A.group
    Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) →
    ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
      (mark : IntegralProductMarking A q X hP),
      letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
      letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
        fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
      ∀ (u : ∀ b, MarkedUniformization (b1_complexFiber A (q b)).total)
        (ν : ∀ b, abelianPeriodLattice X ≃+ (Fin (u b).rank → ℤ)),
        (∀ b w (t : ℝ), (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (ν b w)) =
          abelianLatticeLoop (b1_complexFiber A (q b)).total (mark.lattice b w)
            (t : UnitAddCircle)) →
        ∃ (Q : ∀ b, LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
          (χ : ∀ b, AddChar (Fin (u b).rank → ℤ) ℂ),
          (∀ b, b2_IsRiemannForm _ (u b).filtration (Q b)) ∧
          (∀ b, Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
            (fibreLine A L (q b)).module (u b) (Q b) (χ b) 1)) ∧
          (∀ w v, Continuous fun b ↦ b5_H _ (u b).filtration (u b).weightOne (Q b)
            (b5_lattice _ (u b).filtration (ν b w)) (b5_lattice _ (u b).filtration (ν b v))) ∧
          (∀ w, IsLocallyConstant fun b ↦ χ b (ν b w) * (b5_chi _ (Q b) (ν b w) : ℂ)) ∧
          (∀ b l, let s := χ b l * (b5_chi _ (Q b) l : ℂ); s = 1 ∨ s = -1)

/-- Compare the actual fibre factors with the algebraic action of the symmetry normalized
at the zero section. Its scalar on the inversion fixed scheme is evaluated on the lifted
marked half-periods. The Hermitian pairing is transported using the marked periods.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 2.2.3,
Lemma 4.6.3 and Proposition 4.7.2 (checked against source). -/
def relativeSymmetricLine_markedAppellHumbertComparison_target : Prop :=
  ∀ {B : Type} [TopologicalSpace B]
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
    (∀ b, IsAmpleBySections (fibreLine A L (q b)).module (b1_complexFiber A (q b)).total.hom) →
    letI : GrpObj A.total := A.group
    Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) →
    ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
      (mark : IntegralProductMarking A q X hP),
      letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
      letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
        fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
      ∀ (u : ∀ b, MarkedUniformization (b1_complexFiber A (q b)).total)
        (ν : ∀ b, abelianPeriodLattice X ≃+ (Fin (u b).rank → ℤ)),
        (∀ b w (t : ℝ), (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (ν b w)) =
          abelianLatticeLoop (b1_complexFiber A (q b)).total (mark.lattice b w)
            (t : UnitAddCircle)) →
        let T := equalizer ι[A.total] (𝟙 A.total)
        let j := equalizer.ι ι[A.total] (𝟙 A.total)
        let torsion := Over.mk (T.hom ≫ M.hom)
        let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
          Over.homMk j.left (by
            change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
            rw [← Category.assoc, Over.w j])
        IsFinite T.hom ∧ Etale T.hom ∧
        ∃ (φ : ((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module)
          (hzero : η[A.total].left ≫ ι[A.total].left = η[A.total].left)
          (hfixed : j.left ≫ ι[A.total].left = j.left)
          (a : unit T.left ≅ unit T.left)
          (τ : abelianPeriodLattice X → C(B, ComplexPoint torsion))
          (Q : ∀ b, LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
          (χ : ∀ b, AddChar (Fin (u b).rank → ℤ) ℂ),
          let scalar : Γ(torsion.left, ⊤) := (frameScalar a ⊤ : Γ(T.left, ⊤))
          RelativeSymmetricLineTorsion.fixedLineAction L ι[A.total].left η[A.total].left hzero φ =
            Iso.refl _ ∧
          RelativeSymmetricLineTorsion.fixedLineAction L ι[A.total].left j.left hfixed φ =
            scalarActionIso (L.pullback j.left).module a ∧
          (∀ x : ComplexPoint torsion, (Point.evaluate ⊤ scalar x) ^ 2 = 1) ∧
          (∀ b w, Point.map incl (τ w b) = relTorus_fibreIncl M A (q b) ((u b).cover
            ((2 : ℂ)⁻¹ • b5_lattice _ (u b).filtration (ν b w)))) ∧
          (∀ b, b2_IsRiemannForm _ (u b).filtration (Q b)) ∧
          (∀ b, Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
            (fibreLine A L (q b)).module (u b) (Q b) (χ b) 1)) ∧
          (∀ w v, Continuous fun b ↦ b5_H _ (u b).filtration (u b).weightOne (Q b)
            (b5_lattice _ (u b).filtration (ν b w)) (b5_lattice _ (u b).filtration (ν b v))) ∧
          ∀ b w, χ b (ν b w) * (b5_chi _ (Q b) (ν b w) : ℂ) =
            Point.evaluate ⊤ scalar (τ w b)

#print axioms relativeSymmetricLine_markedAppellHumbertContinuous_target
#print axioms relativeSymmetricLine_markedAppellHumbertComparison_target

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
