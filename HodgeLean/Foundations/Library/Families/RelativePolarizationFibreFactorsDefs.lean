module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs

/-! # Fibre factor coordinates and comparison with the marked half-periods
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- Inverse Appell–Humbert coordinates for the actual ample fibre lines in their given covers.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 and Lemma 2.4.7
(checked against source). -/
def relativeAmpleLine_fibreAppellHumbert_target : Prop :=
  ∀ {B : Type} (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M) (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
    (∀ b, IsAmpleBySections (fibreLine A L (q b)).module (b1_complexFiber A (q b)).total.hom) →
      letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
      letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
        fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
      ∀ (u : ∀ b, MarkedUniformization (b1_complexFiber A (q b)).total),
        ∃ (Q : ∀ b, LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
          (χ : ∀ b, AddChar (Fin (u b).rank → ℤ) ℂ),
          (∀ b, b2_IsRiemannForm _ (u b).filtration (Q b)) ∧
          (∀ b l, ‖χ b l‖ = 1) ∧
          (∀ b, Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
            (fibreLine A L (q b)).module (u b) (Q b) (χ b) 1))

#print axioms relativeAmpleLine_fibreAppellHumbert_target

/-- Given a normalized inversion action and marked lifts, evaluate the fibre characters
and the Hermitian pairings of the same factor coordinates.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 and Prop. 4.7.2
(checked against source). -/
def relativeSymmetricLine_markedHalfPeriodComparison_target : Prop :=
  ∀ {B : Type} [TopologicalSpace B]
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
    letI : GrpObj A.total := A.group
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
        ∀ (φ : ((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module)
          (hzero : η[A.total].left ≫ ι[A.total].left = η[A.total].left)
          (hfixed : j.left ≫ ι[A.total].left = j.left)
          (a : unit T.left ≅ unit T.left)
          (τ : abelianPeriodLattice X → C(B, ComplexPoint torsion))
          (Q : ∀ b, LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
          (χ : ∀ b, AddChar (Fin (u b).rank → ℤ) ℂ),
          (RelativeSymmetricLineTorsion.fixedLineAction L ι[A.total].left η[A.total].left hzero φ =
            Iso.refl _) →
          (RelativeSymmetricLineTorsion.fixedLineAction L ι[A.total].left j.left hfixed φ =
            scalarActionIso (L.pullback j.left).module a) →
          (∀ b w, Point.map incl (τ w b) = relTorus_fibreIncl M A (q b) ((u b).cover
            ((2 : ℂ)⁻¹ • b5_lattice _ (u b).filtration (ν b w)))) →
          (∀ b, b2_IsRiemannForm _ (u b).filtration (Q b)) →
          (∀ b l, ‖χ b l‖ = 1) →
          (∀ b, Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
            (fibreLine A L (q b)).module (u b) (Q b) (χ b) 1)) →
          let scalar : Γ(torsion.left, ⊤) := (frameScalar a ⊤ : Γ(T.left, ⊤))
          (∀ w v, Continuous fun b ↦ b5_H _ (u b).filtration (u b).weightOne (Q b)
            (b5_lattice _ (u b).filtration (ν b w)) (b5_lattice _ (u b).filtration (ν b v))) ∧
          ∀ b w, χ b (ν b w) * (b5_chi _ (Q b) (ν b w) : ℂ) =
            Point.evaluate ⊤ scalar (τ w b)

#print axioms relativeSymmetricLine_markedHalfPeriodComparison_target

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
