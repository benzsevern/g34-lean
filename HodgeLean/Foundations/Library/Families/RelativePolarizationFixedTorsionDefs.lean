module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs

/-! # Finite étale inversion-fixed locus and marked half-period lifts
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

/-- The fixed scheme of inversion is finite étale, with its symmetry normalized along zero.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.2.5 and Lemma 4.6.3
(checked against source). -/
def relativeSymmetricLine_inversionFixedAction_target : Prop :=
  ∀ (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (L : Line A.total.left),
    letI : GrpObj A.total := A.group
    Nonempty (((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module) →
      let T := equalizer ι[A.total] (𝟙 A.total)
      let j := equalizer.ι ι[A.total] (𝟙 A.total)
      let torsion := Over.mk (T.hom ≫ M.hom)
      IsFinite T.hom ∧ Etale T.hom ∧
      ∃ (φ : ((Scheme.Modules.pullback ι[A.total].left).obj L.module) ≅ L.module)
        (hzero : η[A.total].left ≫ ι[A.total].left = η[A.total].left)
        (hfixed : j.left ≫ ι[A.total].left = j.left)
        (a : unit T.left ≅ unit T.left),
        let scalar : Γ(torsion.left, ⊤) := (frameScalar a ⊤ : Γ(T.left, ⊤))
        RelativeSymmetricLineTorsion.fixedLineAction L ι[A.total].left η[A.total].left hzero φ =
          Iso.refl _ ∧
        RelativeSymmetricLineTorsion.fixedLineAction L ι[A.total].left j.left hfixed φ =
          scalarActionIso (L.pullback j.left).module a ∧
        a ≪≫ a = Iso.refl _ ∧
        (∀ x : ComplexPoint torsion, (Point.evaluate ⊤ scalar x) ^ 2 = 1)

#print axioms relativeSymmetricLine_inversionFixedAction_target

/-- The half-period in each marked period class lifts continuously to the inversion equalizer.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Prop. 1.2.5
(checked against source). -/
def relativeMarkedHalfPeriod_lifts_target : Prop :=
  ∀ {B : Type} [TopologicalSpace B]
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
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
        ∃ τ : abelianPeriodLattice X → C(B, ComplexPoint torsion),
          ∀ b w, Point.map incl (τ w b) = relTorus_fibreIncl M A (q b) ((u b).cover
            ((2 : ℂ)⁻¹ • b5_lattice _ (u b).filtration (ν b w)))

#print axioms relativeMarkedHalfPeriod_lifts_target

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
