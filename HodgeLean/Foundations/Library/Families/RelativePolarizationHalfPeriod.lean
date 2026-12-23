module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationHalfPeriodProofs

/-! # Relative polarization in marked half-period coordinates

The comparison takes a continued integral marking, actual fibre factor coordinates
and a normalized relative lift of inversion. It gives continuity of the Hermitian
entries and recovers the full semicharacter from the given lifts.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion (fixedLineAction)
open HodgeLean.Foundations.Library.Families.SymmetricFlatLine (fixedLineActionHasScalar)
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

/-- The Hermitian entries of the actual line factors vary continuously on pairs
of periods in the integral product marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Prop. 1.1.2,
Lemma 1.3.1, Thm. 2.2.3, Lemma 4.6.3 and Prop. 4.7.2 (checked against source).
The continuity uses the family marking and the Chern class of the line. -/
theorem continuous_markedHermitianPairing
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) :
    letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    ∀ (u : ∀ b, MarkedUniformization (b1_complexFiber A (q b)).total)
      (ν : ∀ b, abelianPeriodLattice X ≃+ (Fin (u b).rank → ℤ)),
      (∀ b w (t : ℝ), (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (ν b w)) =
        abelianLatticeLoop (b1_complexFiber A (q b)).total (mark.lattice b w)
          (t : UnitAddCircle)) →
      ∀ (Q : ∀ b, LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
        (χ : ∀ b, AddChar (Fin (u b).rank → ℤ) ℂ),
        (∀ b, b2_IsRiemannForm _ (u b).filtration (Q b)) →
        (∀ b l, ‖χ b l‖ = 1) →
        (∀ b, Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
          (fibreLine A L (q b)).module (u b) (Q b) (χ b) 1)) →
        ∀ w v, Continuous fun b ↦ b5_H _ (u b).filtration (u b).weightOne (Q b)
          (b5_lattice _ (u b).filtration (ν b w)) (b5_lattice _ (u b).filtration (ν b v)) :=
  continuous_markedHermitianPairing_aux M A q L hP X mark

/-- On one marked fibre, the normalized inversion acts at a half-period
by the full semicharacter of the doubled lift.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3
and Prop. 4.7.2 (checked against source). -/
theorem normalizedInversion_halfPeriodScalar
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) (u : MarkedUniformization X)
    (e : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (hloop : ∀ v (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (e v)) =
      abelianLatticeLoop X v (t : UnitAddCircle))
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
    (hQ : b2_IsRiemannForm _ u.filtration Q) (hχ : ∀ l, ‖χ l‖ = 1)
    (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
    (φ : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
    (hzero : η[X].left ≫ ι[X].left = η[X].left)
    (hnormal : fixedLineAction L ι[X].left η[X].left hzero φ = Iso.refl _)
    (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left)
    (hhalf : p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l))
    (c : ℂ) (hscalar : fixedLineActionHasScalar L ι[X].left p.left hp φ c) :
    χ l * (b5_chi _ Q l : ℂ) = c :=
  normalizedInversion_halfPeriodScalar_aux X L u e hloop Q χ hQ hχ coords φ hzero hnormal
    l p hp hhalf c hscalar

/-- At a point lifted to the inversion fixed scheme, restriction to the actual
fibre carries the normalized action and identifies its scalar with the
evaluation on the lift.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3
and Prop. 4.7.2 (checked against source), together with functorial pullback. -/
theorem normalizedInversion_fibreScalar_of_fixedLift
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M)
    (L : Line A.total.left) :
    letI : GrpObj A.total := A.group
    let F := (b1_complexFiber A σ).total
    let T := equalizer ι[A.total] (𝟙 A.total)
    let j := equalizer.ι ι[A.total] (𝟙 A.total)
    let torsion := Over.mk (T.hom ≫ M.hom)
    let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
      Over.homMk j.left (by
        change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
        rw [← Category.assoc, Over.w j])
    ∀ (φ : (Scheme.Modules.pullback ι[A.total].left).obj L.module ≅ L.module)
      (hzero : η[A.total].left ≫ ι[A.total].left = η[A.total].left)
      (hfixed : j.left ≫ ι[A.total].left = j.left) (a : unit T.left ≅ unit T.left),
      fixedLineAction L ι[A.total].left η[A.total].left hzero φ = Iso.refl _ →
      fixedLineAction L ι[A.total].left j.left hfixed φ =
        scalarActionIso (L.pullback j.left).module a →
      ∀ (x : ComplexPoint torsion) (p : ComplexPoint F),
        Point.map incl x = relTorus_fibreIncl M A σ p →
        ∃ (ψ : (Scheme.Modules.pullback ι[F].left).obj (fibreLine A L σ).module ≅
            (fibreLine A L σ).module)
          (hzeroF : η[F].left ≫ ι[F].left = η[F].left)
          (hp : p.left ≫ ι[F].left = p.left),
          fixedLineAction (fibreLine A L σ) ι[F].left η[F].left hzeroF ψ = Iso.refl _ ∧
          fixedLineActionHasScalar (fibreLine A L σ) ι[F].left p.left hp ψ
            (Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x) :=
  normalizedInversion_fibreScalar_of_fixedLift_aux M A σ L

/-- The two components of the marked half-period comparison follow from
continuity of the marked Hermitian entries and the normalized fibre sign
evaluated at each lifted half-period.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3
and Prop. 4.7.2 (checked against source), and the relative comparison steps. -/
theorem relativeSymmetricLine_markedHalfPeriodComparison :
    relativeSymmetricLine_markedHalfPeriodComparison_target := by
  intro B _ M A q L hP
  let : GrpObj A.total := A.group
  intro X _ _ _ _ mark
  let : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
  let : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
    fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
  intro u ν hloop T j torsion incl φ hzero hfixed a τ Q χ
    hnormal hscalar hτ hQ hχ hcoords
  refine ⟨continuous_markedHermitianPairing M A q L hP X mark u ν hloop Q χ hQ hχ hcoords, ?_⟩
  intro b w
  let F := (b1_complexFiber A (q b)).total
  let e : abelianPeriodLattice F ≃+ (Fin (u b).rank → ℤ) :=
    (mark.lattice b).symm.trans (ν b)
  have he (v : abelianPeriodLattice F) (t : ℝ) :
      (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (e v)) =
        abelianLatticeLoop F v (t : UnitAddCircle) := by
    simpa only [e, AddEquiv.trans_apply, AddEquiv.apply_symm_apply] using
      hloop b ((mark.lattice b).symm v) t
  let p := (u b).cover ((2 : ℂ)⁻¹ • b5_lattice _ (u b).filtration (ν b w))
  obtain ⟨ψ, hzeroF, hp, hnormalF, hscalarF⟩ :=
    normalizedInversion_fibreScalar_of_fixedLift M A (q b) L φ hzero hfixed a hnormal hscalar
      (τ w b) p (hτ b w)
  obtain ⟨coords⟩ := hcoords b
  exact normalizedInversion_halfPeriodScalar F (fibreLine A L (q b)) (u b) e he
    (Q b) (χ b) (hQ b) (hχ b) coords ψ hzeroF hnormalF (ν b w) p hp rfl _ hscalarF

#print axioms continuous_markedHermitianPairing
#print axioms normalizedInversion_halfPeriodScalar
#print axioms normalizedInversion_fibreScalar_of_fixedLift
#print axioms relativeSymmetricLine_markedHalfPeriodComparison

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
