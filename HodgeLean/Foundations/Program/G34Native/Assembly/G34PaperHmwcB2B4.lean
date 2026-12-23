module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB2B4Proofs

/-! # Cubic pairing and normalized sign detection on the graph fibres

Implication from the normalized actions and Chern data of the difference line,
and from cubic factor coordinates in an identified loop marking. -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity

open BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

/-- The graph half-period actions detect a symmetric line with zero rational
Chern class.
Source: G34 v1.5, §2.1 and §6, proof of thm:transfer, TeX lines 139–150 and
369–371 (checked against source); Birkenhake–Lange, Complex Abelian Varieties,
2nd ed. (2004), Proposition 4.7.2. -/
theorem graphLine_trivial_of_chern_zero_and_signs (m : B) :
    let X := ((F).univ m).X
    ∀ (L : Line X.left)
      (N : NormalizedInversion L ι[X].left η[X].left),
      rationalChernClass X
        (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0 →
      GraphSignValues m L N (fun _ : Λ ↦ (1 : ℂ)) →
      Nonempty (L.module ≅ unit X.left) :=
  G34PaperHmwcB2B4Proofs.graphLine_trivial_of_chern_zero_and_signs_aux m

/-- The line with untranslated cubic factor coordinates has the triple of
the model Riemann pairing in the specified ordered loop marking.
Source: G34 v1.5, §2.1 and §6, proof of thm:transfer, TeX lines 139–150 and
371 (checked against source); Birkenhake–Lange, Complex Abelian Varieties,
2nd ed. (2004), Theorem 2.1.2 (citation not checked against the text). -/
theorem chernPairing_of_cubicFactorCoordinates
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (ν : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (hloop : ∀ (l : abelianPeriodLattice X) (r : ℝ),
      u.cover ((r : ℂ) • b5_lattice (Fin u.rank → ℤ) u.filtration (ν l)) =
        abelianLatticeLoop X l (r : UnitAddCircle))
    (hfactor : HasFactorCoordinates X L.module u Q 3 0)
    (l v : abelianPeriodLattice X) :
    bh4_periodPair X l v
        (rationalChernClass X
          (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)))) =
      3 * (Q (ν l) (ν v) : ℚ) :=
  G34PaperHmwcB2B4Proofs.chernPairing_of_cubicFactorCoordinates_aux X L u Q hQ ν hloop hfactor l v

#print axioms graphLine_trivial_of_chern_zero_and_signs
#print axioms chernPairing_of_cubicFactorCoordinates

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity
