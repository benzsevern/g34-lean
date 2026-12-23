module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperLocalMarkedPeriod

/-! # G34 Q0 unit 8 coverage and analytic local inverses

The implication uses smoothness of the exact paper component and the unit 7 marking chart
to give coverage. In relative dimension sixteen it supplies the target analytic charts and
the local inverse contract for the same classifying map. The orbit comparison belongs to unit 9.
-/

public section

open AlgebraicGeometry TopologicalSpace HodgeLean.Papers HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native.G34Q0Coverage

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod G34PaperInverseCharts

local notation "B" => wtr_Domain 4
local notation "V" => (Fin (4 ^ 2) → ℂ)

/-- The smooth paper origin component is connected in the complex topology.
Source: G34 v1.5, §2.1 and proof of `thm:transfer`, TeX 149–150 and 371
(checked against source), and `AlgebraicGeometry.ComplexPoint.connectedSpace`. -/
theorem paperComponent_connectedSpace {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [Smooth (K.paper D).hom] [IsSeparated (K.paper D).hom] :
    ConnectedSpace (ComplexPoint (K.paper D)) :=
  paperComponent_connectedSpace_aux K D hn

/-- The actual line of every representing Weil pair is symmetric on the paper fibre.
Source: G34 v1.5, §2.1, TeX 149–150 (checked against source), with
`WeilStructure.symmetric`, `PaperFibrePresentation.fibreIso` and the inversion transport
from `gluedFamily_fibreIso_spec`. -/
theorem paperFibrePresentation_isSymmetric {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x) : P.IsSymmetric hn :=
  paperFibrePresentation_isSymmetric_aux K D hn x P

/-- The smooth target has a sixteen-dimensional complex manifold atlas whose induced analytic
structure agrees in both directions with the analytification on the same complex points.
Source: G34 v1.5, §2.1, TeX 149–150 (checked against source), and
`f4_isHolFun_iff_contMDiffOn`. -/
theorem paperComponent_targetAtlas {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [SmoothOfRelativeDimension (4 ^ 2) (K.paper D).hom] :
    ∃ A : PaperInverseManifoldAtlas (ComplexPoint (K.paper D)),
      an_IsHom (f4_analytification (K.paper D)) A.analyticSpace id ∧
        an_IsHom A.analyticSpace (f4_analytification (K.paper D)) id :=
  paperComponent_targetAtlas_aux K D hn

private theorem localMarkedPeriodCharts {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom] (x : ComplexPoint (K.paper D)) :
    paperFamily_hasLocalMarkedPeriodChart_target K D hn x :=
  paperFamily_hasLocalMarkedPeriodChart K D hn x
    ⟨⊤, by simp, fun b P ↦ paperFibrePresentation_isSymmetric K D hn b.val P⟩

/-- Every complex point of the marked origin component is the classifying point of a period.
Source: G34 v1.5, §2.1, `lem:constancy` and proof of `thm:transfer`,
TeX 149–150, 209–214 and 369–371 (checked against source). -/
theorem paperPoint_surjective {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom] :
    Function.Surjective (K.paperPoint D hc) :=
  paperPoint_surjective_aux K D hn hc (paperComponent_connectedSpace K D hn)
    (localMarkedPeriodCharts K D hn)

/-- The exact marked classifying map has analytic local inverses into the period domain.
Source: G34 v1.5, §2.1 and proof of `thm:transfer`, TeX 149–150 and 369–371
(checked against source). -/
theorem paperPoint_hasAnalyticLocalInverses {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [SmoothOfRelativeDimension (4 ^ 2) (K.paper D).hom] :
    HolomorphicPullback.HasAnalyticLocalInverses
      (an_manifoldSpace V B) (f4_analytification (K.paper D)) (K.paperPoint D hc) :=
  paperPoint_hasAnalyticLocalInverses_aux K D hn hc (paperComponent_targetAtlas K D hn) (by
    letI : Smooth (K.paper D).hom := SmoothOfRelativeDimension.smooth (4 ^ 2) (K.paper D).hom
    exact localMarkedPeriodCharts K D hn)

#print axioms paperComponent_connectedSpace
#print axioms paperFibrePresentation_isSymmetric
#print axioms paperComponent_targetAtlas
#print axioms paperPoint_surjective
#print axioms paperPoint_hasAnalyticLocalInverses

end HodgeLean.Foundations.Program.G34Native.G34Q0Coverage
