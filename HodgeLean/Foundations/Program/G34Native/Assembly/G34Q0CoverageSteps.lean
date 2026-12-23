module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageStepsProofs

/-! # Three one-step inputs of G34 Q0 unit 8

Scope. For one marked Weil model `K`, its fibres `D` at level `n ≥ 3` and continuity `hc` of
their classifying map, the module states three inputs of the unit 8 coverage and local inverse
bodies in `G34Q0CoverageProofs`:

* `paperPoint_exists_normalizedMarking`: at the exact classifying point of a period `m` there is
  a normalized marking, and every local marked period chart through that marking reads back `m`
  at that point;
* `localMarkedPeriodChart_weilIso`: at every point `b` of a chart, the Weil structure of the
  period pair at `C.period b` is isomorphic to the Weil structure of the presenting pair of the
  continued marking;
* `paperPoint_analytification_isHom`: the exact classifying map is holomorphic from the period
  domain to the analytification of the paper component.

Not claimed here: the existence of local marked period charts (unit 7,
`paperFamily_hasLocalMarkedPeriodChart`) and smoothness of the paper component. The unit 8
bodies take both as inputs.
-/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families
open Filter Set TopologicalSpace

namespace HodgeLean.Foundations.Program.G34Native.G34Q0Coverage

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod G34PaperInverseCharts

/-- At the classifying point of a period `m` there is a normalized marking such that every
local marked period chart through it has period `m` at that point.
Source: G34 v1.5, §2.1 `subsec:moduli` and Lemma `lem:constancy`, TeX 149–150 and 209–214
(checked against source). -/
theorem paperPoint_exists_normalizedMarking {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] (m : wtr_Domain 4) :
    ∃ seed : PaperFibreMarking K D hn (K.paperPoint D hc m),
      ∀ (U : Opens (ComplexPoint (K.paper D))) (hm : K.paperPoint D hc m ∈ U)
        (C : PaperLocalMarkedPeriodChart K D hn U ⟨K.paperPoint D hc m, hm⟩ seed),
        C.period ⟨K.paperPoint D hc m, hm⟩ = m :=
  paperPoint_exists_normalizedMarking_aux K D hn hc m

/-- On a local marked period chart, the Weil structure of the period pair at `C.period b` is
isomorphic to the Weil structure presenting the actual fibre at `b`.
Source: G34 v1.5, Definition `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and
149–151 (checked against source). -/
theorem localMarkedPeriodChart_weilIso {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] {U : Opens (ComplexPoint (K.paper D))}
    {y : U} {seed : PaperFibreMarking K D hn y.val}
    (C : PaperLocalMarkedPeriodChart K D hn U y seed) (b : U) :
    WeilModuli.WeilStructure.Iso (objPair D.obj D.thetaType D.w (C.period b)).2
      (C.fibre b).presentation.pair.2 :=
  localMarkedPeriodChart_weilIso_aux K D hn C b

/-- The exact classifying map is holomorphic from the period domain to the analytification
of the paper component.
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–151 and
369–370 (checked against source). -/
theorem paperPoint_analytification_isHom {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) (wtr_Domain 4))
      (f4_analytification (K.paper D)) (K.paperPoint D hc) :=
  paperPoint_analytification_isHom_aux K D hn hc

#print axioms paperPoint_exists_normalizedMarking
#print axioms localMarkedPeriodChart_weilIso
#print axioms paperPoint_analytification_isHom

end HodgeLean.Foundations.Program.G34Native.G34Q0Coverage
