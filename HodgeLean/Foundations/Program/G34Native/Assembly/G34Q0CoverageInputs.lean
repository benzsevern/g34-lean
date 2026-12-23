module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageInputsProofs

/-! # Three classical inputs of the G34 Q0 unit 8 steps

Scope. For one marked Weil model `K` and its fibres `D` at level `n ≥ 3`, the module states
the three inputs from which `G34Q0CoverageStepsProofs` derives the unit 8 steps:

* `paperPoint_exists_periodMarking`: at the classifying point of a period `m` the paper fibre
  carries a marking whose cover filtration is the graph of `m` in its own coordinates (the
  tautological marking of the fibre of `D` at `m`);
* `objPair_weilIso_of_periodMarking`: a paper-fibre marking whose cover filtration is the graph
  of `τ` presents a Weil pair isomorphic to the pair of `D` at `τ`;
* `weilClassifyingMap_analytification_isHom`: for `n ≥ 3` and a continuous Weil classifying map,
  that map is holomorphic into the analytification of the whole Weil fine moduli.

The unit 8 steps are the implication from these three inputs: S3.1 is the readback of the
first input through `PaperFibreMarking.filtration_map_eq_abelianF`, S3.2 is the second input at
a chart value, and S4.1 is the restriction of the third to the open paper component. The one-step
inputs of L1–L3 are stated in `G34Q0CoverageInputSteps`. Not claimed here: the local marked
period charts of unit 7 and smoothness of the paper component.
-/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families

namespace HodgeLean.Foundations.Program.G34Native.G34Q0Coverage

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod

/-- At the classifying point of a period `m`, the paper fibre carries a marking whose cover
filtration is the graph of `m` in the marking's own coordinates.
Consumer: `paperPoint_exists_normalizedMarking_aux`
(`G34Q0CoverageStepsProofs.lean:91`, S3.1).
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–150 and 371
(checked against source). -/
theorem paperPoint_exists_periodMarking {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : wtr_Domain 4) :
    ∃ mark : PaperFibreMarking K D hn (K.paperPoint D hc m),
      letI : IsIntegral (paperFibre K D hn (K.paperPoint D hc m)).left :=
        b1_baseChange_isIntegral_of_field (K.paperFamily D hn) (K.paperPoint D hc m).left
      letI := mark.projective
      mark.uniformization.filtration = (BoundaryPeriodTorus.filtration m).map
        (mark.coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ) :=
  paperPoint_exists_periodMarking_aux K D hn hc m

/-- A paper-fibre marking whose cover filtration is the graph of `τ` presents a Weil pair
isomorphic to the Weil pair of `D` at `τ`.
Consumer: `localMarkedPeriodChart_weilIso_aux` (`G34Q0CoverageStepsProofs.lean:122`, S3.2).
Source: G34 v1.5, Definition `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and
149–151 (checked against source); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), Proposition 1.2.1 and Appell–Humbert Theorem 2.2.3 (checked against source). -/
theorem objPair_weilIso_of_periodMarking {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (mark : PaperFibreMarking K D hn x) (τ : wtr_Domain 4)
    (hτ : letI : IsIntegral (paperFibre K D hn x).left :=
        b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left
      letI := mark.projective
      mark.uniformization.filtration = (BoundaryPeriodTorus.filtration τ).map
        (mark.coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ)) :
    WeilModuli.WeilStructure.Iso (objPair D.obj D.thetaType D.w τ).2
      mark.presentation.pair.2 :=
  objPair_weilIso_of_periodMarking_aux K D hn mark τ hτ

/-- The Weil classifying map of `D` is holomorphic from the period domain into the
analytification of the whole Weil fine moduli.
Consumer: `paperPoint_analytification_isHom_aux` (`G34Q0CoverageStepsProofs.lean:135`, S4.1).
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–151 and
368–370 (checked against source). -/
theorem weilClassifyingMap_analytification_isHom {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (Over.mk K.πK).hom] [QuasiCompact (Over.mk K.πK).hom]
    [IsSeparated (Over.mk K.πK).hom] :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) (wtr_Domain 4))
      (f4_analytification (Over.mk K.πK)) (weilClassifyingMap K.ptK D.obj D.thetaType D.w) :=
  weilClassifyingMap_analytification_isHom_aux K D hn hc

#print axioms paperPoint_exists_periodMarking
#print axioms objPair_weilIso_of_periodMarking
#print axioms weilClassifyingMap_analytification_isHom

end HodgeLean.Foundations.Program.G34Native.G34Q0Coverage
