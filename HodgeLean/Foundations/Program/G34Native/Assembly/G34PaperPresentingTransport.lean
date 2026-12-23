module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperPresentingTransportProofs

/-! # Presenting transport on the G34 paper family

The evaluations are an implication from the universal family of the fine Weil model.
On a preconnected open of the retained-order component selected by the marked origin,
the normalized multiplicative product intertwines the generator and carries each ordered
level point from the seed to its corresponding target point.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperPresentingTransport

open G34PaperHmwc G34PaperLocalMarkedPeriod

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

set_option maxHeartbeats 400000 in
/-- The affine universal Weil generator and the ordered level sections give continuous
evaluations on the paper family over any open. They agree pointwise with every presenting
pair through its specified fibre isomorphism.
Source: Severn, G34 v1.5, §2.1 `def:weiltype` and `subsec:moduli`,
TeX 139–141 and 149–151 (checked against source). -/
theorem exists_paperPresentingEvaluation {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) :
    ∃ (act : C(PaperOpenPoints K D hn U, PaperOpenPoints K D hn U))
      (level : Fin (2 * 8) → C(U, PaperOpenPoints K D hn U)),
      RealizesPresentations hn U act level :=
  exists_paperPresentingEvaluation_aux K D hn U

set_option maxHeartbeats 400000 in
/-- The normalized multiplicative product carries the presenting generator and each ordered
level point from the seed to the given presentation at the target.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli` (TeX 149–151) for the universal family
and §3.2 `lem:constancy` (TeX 209–214) for flatness on a Hurwitz component
(checked against source). This Lean comparison concerns the retained-order fine
component selected by the marked origin and carries each indexed level point. -/
theorem paperPresenting_transport {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) [PreconnectedSpace U]
    (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hbase : ∀ x, product.fibre y x = x)
    (hmul : ∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z)
    (act : C(PaperOpenPoints K D hn U, PaperOpenPoints K D hn U))
    (level : Fin (2 * 8) → C(U, PaperOpenPoints K D hn U))
    (hrealizes : RealizesPresentations hn U act level)
    (b : U) (P : PaperFibrePresentation K D b.val) :
    (∀ x, Point.map (presentingGenerator hn P) (product.fibre b x) =
      product.fibre b (Point.map (presentingGenerator hn seed.presentation) x)) ∧
    ∀ i, presentingLevel hn P i = product.fibre b (presentingLevel hn seed.presentation i) :=
  paperPresenting_transport_aux K D hn U y seed hP product hbase hmul act level hrealizes b P

#print axioms exists_paperPresentingEvaluation
#print axioms paperPresenting_transport

end HodgeLean.Foundations.Program.G34Native.G34PaperPresentingTransport
