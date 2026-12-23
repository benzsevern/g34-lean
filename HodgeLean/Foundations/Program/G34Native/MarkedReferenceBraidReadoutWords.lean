module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutWordsProofs

/-! # Crossed cocycles on the reference Appendix classes -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout

open HodgeLean.Foundations.Program HodgeLean.Foundations.WeilHermitian
open MarkedReferenceAppendixCells (AppendixCells)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK
local notation "I" => (Fin 4 ⊕ Fin 4)

set_option maxHeartbeats 400000 in
/-- Crossed cocycles on the reference fibre group with the printed Appendix A action and
the printed local values on all twenty powered Appendix classes: the binders `ρ u hu`
of `marked_reference_point_push_readout` and `marked_reference_braid_of_point_push`
are inhabited. Route: the nineteen finite lassos are free generators
(`MarkedFullBaseMeridianDetector.powered_appendix_finite_word_map`, used for the
values at `t ≠ 19` in `MarkedReferenceMeridianPointPushChecks.lean`); the value at
the outer lasso `19` is forced by the sphere relation of the twenty classes, and the
forced values agree with the printed ones because every `T_t` is an involution,
`T_0 ⋯ T_19 = 1` (`printedParabolicTuple_product`) and the parameters lie in `pc_Z`
(the reversed-order relation `reversed_parameter_relation`, and the forward one is the
`pc_Z` condition itself, so either orientation of the sphere relation works).
Source: G34 v1.5, §7, Lemma 7.2 (a parabolic cocycle is fixed by its values on the
lassos) and Appendix A (the tuple `T_t` and the eight basis parameters); M. Dettweiler
and S. Wewers, "Variation of local systems and parabolic cohomology", Israel J. Math.
156 (2006), 157-185, §2 (cocycles on the free group with the product relation). -/
theorem marked_reference_appendix_cocycles :
    ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V),
      (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ i t, u i (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t) :=
  marked_reference_appendix_cocycles_aux

#print axioms marked_reference_appendix_cocycles

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
