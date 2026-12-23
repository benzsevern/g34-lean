module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46TailWeightsProofs

/-! # Tail weights of Milne's group (h46 unit HF-4.8)

For `u` in Milne's group of the actual marked Jacobian and a tail `j` with sign
`t_j = -sign (weight j) ∈ (ℤ/m)ˣ` (the frame's excluded unit), the transported action `tailAct s u j` scales the wedge of the
canonical signed frame (a basis of `⨆_{t ≠ t_j} V_{j,t}`) by `det(u | E_{χ^{t_j}})⁻¹`, where
`E_{χ^{t_j}} = rfd_eigen (markedJacobianRep s) H_j (χ_j ^ t_j)` is the `χ_j^{t_j}`-eigenspace of
the copy's subgroup on `ℂ ⊗ H¹(J(s))`.

Route: `tailAct s u j` preserves every eigenspace `V_{j,t}` of the frame action (HF-4.4); the quotient pullback carries
`V_{j,t}` onto `E_{χ^t}` (HF-4.5) and intertwines `tailAct s u j` with `u` (HF-3), so
`det(tailAct | V_{j,t}) = det(u | E_{χ^t})`. The frame action is semisimple with eigenvalues the primitive `m`-th roots,
so `det(tailAct) = ∏_t det(u | E_{χ^t})`, and this is `1`: the form `ω s` (HF-4.6) is deck invariant (HF-4.6a), hence
pairs `E_{χ^t}` perfectly with `E_{χ^{-t}}`, and `u` preserves it, so `rfd_det_mul_of_pairing` gives
`det(u | E_{χ^t}) det(u | E_{χ^{-t}}) = 1`, with `t ≠ -t` because `m ≥ 3`. Then `complement_eigenwedge_weight_of_eq`
gives the weight.

Scope: the tail half of the balanced weights. Implication from HF-3, HF-4.4, HF-4.5, HF-4.6 and
HF-4.6a. Nothing about the head weight (HF-4.7c) or the balance (HF-4.10) is claimed.

CONVENTION: paper fixes t_i = sign n_i (l.288) and works with det M_σ of character e_σ (l.275),
supplying both lines det M_σ ⊕ det M_σ̄ (l.318); here the tail exponent is t_j = −sign (weight j),
the frame's excluded unit (`tailWeight`), and the head line is σ̄, the orientation the Lean objects force. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.8, tail weights.** For `u` in Milne's group of the actual marked Jacobian, the
transported action on the `j`-th tail scales the wedge of the canonical signed frame by the
inverse of `det(u | E_{χ_j^{t_j}})`, the determinant of `u` on the `χ_j^{t_j}`-eigenspace of the
copy's subgroup in `ℂ ⊗ H¹(J(s))`, with `t_j = -sign (weight j)` (the frame's excluded unit, for
the head line `W.Vs = det M_σ̄`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (`U` acts trivially on the top
cohomology of `P_i` since it preserves the polarization, so `Z_i` has character
`-a(χ_i^{t_i})`), TeX line 298 of weil-qsqrt3-v1.5.tex (checked against
source); template `g32rep_det_restrict` (G32 v0.16, Subsection 4.2). -/
public theorem tailWeight (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    ExteriorAlgebra.map (MilneTailStability.tailAct s u j)
        (MarkedCoupledTail.complementWedge (canonicalSignedFrame.vectors s j)) =
      (LinearMap.det (rfd_eigenAct (markedJacobianRep s) (expansion.subgroup (row(j)))
          (expansion.character (row(j)) ^
            ((if 0 ≤ expansion.weight (row(j)).val then -1 else 1 : (ZMod (order(j)))ˣ) :
              ZMod (order(j))).val)
          u ((milneForm_spec s).2.2 u hu).1))⁻¹ •
        MarkedCoupledTail.complementWedge (canonicalSignedFrame.vectors s j) :=
  Prop46TailWeightsProofs.tailWeight_aux s j hu

/-- The exponent convention: the sign `-1` in `(ℤ/3)ˣ` is the exponent `2 = 3 - 1`. -/
example : ((-1 : (ZMod 3)ˣ) : ZMod 3).val = 2 := by decide

end Prop46

#print axioms Prop46.tailWeight

end HodgeLean.Foundations.Program.G34Native
