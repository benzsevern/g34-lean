module

public import HodgeLean.Papers.G34.MarkedSupplierChartPairingProofs

/-! # Pairing of the marked supplier charts

Unit G4 (b).

**Claimed.**
1. The roots of every marked printed cover `cover s` are involutions, hence real
   (`w g w⁻¹ = g⁻¹` with `w = 1`), and their product is one.
2. Every retained chart `chart b` (whose tuple is the base roots `roots printedCoverBase`) has a
   `SupplierChartPairing`: implication from 1 through `supplierChartPairing_of_real`
   (unit G4 (a)).
3. The value `markedSupplierChartPairing b : SupplierChartPairing (chart b)` (one classical choice
   from 2), characterised by `2 r = #exponents` and the pair sums of its fields.

**Not claimed.** No branch enumeration and no tower (units G3a, G3); the pairing value is one
choice, and no statement says which pairing it is.
-/

@[expose] public section

noncomputable section

open HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.Papers

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

/-- **The marked roots are real.** Every root of `cover s` is an involution, so it is conjugate
to its inverse by `1`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §9 (`sec:g34`), line 545 (the reflections of `G_{34}`
are involutions, so the branch classes are real), checked against source;
`printedNielsen_matrix_sq`. -/
theorem markedRoots_real (s : PrintedCoverIndex) :
    ∀ g ∈ OrderedSupplierRank.roots s, ∃ w : PrintedReflectionGroup, w * g * w⁻¹ = g⁻¹ :=
  markedRoots_real_aux s

/-- **The marked roots have product one.**
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §3.1, line 165 (Nielsen class: `g₁ ⋯ g_r = 1`),
checked against source;
`b4_nielsen_of_sameComponent`. -/
theorem markedRoots_prod (s : PrintedCoverIndex) :
    (OrderedSupplierRank.roots s).prod = 1 :=
  markedRoots_prod_aux s

/-- **G4 (b), existence.** Every retained chart has a pairing of its exponent list.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), Theorem 5.1 (`thm:brauer`), proof, line 343, and
§4.1, line 254 (every exponent is `m/2`), checked against source. -/
theorem markedSupplierChartPairing_nonempty (b : support) :
    Nonempty (SupplierChartPairing (OrderedSupplierRank.chart b)) :=
  markedSupplierChartPairing_nonempty_aux b

/-- **G4 (b).** The pairing of the retained chart `chart b`, one classical choice from
`markedSupplierChartPairing_nonempty`; characterised by `markedSupplierChartPairing_two_mul_r`
and `markedSupplierChartPairing_pair_sum`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 256 (branch points ordered so that
`α_{2i} = −α_{2i−1}`), checked against source. -/
def markedSupplierChartPairing (b : support) :
    SupplierChartPairing (OrderedSupplierRank.chart b) :=
  Classical.choice (markedSupplierChartPairing_nonempty b)

/-- The pairing has `2 r = #exponents` index slots.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, lines 249 and 256 (`2r` branch points),
checked against source. -/
theorem markedSupplierChartPairing_two_mul_r (b : support) :
    2 * (markedSupplierChartPairing b).r =
      (supplier_chart_exponents (OrderedSupplierRank.chart b)).length :=
  SupplierChartPairing.two_mul_r _

/-- The pairing's pairs have sum `m`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 256, checked against source. -/
theorem markedSupplierChartPairing_pair_sum (b : support)
    (i : Fin (markedSupplierChartPairing b).r) :
    (supplier_chart_exponents (OrderedSupplierRank.chart b))[(markedSupplierChartPairing b).σ
        ⟨2 * i.val, by omega⟩] +
      (supplier_chart_exponents (OrderedSupplierRank.chart b))[(markedSupplierChartPairing b).σ
        ⟨2 * i.val + 1, by omega⟩] = (OrderedSupplierRank.chart b).m :=
  (markedSupplierChartPairing b).pair_sum i

/-- The chart tuple is the base roots, so 1 applies to it. -/
example (b : support) :
    (OrderedSupplierRank.chart b).classList = OrderedSupplierRank.roots printedCoverBase := rfl

end HodgeLean.Papers.G34
