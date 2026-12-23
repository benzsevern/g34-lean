module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenDefs
public import HodgeLean.Papers.G34.PairedRamificationParity
public import HodgeLean.Foundations.Program.CyclotomicComponents

/-!
# The P-3 content of Proposition 4.6: the signed component is nonzero

* `schoenDetLine_eq_cyc_line`: for deck-compatible coordinates `e`, the determinant line
  `schoenDetLine s j t` of the canonical frame is the cyclotomic determinant line of `e` at the
  embedding `ζ_m ↦ root j ^ t` (`cyc_line_rootEmbedding`).
* `schoenDetLine_components`: a nonzero rational Weil wedge decomposes along the lines
  `schoenDetLine s j t`, `t` a unit mod `m`, with EVERY component nonzero
  (`cyc_wedge_unit_components`, the library form of R6). The degree `2 * (rank / 2)` is positive
  because the rank is positive (`row_rank_pos`) and even (`marked_retained_rank_mod_two`).
* `schoenSignedComponent_supplied`: the named proposition `Prop46.SchoenSignedComponent` holds
  (the component on the signed line `schoenSignedUnit j` is one of them).

Claimed: these statements on every fibre `s` and copy `j`. Not claimed: P-1, P-2, the Schoen
input or `hCor47` itself.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- For deck-compatible coordinates, the determinant line of the canonical frame at the unit `t`
is the cyclotomic determinant line at the embedding sending `ζ_m` to `root j ^ t`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, `V_t` indexed by the embeddings of
`F_χ = ℚ(μ_m)` and `det V_t` (lines 228-230), checked against source;
`cyc_line_rootEmbedding`, `SignedFrame.ofCanonical_action`. -/
public theorem schoenDetLine_eq_cyc_line (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j))
    (t : (ZMod (order(j)))ˣ) :
    schoenDetLine s j t = cyc_line e (cyc_rootEmbedding (canonicalSignedFrame.primitive j) t) := by
  rw [cyc_line_rootEmbedding e _ he]
  rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Statement 2 (decomposition along `schoenDetLine`).** For deck-compatible coordinates,
every nonzero rational Weil wedge decomposes along the determinant lines of the canonical frame,
with a nonzero component on every line.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (line 309: the class is
nonzero under every embedding), checked against source; `cyc_wedge_unit_components`,
`row_rank_pos`, `marked_retained_rank_mod_two`. -/
public theorem schoenDetLine_components (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j))
    {w : ⋀[ℚ]^(2 * (rank s (row(j)) / 2)) (HQ (Q₀ s j).X 1)} (hw : w ∈ cyc_wedges e)
    (hw0 : w ≠ 0) :
    ∃ c : (ZMod (order(j)))ˣ →
        ⋀[ℂ]^(2 * (rank s (row(j)) / 2)) (ℂ ⊗[ℚ] HQ (Q₀ s j).X 1),
      (∀ t, c t ∈ schoenDetLine s j t) ∧
      HodgeBlocks.complexifyWedge _ w = ∑ t, c t ∧ ∀ t, c t ≠ 0 := by
  haveI : FiniteDimensional ℚ (HQ (Q₀ s j).X 1) :=
    (torusCohomology_cupProductOf (Q₀ s j).X).finite
  have hh : 0 < 2 * (rank s (row(j)) / 2) := by
    have hpar := marked_retained_rank_mod_two s (row(j))
    have hpos := row_rank_pos s j
    omega
  obtain ⟨c, hc, hsum, hne⟩ := cyc_wedge_unit_components hh e _ he
    (canonicalSignedFrame.primitive j) hw hw0
  refine ⟨c, fun t => ?_, hsum, hne⟩
  rw [schoenDetLine_eq_cyc_line s j e he t, cyc_line_rootEmbedding e _ he]
  exact hc t

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-3.** The named proposition `SchoenSignedComponent` holds:
for deck-compatible coordinates, every nonzero rational Weil wedge has a nonzero component on the
signed line `schoenSignedUnit j`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 307-309),
checked against source; `schoenDetLine_components`. -/
public theorem schoenSignedComponent_supplied : SchoenSignedComponent := by
  intro s j e he w hw hw0
  obtain ⟨c, hc, hsum, hne⟩ := schoenDetLine_components s j e he hw hw0
  exact ⟨c, hc, hsum, hne _⟩

#print axioms schoenDetLine_eq_cyc_line
#print axioms schoenDetLine_components
#print axioms schoenSignedComponent_supplied

end Prop46

end HodgeLean.Foundations.Program.G34Native
