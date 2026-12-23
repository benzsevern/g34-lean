module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenProofs
public import HodgeLean.Papers.G34.Assembly.TopCor47H46

/-!
# Top's `hCor47` from the marked Schoen input and the Step 3 units (Schoen consolidation)

* `MarkedSchoenInput.of_full`: the full cyclotomic form of Lemma 4.4 at the selected quotients
  gives `MarkedSchoenInput`, so the premise is no stronger than the paper.
* `markedComplement_topLines_le`. The coordinate unit F0 is the named input `MarkedComplementCoords`.
* `markedSchoenFactors` (Y-2, first half) and `MarkedSchoenFactors.toSchoenDual` (Y-2, second
  half): the dual `y` at `canonicalSignedFrame`, read from the wedges of a `MarkedSchoenFactors`
  package (risk R6: the wedge is kept, not recovered from `SchoenDual`).
* `markedSchoen_hpair`: B0's `hpair` at that `y` from the named units P-1, P-2 and the P-3
  content `SchoenSignedComponent`.
* `g34_top_hCor47_of_markedSchoen`: Top's `hCor47` from `MarkedComplementCoords`,
  `MarkedSchoenInput`, the three units and `hinv`, through bridge B0 (`g34_top_hCor47_of_h46_units`).

Implication from the listed premises; it is not evidence that they hold. -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Symplectic HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct BigOperators

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "Q₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  (markedComplementQuotient s j).Q)
set_option quotPrecheck false in
local notation "m₀" => (fun (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount) =>
  ((OrderedSupplierRank.chart (markedOrderedComplementEquiv j).1).m.totient - 1) *
    rank s (markedOrderedComplementEquiv j).1)
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **F0'.** For deck-compatible coordinates, every primitive determinant line `det V_t` lies in
the sum of the determinant lines of the canonical frame's eigenspaces.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, `V_t` and `W_F(P) ⊗ ℂ = ⊕_t det V_t`
(lines 228-230). -/
public theorem markedComplement_topLines_le (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j)) :
    cyc_topLines e ≤ ⨆ t : (ZMod (order(j)))ˣ, schoenDetLine s j t :=
  SchoenPairing.topLines_le s j e he

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The full cyclotomic form of Lemma 4.4 at the selected quotients implies
`MarkedSchoenInput`: the narrow premise is no stronger than the paper.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, Lemma 4.4 (`lem:schoen`, lines 248-252);
`cyc_rational_rank`. -/
public theorem MarkedSchoenInput.of_full
    (hfull : ∀ (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
      (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j)))),
      cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
        markedComplementDeckAction s j (canonicalGenerator j) →
      cyc_Algebraic (cupProductOf (Q₀ s j).X) e) :
    MarkedSchoenInput :=
  SchoenProofs.markedSchoenInput_of_full_aux hfull

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- A `MarkedSchoenFactors` package exists under the coordinate input F0 and
`MarkedSchoenInput`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (line 292: choose a nonzero
rational algebraic class in `W_{F_χ}(P)`); `MarkedComplementCoords`. -/
public theorem markedSchoenFactors_nonempty (hcoords : MarkedComplementCoords)
    (h : MarkedSchoenInput) : Nonempty MarkedSchoenFactors := by
  choose e he using hcoords
  choose w hw hw0 halg using fun s j => h.supply s j (e s j) (he s j)
  exact ⟨⟨e, he, w, hw, hw0, halg⟩⟩

/-- **Y-2, first half.** The Schoen factors chosen from `MarkedSchoenInput` (one structure
choice; the fields of `MarkedSchoenFactors` characterize it).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (line 292). -/
public def markedSchoenFactors (hcoords : MarkedComplementCoords) (h : MarkedSchoenInput) :
    MarkedSchoenFactors :=
  Classical.choice (markedSchoenFactors_nonempty hcoords h)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Y-2, second half.** The rational Schoen dual at the canonical signed frame: the factor is
the cup class of the chosen wedge in degree `rank`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Spaces, classes and degrees
(line 292) and Lemma 4.4 (lines 248-252). -/
@[expose] public def MarkedSchoenFactors.toSchoenDual (F : MarkedSchoenFactors) :
    SchoenDual canonicalSignedFrame where
  factor s j := HQ.castEquiv (Q₀ s j).X (SchoenProofs.schoenDegree s j)
    ((cupProductOf (Q₀ s j).X).cupWedgeMap _ (F.wedge s j))
  nonzero s j := by
    refine (LinearEquiv.map_ne_zero_iff _).mpr fun h0 => F.wedge_ne s j ?_
    exact ((torusCohomology_cupProductOf (Q₀ s j).X).bijective _).1
      (h0.trans (map_zero _).symm)
  weil s j := SchoenProofs.weil_cast s j (SchoenProofs.schoenDegree s j) _
    (SchoenProofs.weil_mem s j (F.coords s j) (F.coords_spec s j) _ (F.wedge_mem s j))
  degree := schoenDual_degree
  algebraic s := SchoenProofs.external_algebraic s _ (schoenDual_degree s) fun j => by
    rw [SchoenProofs.cast_cast]
    exact F.algebraic s j

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Per-factor pairing.** P-2 and the P-3 content give the top cup of the factor tail `Z_j`
with the cup class of a nonzero rational Weil wedge for deck-compatible coordinates: the
components on `det V_t`, `t ≠ t_j`, pair to zero, and the nonzero `det V_{t_j}` component pairs
to a nonzero class (`SchoenPairing.map_sum_ne_zero`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 307-309). -/
public theorem markedSchoen_factor_pairing (h2 : SchoenFactorTailPairing)
    (h3 : SchoenSignedComponent) (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j))
    (w : ⋀[ℚ]^(2 * (rank s (row(j)) / 2)) (HQ (Q₀ s j).X 1)) (hw : w ∈ cyc_wedges e)
    (hw0 : w ≠ 0)
    (hv : m₀ s j + 2 * (rank s (row(j)) / 2) = 2 * TopologicalSpace.dim (Q₀ s j).X.left) :
    schoenFactorPairing s j hv
      ((1 : ℂ) ⊗ₜ[ℚ] (cupProductOf (Q₀ s j).X).cupWedgeMap _ w) ≠ 0 :=
  SchoenPairing.factor_pairing h2 h3 s j e he w hw hw0 hv

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **P-3 (adapter).** B0's `hpair` at the dual of a `MarkedSchoenFactors` package, from P-1,
P-2 and the P-3 content `SchoenSignedComponent`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6, Step 3 (lines 307-309). -/
public theorem markedSchoen_hpair (F : MarkedSchoenFactors) (h1 : SchoenKunnethPairing)
    (h2 : SchoenFactorTailPairing) (h3 : SchoenSignedComponent) :
    ∀ s (hv : 2 * tailHalfDegree s + 2 * (complementDimension s - tailHalfDegree s) =
        2 * complementDimension s),
      (cupProductOf (complementProduct s).X).cupC hv
        (framedTail s (canonicalSignedFrame.vectors s)) (F.toSchoenDual.value s) ≠ 0 := by
  intro s hv
  refine h1 s (canonicalSignedFrame.vectors s) (F.toSchoenDual.factor s)
    (F.toSchoenDual.degree s) (fun j => ⟨SchoenProofs.factor_dim s j, ?_⟩) hv
  have hv' : m₀ s j + 2 * (rank s (row(j)) / 2) =
      2 * TopologicalSpace.dim (Q₀ s j).X.left := by
    rw [SchoenProofs.schoenDegree]
    exact SchoenProofs.factor_dim s j
  rw [show F.toSchoenDual.factor s j = HQ.castEquiv (Q₀ s j).X (SchoenProofs.schoenDegree s j)
      ((cupProductOf (Q₀ s j).X).cupWedgeMap _ (F.wedge s j)) from rfl,
    SchoenProofs.cupC_cast_right _ _ _ _ hv']
  exact markedSchoen_factor_pairing h2 h3 s j (F.coords s j) (F.coords_spec s j) _
    (F.wedge_mem s j) (F.wedge_ne s j) hv'

end Prop46

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Top's `hCor47` at the census germ from the coordinate input F0, the marked Schoen input, the
Step 3 units P-1, P-2, the P-3 content, and Milne invariance `hinv`: bridge B0 at the dual
`(markedSchoenFactors hcoords h).toSchoenDual`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.2, Proposition 4.6 (`prop:supply`), Steps 1–3,
Lemma 4.4 (`lem:schoen`) and Corollary 4.7 (`cor:everymember`); `g34_top_hCor47_of_h46_units`. -/
public theorem g34_top_hCor47_of_markedSchoen (hcoords : Prop46.MarkedComplementCoords)
    (h : Prop46.MarkedSchoenInput)
    (h1 : Prop46.SchoenKunnethPairing) (h2 : Prop46.SchoenFactorTailPairing)
    (h3 : Prop46.SchoenSignedComponent)
    (hinv : Prop46.PulledCoupledInvariant Prop46.canonicalSignedFrame Prop46.markedMilneData) :
    ∀ u (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))),
      wtr_WeilAlg (markedPrintedGeometricPrymFamily.toPrymFamily.fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩)) :=
  g34_top_hCor47_of_h46_units (Prop46.markedSchoenFactors hcoords h).toSchoenDual
    (Prop46.markedSchoen_hpair _ h1 h2 h3) hinv

#print axioms Prop46.MarkedSchoenInput.of_full
#print axioms Prop46.MarkedSchoenFactors.toSchoenDual
#print axioms Prop46.markedSchoen_hpair
#print axioms g34_top_hCor47_of_markedSchoen

end HodgeLean.Foundations.Program.G34Native
