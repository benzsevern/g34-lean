module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenDefs
public import HodgeLean.Papers.G34.PairedRamificationParity
public import HodgeLean.Foundations.Program.CyclotomicCoordinates

/-!
# Deck-compatible cyclotomic coordinates on the selected quotients (unit G6)

* `markedComplementCoords_supplied`: the named input `MarkedComplementCoords` holds. On each
  selected quotient `Q₀ s j`, `H¹(Q₀ s j, ℚ)` has coordinates over `ℚ(ζ_m)`, `m = order(j)`, of rank
  `2 * (rank / 2)`, in which `ζ_m` acts as the quotient deck action of the canonical generator.
  This is the generic constructor `cyc_exists_coords_of_cyclotomic` at
  `markedComplementDeckAction_cyclotomic` (`Φ_m` kills the deck action), with
  `dim_ℚ H¹ = 2 dim Q₀ = φ(m) · rank` (`markedComplementQuotient_dim`) and `rank` even
  (`marked_retained_rank_mod_two`).
* `markedComplementCoords_pow`: in such coordinates `ζ_m^k` acts as the `k`-th power of the deck
  action (full cyclic-group form at the generator).
* `markedComplementCoords_unit`: for every unit `u` mod `m` there are coordinates with the same
  rational Weil wedges in which `ζ_m^u` acts as the deck action.
* `markedComplementCoords_normalised`: coordinates in which `ζ_m` acts as any unit power of the
  deck action, same wedges.

Y-1b (eigenspace reindex) is `markedComplement_topLines_le`.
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
/-- **G6 (Y-1a).** Deck-compatible cyclotomic coordinates exist on every selected quotient.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`F_χ = ℚ(μ_m)` acts on `P_χ`, line 228) and §4.2,
Proposition 4.6 (`dim P_i = φ(m_i) h_i / 2`, line 288); `cyc_exists_coords_of_cyclotomic`,
`markedComplementDeckAction_cyclotomic`, `markedComplementQuotient_dim`,
`marked_retained_rank_mod_two`. -/
public theorem markedComplementCoords_supplied : MarkedComplementCoords := by
  intro s j
  haveI : FiniteDimensional ℚ (HQ (Q₀ s j).X 1) :=
    (torusCohomology_cupProductOf (Q₀ s j).X).finite
  refine cyc_exists_coords_of_cyclotomic _ (markedComplementDeckAction_cyclotomic s j) ?_
  have hpar := marked_retained_rank_mod_two s (row(j))
  rw [(torusCohomology_cupProductOf (Q₀ s j).X).finrank_eq, markedComplementQuotient_dim s j]
  congr 1
  omega

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- In deck-compatible coordinates, `ζ_m^k` acts as the `k`-th power of the quotient deck action of
the canonical generator.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (line 228); `cyc_scalar_zeta_pow`. -/
public theorem markedComplementCoords_pow (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j)) (k : ℕ) :
    cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j))) ^ k) =
      markedComplementDeckAction s j (canonicalGenerator j) ^ k :=
  cyc_scalar_zeta_pow e _ he k

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Convention change.** For every unit `u` mod `m`, deck-compatible coordinates can be twisted
so that `ζ_m^u` acts as the deck action of the canonical generator, with the same rational Weil
wedges.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`W_F(P) ⊗ ℂ = ⊕_t det V_t` over all embeddings `t`,
lines 228-230); `cyc_exists_twist_coords`. -/
public theorem markedComplementCoords_unit (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j)) (u : (ZMod (order(j)))ˣ) :
    ∃ e' : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))),
      cyc_scalar e' (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j))) ^
          (u : ZMod (order(j))).val) =
        markedComplementDeckAction s j (canonicalGenerator j) ∧
      cyc_wedges e' = cyc_wedges e :=
  cyc_exists_twist_coords e _ he u

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Normalised generator.** For any operator `S` that is a unit power `T^u` of the quotient deck
action `T` of the canonical generator (for instance the deck action of a generator normalised by
its chart-character value), there are coordinates in which `ζ_m` acts as `S`, with the same
rational Weil wedges as any deck-compatible coordinates at the canonical generator.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (line 228); `markedComplementCoords_supplied`,
`cyc_exists_coords_pow`. -/
public theorem markedComplementCoords_normalised (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) (S : Module.End ℚ (HQ (Q₀ s j).X 1))
    (u : (ZMod (order(j)))ˣ)
    (hS : S = markedComplementDeckAction s j (canonicalGenerator j) ^ (u : ZMod (order(j))).val)
    (e : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))))
    (he : cyc_scalar e (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) =
      markedComplementDeckAction s j (canonicalGenerator j)) :
    ∃ e' : HQ (Q₀ s j).X 1 ≃ₗ[ℚ] (Fin (2 * (rank s (row(j)) / 2)) → cyc_Field (order(j))),
      cyc_scalar e' (IsCyclotomicExtension.zeta (order(j)) ℚ (cyc_Field (order(j)))) = S ∧
      cyc_wedges e' = cyc_wedges e := by
  subst hS
  exact cyc_exists_coords_pow e _ he u

end Prop46

#print axioms Prop46.markedComplementCoords_supplied
#print axioms Prop46.markedComplementCoords_pow
#print axioms Prop46.markedComplementCoords_unit
#print axioms Prop46.markedComplementCoords_normalised

end HodgeLean.Foundations.Program.G34Native
