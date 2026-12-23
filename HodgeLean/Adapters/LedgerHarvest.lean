module

public import HodgeLean.Adapters.LedgerHarvestProofs
public import HodgeLean.Foundations.Library.Curves.CubicS13

@[expose] public section

/-! # Ledger harvest: discharging hypotheses with the week's results

Each theorem is proved by the matching `_aux` theorem in `LedgerHarvestProofs.lean`.

Each adapter concludes with exactly a ledger hypothesis applied to its own arguments, so
`lake exe ledger` records it as a discharge of that hypothesis. Each milestone is an existing
milestone with the hypotheses that are now proved (`ComplexPointsPreconnected`, by
`complexPointsPreconnected`, and `VanishingAboveTop`, by `j5d_vanishingAboveTop`) removed.

**Claimed.** For every integral smooth projective `X` over `ℂ`:
* if `dim X.left = 1`, then for every cup product `μ`: `CycleClassMultiplicative μ`, and
  `AlgebraicTimesDivisor X μ η` for every `η : HQ X 2`, and `HardLefschetz X μ η` for every
  nonzero `η`;
* if `dim X.left ≤ 1`, then `LefschetzReflectsHodge X μ η` for every `μ` and `η`, and some `μ`
  and `η` satisfy all three of Hard Lefschetz, divisor closure and Hodge reflection (the input
  `hops` of `hodgeConjectureInDimensionLE_three`, in dimension at most one);
* upstream's `HodgeConjectureInDimensionLE 1`, with no hypotheses;
* `HodgeConjectureInDimensionLE 3` and `HodgeConjectureForAbelianVarietiesInDimensionLE 3` as
  implications from `LefschetzOneOneHyp` and the input `hops` for `2 ≤ dim X.left ≤ 3` only; and
  the `CupFiltered` variant, as an implication from `LefschetzOneOneHyp`, its `hops` for
  `2 ≤ dim X.left ≤ 3`, and `BettiDeRhamIso`, `HodgeDecomposition` and `CycleClassIsHodge` for
  every `X`.

**Not claimed.** No hypothesis is discharged beyond dimension one, apart from the two already proved
universal ones removed from the milestones. Not discharged here: `CycleClassIsHodge` (degree two of
a curve needs `F^1 H_dR^2 = H_dR^2`), `HodgeDecomposition`, `CupFiltered`, `FiniteBetti` (finiteness
of `H^1` of a curve), `BettiDeRhamIso` beyond abelian `X`, `TorusCohomology` for an arbitrary cup
product, `LefschetzOneOneHyp` (it quantifies over all `X`), and `VanishingAboveTop` without
smoothness and projectivity. No new `@[hodge_hypothesis]` is added. Relation to the goal: the
dimension-at-most-three milestones lose two hypotheses.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Foundations.Curves

namespace HodgeLean.Adapters

/-- **Cycle classes are multiplicative on a curve**, for every cup product. For an integral smooth
projective `X` over `ℂ` with `dim X.left = 1`, `CycleClassMultiplicative μ` holds: a product
landing in `H^0` or `H^2` lies in a span that is everything (`algebraicCycleClassSpan X 0 = ⊤`,
`algebraicCycleClassSpan X 1 = ⊤`), and every higher target vanishes.
Source: Fulton, *Intersection Theory*, 2nd ed., Corollary 19.2 (the cycle map is a ring
homomorphism), here only in the degrees of a curve; through
`algebraicCycleClassSpan_zero_eq_top_unconditional`, `j5d_algebraicCycleClassSpan_one_eq_top` and
`j5d_vanishingAboveTop`. -/
theorem harvest_cycleClassMultiplicative_curve (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (h1 : dim X.left = 1) (μ : CupProduct X) :
    CycleClassMultiplicative μ :=
  harvest_cycleClassMultiplicative_curve_aux X h1 μ

/-- On the cubic `E`, the input that `CubicS13.lean` lists as open is discharged. -/
example : CycleClassMultiplicative (cupProductOf E) :=
  harvest_cycleClassMultiplicative_curve E E_dim _

/-- **Divisor closure on a curve**, for every cup product and every class of degree two. For an
integral smooth projective `X` over `ℂ` with `dim X.left = 1`, `AlgebraicTimesDivisor X μ η`
holds: `η` lies in `algebraicCycleClassSpan X 1 = ⊤`, cup with `η` from `H^0` lands in the same
span, and from `H^(2p)`, `p ≥ 1`, it lands in a vanishing group.
Source: Fulton, *Intersection Theory*, 2nd ed., Corollary 19.2, in the degrees of a curve;
through `j5d_algebraicCycleClassSpan_one_eq_top` and `j5d_vanishingAboveTop`. -/
theorem harvest_algebraicTimesDivisor_curve (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (h1 : dim X.left = 1) (μ : CupProduct X) (η : HQ X 2) :
    AlgebraicTimesDivisor X μ η :=
  harvest_algebraicTimesDivisor_curve_aux X h1 μ η

example (η : HQ E 2) : AlgebraicTimesDivisor E (cupProductOf E) η :=
  harvest_algebraicTimesDivisor_curve E E_dim _ η

/-- **Hodge reflection in dimension at most one**, for every `μ` and `η`. If `dim X.left ≤ 1`,
then `2p + r = dim X.left` forces `p = 0`, and every class of `H^0` is a Hodge class
(`F^0 = ⊤` and its conjugate is `⊤`), so `LefschetzReflectsHodge X μ η` holds.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge Stud. Adv. Math. 76,
§7.1.1 (`F^0 H^n = H^n`); through `hodgeFiltration_eq_top_of_nonpos`
(`RealDefs/Filtration.lean`). -/
theorem harvest_lefschetzReflectsHodge_of_dim_le_one (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (h1 : dim X.left ≤ 1) (μ : CupProduct X) (η : HQ X 2) :
    LefschetzReflectsHodge X μ η :=
  harvest_lefschetzReflectsHodge_of_dim_le_one_aux X h1 μ η

example (η : HQ E 2) : LefschetzReflectsHodge E (cupProductOf E) η :=
  harvest_lefschetzReflectsHodge_of_dim_le_one E E_dim.le _ η

/-- **Hard Lefschetz on a curve**, for every cup product and every nonzero class of degree two.
For an integral smooth projective `X` over `ℂ` with `dim X.left = 1` and `η ≠ 0`,
`HardLefschetz X μ η` holds: `L^0` is the identity of `H^1`, and `L = η ∪ - : H^0 → H^2` sends
the unit to `η`, with `H^0` spanned by the unit and `H^2` a line. The premise `η ≠ 0` is
needed: for `η = 0`, `L` is zero on `H^0 ≠ 0`.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Theorem 6.25, in dimension one;
through `rank_H0_le_one`, `complexPointsPreconnected`, `CupProduct.unitClass_ne_zero`,
`CupProduct.cup_one` and `j5d_finrank_HQ_two`. -/
theorem harvest_hardLefschetz_curve (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (h1 : dim X.left = 1) (μ : CupProduct X) {η : HQ X 2}
    (hη : η ≠ 0) :
    HardLefschetz X μ η :=
  harvest_hardLefschetz_curve_aux X h1 μ hη

example {η : HQ E 2} (hη : η ≠ 0) : HardLefschetz E (cupProductOf E) η :=
  harvest_hardLefschetz_curve E E_dim _ hη

/-- **The Lefschetz inputs in dimension at most one.** For every integral smooth projective `X`
over `ℂ` with `dim X.left ≤ 1`, some cup product `μ` and class `η : HQ X 2` satisfy Hard
Lefschetz, divisor closure and Hodge reflection: the input `hops` of
`hodgeConjectureInDimensionLE_three` at these `X`. Take `μ = cupProductOf X`, and `η` a nonzero
class when `dim X.left = 1`, `η = 0` when `dim X.left = 0`.
Source: the four statements above, with `cupProductOf` (`Adapters/CupProductOf.lean`) and
`j5d_finrank_HQ_two` for a nonzero `η`. -/
theorem harvest_exists_lefschetzInputs_of_dim_le_one :
    ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      dim X.left ≤ 1 → ∃ (μ : CupProduct X) (η : HQ X 2),
        HardLefschetz X μ η ∧ AlgebraicTimesDivisor X μ η ∧ LefschetzReflectsHodge X μ η :=
  harvest_exists_lefschetzInputs_of_dim_le_one_aux

example : ∃ (μ : CupProduct E) (η : HQ E 2),
    HardLefschetz E μ η ∧ AlgebraicTimesDivisor E μ η ∧ LefschetzReflectsHodge E μ η :=
  harvest_exists_lefschetzInputs_of_dim_le_one E E_dim.le

/-- **The Hodge conjecture in dimension at most one, with no hypotheses**: upstream's
`HodgeConjectureInDimensionLE 1`. Degree zero is `hodge_degree_zero_unconditional`; degree one
of a curve is `algebraicCycleClassSpan X 1 = ⊤`; every other degree vanishes.
Source: Lefschetz (1,1) for curves (Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 1
§2) and Deligne, *The Hodge Conjecture* (Clay), statement with `p = 0`; through
`hodge_degree_zero_unconditional`, `j5d_algebraicCycleClassSpan_one_eq_top` and
`j5d_vanishingAboveTop`. -/
@[hodge_milestone] theorem harvest_hodgeConjectureInDimensionLE_one :
    HodgeConjectureInDimensionLE 1 :=
  harvest_hodgeConjectureInDimensionLE_one_aux

/-- The abelian case, and the `g = 1` conclusion on the cubic, with no hypotheses. -/
example : HodgeConjectureForAbelianVarietiesInDimensionLE 1 :=
  hodgeConjectureForAbelianVarietiesInDimensionLE_of_inDimensionLE
    harvest_hodgeConjectureInDimensionLE_one

example (p : ℕ) : Hdg^p(E; ℚ) ≤ algebraicCycleClassSpan E p :=
  harvest_hodgeConjectureInDimensionLE_one E E_dim.le p

/-- **The Hodge conjecture in dimension at most three, specialized**: upstream's
`HodgeConjectureInDimensionLE 3`, as an implication from `LefschetzOneOneHyp` and, for each `X`
with `2 ≤ dim X.left ≤ 3`, a cup product `μ` with a class `η` satisfying Hard Lefschetz, divisor
closure and Hodge reflection. Compared with `hodgeConjectureInDimensionLE_three`, the proved
inputs `ComplexPointsPreconnected` and `VanishingAboveTop` are gone, and `hops` is no longer
asked of `X` of dimension at most one.
Source: Lewis, *A Survey of the Hodge Conjecture*, 2nd ed., CRM Monograph Ser. 10, the argument
that Lefschetz (1,1) and hard Lefschetz give the conjecture in dimension at most three,
section-level; through `hodgeConjectureInDimensionLE_three`, `complexPointsPreconnected`,
`j5d_vanishingAboveTop` and `harvest_exists_lefschetzInputs_of_dim_le_one`. -/
@[hodge_milestone] theorem harvest_hodgeConjectureInDimensionLE_three
    (h11 : LefschetzOneOneHyp)
    (hops : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      2 ≤ dim X.left → dim X.left ≤ 3 → ∃ (μ : CupProduct X) (η : HQ X 2),
        HardLefschetz X μ η ∧ AlgebraicTimesDivisor X μ η ∧ LefschetzReflectsHodge X μ η) :
    HodgeConjectureInDimensionLE 3 :=
  harvest_hodgeConjectureInDimensionLE_three_aux h11 hops

/-- It is at least as strong as `hodgeConjectureInDimensionLE_three`: that milestone's `hops`
gives this one's. -/
example (h11 : LefschetzOneOneHyp)
    (hops : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      dim X.left ≤ 3 → ∃ (μ : CupProduct X) (η : HQ X 2),
        HardLefschetz X μ η ∧ AlgebraicTimesDivisor X μ η ∧ LefschetzReflectsHodge X μ η) :
    HodgeConjectureInDimensionLE 3 :=
  harvest_hodgeConjectureInDimensionLE_three h11 fun X _ _ _ _ h3 => hops X h3

/-- **The Hodge conjecture for abelian varieties of dimension at most three, specialized**:
upstream's `HodgeConjectureForAbelianVarietiesInDimensionLE 3`, under the hypotheses of
`harvest_hodgeConjectureInDimensionLE_three`.
Source: Lewis, *A Survey of the Hodge Conjecture*, 2nd ed., CRM Monograph Ser. 10, the
dimension-at-most-three case, section-level; through
`hodgeConjectureForAbelianVarietiesInDimensionLE_of_inDimensionLE`. -/
@[hodge_milestone] theorem harvest_hodgeConjectureForAbelianVarietiesInDimensionLE_three
    (h11 : LefschetzOneOneHyp)
    (hops : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      2 ≤ dim X.left → dim X.left ≤ 3 → ∃ (μ : CupProduct X) (η : HQ X 2),
        HardLefschetz X μ η ∧ AlgebraicTimesDivisor X μ η ∧ LefschetzReflectsHodge X μ η) :
    HodgeConjectureForAbelianVarietiesInDimensionLE 3 :=
  harvest_hodgeConjectureForAbelianVarietiesInDimensionLE_three_aux h11 hops

example (h11 : LefschetzOneOneHyp)
    (hops : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      dim X.left ≤ 3 → ∃ (μ : CupProduct X) (η : HQ X 2),
        HardLefschetz X μ η ∧ AlgebraicTimesDivisor X μ η ∧ LefschetzReflectsHodge X μ η) :
    HodgeConjectureForAbelianVarietiesInDimensionLE 3 :=
  harvest_hodgeConjectureForAbelianVarietiesInDimensionLE_three h11 fun X _ _ _ _ h3 => hops X h3

/-- **The `CupFiltered` variant, specialized**: upstream's `HodgeConjectureInDimensionLE 3`, as an
implication from `LefschetzOneOneHyp`; for each `X` with `2 ≤ dim X.left ≤ 3`, a cup product
`μ` respecting the Hodge filtration with a class `η` satisfying Hard Lefschetz and divisor
closure; and `BettiDeRhamIso`, `HodgeDecomposition` and `CycleClassIsHodge` for every `X`.
Compared with `hodgeConjectureInDimensionLE_three_of_cupFiltered`, the proved inputs
`ComplexPointsPreconnected` and `VanishingAboveTop` are gone, and `hops` is no longer asked of
`X` of dimension at most one.
Source: Lewis, *A Survey of the Hodge Conjecture*, 2nd ed., CRM Monograph Ser. 10, section-level,
as for `hodgeConjectureInDimensionLE_three_of_cupFiltered`; through
`harvest_hodgeConjectureInDimensionLE_three` and `lefschetzReflectsHodge_of_cupFiltered`. -/
@[hodge_milestone] theorem harvest_hodgeConjectureInDimensionLE_three_of_cupFiltered
    (h11 : LefschetzOneOneHyp)
    (hops : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      2 ≤ dim X.left → dim X.left ≤ 3 → ∃ (μ : CupProduct X) (η : HQ X 2),
        HardLefschetz X μ η ∧ AlgebraicTimesDivisor X μ η ∧ CupFiltered X μ)
    (hB : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      BettiDeRhamIso X)
    (hD : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      HodgeDecomposition X)
    (hcyc : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      CycleClassIsHodge X) :
    HodgeConjectureInDimensionLE 3 :=
  harvest_hodgeConjectureInDimensionLE_three_of_cupFiltered_aux h11 hops hB hD hcyc

example (h11 : LefschetzOneOneHyp)
    (hops : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      dim X.left ≤ 3 → ∃ (μ : CupProduct X) (η : HQ X 2),
        HardLefschetz X μ η ∧ AlgebraicTimesDivisor X μ η ∧ CupFiltered X μ)
    (hB : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      BettiDeRhamIso X)
    (hD : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      HodgeDecomposition X)
    (hcyc : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
      CycleClassIsHodge X) :
    HodgeConjectureInDimensionLE 3 :=
  harvest_hodgeConjectureInDimensionLE_three_of_cupFiltered h11
    (fun X _ _ _ _ h3 => hops X h3) hB hD hcyc

end HodgeLean.Adapters
