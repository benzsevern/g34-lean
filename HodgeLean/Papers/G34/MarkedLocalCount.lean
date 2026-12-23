module
-- shake: keep-all

public import HodgeLean.Papers.G34.MarkedLocalCountProofs
public import HodgeLean.Foundations.Program.G34Native.OrderedSupplierRank
public import HodgeLean.Papers.SkeletonG34FiniteDefs

/-!
# `hLocal` on the marked printed covers

For a supplier `(H, χ)` and a branch element `g`, the `⟨g⟩`-orbits on `G ⧸ H` split into those
whose return `x⁻¹ g^ℓ x` lies in `ker χ` and those that carry a nonzero exponent of
`papersExps H χ′ g` (`χ′` the standard `ZMod m` marking of `χ`). With the general Chevalley–Weil
count (`GaloisCurveCover.top_multiplicity_general`), Frobenius reciprocity in dimensions
(`finrank_intertwining_res_line_eq_coind`) and the induced fixed-space count
(`finrank_range_coind_line_sub_one`), this gives, on every marked printed cover and for every
retained Brauer term, the local identity `rank + 2·idx = slots − cosetOrbits + #exponents`.

Claimed: statement 1, the orbit split, for every finite `G`, `H`, `χ` and `g`; statement 2,
`hLocal` at `P/G34/OrderedSupplierRankChecks.lean:111–112`, written with the bodies of that file's
private `idx`, `slots`, `cosetOrbits` and `exponents`. Implication from
`finrank_ker_coind_line_sub_one` and unit 6. Not claimed: `hRH` (Unit 8) and `hcount`
(Unit 5).
-/

@[expose] public section

noncomputable section

open CategoryTheory HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers

set_option maxHeartbeats 400000 in
/-- **Orbits split by the exponent.** The exponents of `(H, χ′)` over `g` plus the orbits whose
return lies in `ker χ` are all the `⟨g⟩`-orbits on `G ⧸ H`.
Source: G34 v1.5, §4, paragraph after Definition 4.1 (orbits with exponent `0` are unbranched and
dropped from `α`), checked against source; `supplierStandardCyclicMarking_kernel`. -/
theorem papersExps_card_add_trivial_returns {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    (papersExps H (supplierStandardCyclicMarking H χ) g).card +
      Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
        χ (papersLocalMonodromy H g q) = 1} =
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
  papersExps_card_add_trivial_returns_aux H χ g

-- At `χ = 1` every return is trivial, so there are no exponents.
example {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    Nat.card {q : Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) //
        (1 : H →* ℂˣ) (papersLocalMonodromy H g q) = 1} =
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)

#print axioms papersExps_card_add_trivial_returns

end HodgeLean.Papers

namespace HodgeLean.Papers.G34

open HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors

set_option maxHeartbeats 400000 in
/-- **`hLocal` on the marked printed covers.** For every cover index `s` and retained Brauer term
`b`: `rank s b + 2·[G : H_b] = r·[G : H_b] − ∑ⱼ #(⟨gⱼ⟩\G/H_b) + #exponents`. Checks the `hLocal`
input of `P/G34/OrderedSupplierRankChecks.lean:111–112`. Source: G34 v1.5, §4, paragraph after
Definition 4.1 (`h = 2q − 2 + s`, Chevalley–Weil for `C′ → C/H′`) and Lemma 4.2 (`lem:classdatum`),
checked against source; Schoen, Compositio Math. 65 (1988), Lemma 1.5, citation not checked against
the text; Serre, Linear Representations of Finite Groups, §7.2, Theorem 13, and §7.3, Proposition
22, citation not checked against the text. -/
theorem marked_hLocal (s : PrintedCoverIndex) (b : support) :
    (rank s b : ℤ) + 2 * (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b) : ℤ) =
      ((List.ofFn (markedPrintedGeometricPrymFamily.cover s).root).length : ℤ) *
          (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b) : ℤ) -
        ((List.ofFn (markedPrintedGeometricPrymFamily.cover s).root).map fun g =>
          (Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g)
            (PrintedReflectionGroup ⧸ expansion.subgroup b))) : ℤ)).sum +
        (papersExpsList (expansion.subgroup b)
          (supplierStandardCyclicMarking (expansion.subgroup b) (expansion.character b))
          (List.ofFn (markedPrintedGeometricPrymFamily.cover s).root)).length :=
  marked_hLocal_aux s b

-- Application at the consumer: with `hRH` (Unit 8) still a hypothesis, `marked_hLocal` gives the
-- rank formula that `rankFormula` (`OrderedSupplierRankChecks.lean:111`) returns, the `hrank`
-- input of `SignedOccurrenceInputsChecks.lean:39`.
set_option maxHeartbeats 400000 in
example (hRH : ∀ (s : PrintedCoverIndex) (b : support),
      ((List.ofFn (markedPrintedGeometricPrymFamily.cover s).root).length : ℤ) *
          (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b) : ℤ) -
        ((List.ofFn (markedPrintedGeometricPrymFamily.cover s).root).map fun g =>
          (Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g)
            (PrintedReflectionGroup ⧸ expansion.subgroup b))) : ℤ)).sum =
      2 * (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b) : ℤ) +
        2 * (skelg34_genus (expansion.subgroup b)
          (List.ofFn (markedPrintedGeometricPrymFamily.cover s).root) : ℤ) - 2)
    (s : PrintedCoverIndex) (b : support) :
    (rank s b : ℤ) = 2 * (skelg34_genus (expansion.subgroup b)
        (List.ofFn (markedPrintedGeometricPrymFamily.cover s).root) : ℤ) - 2 +
      (papersExpsList (expansion.subgroup b)
        (supplierStandardCyclicMarking (expansion.subgroup b) (expansion.character b))
        (List.ofFn (markedPrintedGeometricPrymFamily.cover s).root)).length :=
  supplier_rank_eq_genus_of_orbit_defects (rank s b)
    (Nat.card (PrintedReflectionGroup ⧸ expansion.subgroup b))
    (skelg34_genus (expansion.subgroup b) (List.ofFn (markedPrintedGeometricPrymFamily.cover s).root))
    _ _ _ (marked_hLocal s b) (hRH s b)

-- Non-vacuity: `support` is the actual retained set, and `marked_hLocal` instantiates at each of
-- its elements; at the base point it reads, for every retained `b`, a positive reference rank.
example (b : support) : 0 < rank printedCoverBase b :=
  ((Finset.mem_filter.mp b.property).2).2.2

#print axioms marked_hLocal

end HodgeLean.Papers.G34
