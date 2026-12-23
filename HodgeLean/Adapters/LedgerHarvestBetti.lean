module

public import HodgeLean.Adapters.LedgerHarvestBettiProofs
public import HodgeLean.Adapters.LedgerHarvest
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Foundations.ComplexSheafSingular

@[expose] public section

/-! # Ledger harvest 2: `FiniteBetti X` supplied by `finbetti_finiteBetti`

Each theorem is proved by the matching `_aux` theorem in `LedgerHarvestBettiProofs.lean`.

Batch 72 proves `finbetti_finiteBetti : FiniteBetti X` for every integral smooth projective `X` over
`ℂ`. The nine milestones that assume `FiniteBetti`, and the four theorems that depend on it, bind
`(hF : FiniteBetti X)`. Each statement here is one of them with `hF` supplied by
`finbetti_finiteBetti X`: the same conclusion, the same remaining binders in the same order, and the
same tags. `FiniteBetti X` is a proposition, so every other binder that mentions `hF` has the same
meaning with `finbetti_finiteBetti X` in its place.

**Claimed.** For every integral smooth projective `X` over `ℂ` with a group structure, and every
cup product `μ`:
* the transfer `hdg_le_span_of_hodgeConjectureFor`, the `g = 1, 2, 3` milestones
  `hdg_le_span_abelian_g1`, `_g2`, `_g3`, `weilClassOf_le_hdg`,
  `hdg_le_span_of_weilClassesAlgebraic` and `isExteriorOfWeightOne_of_cupFiltered`, each as an
  implication from its original hypotheses other than `FiniteBetti X`;
* `hdg_le_span_of_f1569Statement` and `hdg_le_span_of_f1569Statement_of_hSU`, as implications from
  their original hypotheses other than `FiniteBetti X`, with `F1569StatementFor cup` read as the
  equivalent `F1569StatementForBetti cup` (the equivalence is stated here);
* the discharges `cycleClassPredicateOf`, `lefschetzOneOne_abelianVarietyCohomologyOf`,
  `polarizationTopPowerNonzero_abelianVarietyCohomologyOf` and
  `hodgeRingGeneratedByDivisorsAndWeil_of_hSU`, with `hF` supplied.

**Not claimed.** No conclusion is new, and no other hypothesis is discharged. `FiniteBetti` is not
the last condition of any milestone: each of the nine still assumes `HodgeDecomposition X`.
So no further specialized milestone is stated. The definitions that take `hF`
(`abelianVarietyCohomologyOf`, `cohomologyHodgeStructure`, `weilClassOf`, …) get no wrapper;
`finbetti_finiteBetti X` is passed in their `hF` slot. No new `@[hodge_hypothesis]` is added.
Relation to the goal: nine milestones lose the hypothesis `FiniteBetti`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Curves

namespace HodgeLean.Adapters

section Restatements

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {μ : CupProduct X} [GrpObj X]

/-- **Supplying finite Betti numbers does not change `F1569StatementFor`.**
`F1569StatementForBetti cup`, the statement with the inner proof of `FiniteBetti X` supplied by
`finbetti_finiteBetti X`, is equivalent to `F1569StatementFor cup`. Forward: given any `hF`, apply
the hypothesis, by proof irrelevance. Backward: instantiate `hF` at `finbetti_finiteBetti X`.
Source: finite Betti numbers by Hatcher, *Algebraic Topology*, Appendix, Corollary A.8 and Theorem
3.2, through `finbetti_finiteBetti`. -/
theorem harvestBetti_f1569StatementForBetti_iff
    (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) :
    F1569StatementForBetti cup ↔ F1569StatementFor cup :=
  harvestBetti_f1569StatementForBetti_iff_aux cup

example (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) (h : F1569StatementForBetti cup) :
    F1569StatementFor cup :=
  (harvestBetti_f1569StatementForBetti_iff cup).mp h

/-- **The transfer, with finite Betti numbers supplied**: `hdg_le_span_of_hodgeConjectureFor`
without the binder `hF : FiniteBetti X`. For an abelian `X`, under the Betti–de Rham comparison
(C2), the Hodge decomposition (C4) and the torus theorem (C7), the Blocks statement
`HodgeConjectureFor` for the package `abelianVarietyCohomologyOf` and the predicate
`isAlgebraicOf μ` gives `Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p` for every `p`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Lemma 1.3.1
(through `TorusCohomology`), as for `hdg_le_span_of_hodgeConjectureFor`; finite Betti numbers by
Hatcher, *Algebraic Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_hdg_le_span_of_hodgeConjectureFor
    (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X) (hT : TorusCohomology μ)
    (h : letI := hT.finite
      HodgeBlocks.HodgeConjectureFor (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT)
        (fun {m} => isAlgebraicOf μ (m := m))) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_hodgeConjectureFor_aux hB hD hT h

/-- It is as strong as the original: the original's hypothesis, for any `hF`, is this one's. -/
example (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ)
    (h : letI := hT.finite
      HodgeBlocks.HodgeConjectureFor (abelianVarietyCohomologyOf hF hB hD hT)
        (fun {m} => isAlgebraicOf μ (m := m))) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_hodgeConjectureFor hB hD hT h

/-- **The Hodge conjecture for an elliptic curve, with finite Betti numbers supplied**:
`hdg_le_span_abelian_g1` without the binder `hF : FiniteBetti X`. Source: `hdg_le_span_abelian_g1`,
by the shared degree argument; finite Betti numbers by Hatcher, *Algebraic Topology*, Appendix,
Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_hdg_le_span_abelian_g1 (hB : BettiDeRhamIso X)
    (hD : HodgeDecomposition X) (hT : TorusCohomology μ)
    (hH : CycleClassIsHodge X) (h11 : LefschetzOneOneHyp) (hg : dim X.left = 1) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g1_aux hB hD hT hH h11 hg

example (_hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ) (hH : CycleClassIsHodge X)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 1) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g1 hB hD hT hH h11 hg

/-- **The Hodge conjecture for an abelian surface, with finite Betti numbers supplied**:
`hdg_le_span_abelian_g2` without the binder `hF : FiniteBetti X`. Source: a restatement of the
Blocks theorem `HodgeBlocks.hodgeConjecture_g2` through the transfer
`hdg_le_span_of_hodgeConjectureFor`, as for `hdg_le_span_abelian_g2`; finite Betti numbers by
Hatcher, *Algebraic Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_hdg_le_span_abelian_g2 (hB : BettiDeRhamIso X)
    (hD : HodgeDecomposition X) (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ)
    (hH : CycleClassIsHodge X) {η : HQ X 2} (hA : AlgebraicTimesDivisor X μ η)
    (hL : HardLefschetz X μ η) (h11 : LefschetzOneOneHyp) (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g2_aux hB hD hT hM hH hA hL h11 hg

example (_hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X μ η) (hL : HardLefschetz X μ η)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g2 hB hD hT hM hH hA hL h11 hg

/-- **The Hodge conjecture for an abelian threefold, with finite Betti numbers supplied**:
`hdg_le_span_abelian_g3` without the binder `hF : FiniteBetti X`. Source: a restatement of the
Blocks theorem `HodgeBlocks.hodgeConjecture_g3` through the transfer
`hdg_le_span_of_hodgeConjectureFor`, as for `hdg_le_span_abelian_g3`; finite Betti numbers by
Hatcher, *Algebraic Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_hdg_le_span_abelian_g3 (hB : BettiDeRhamIso X)
    (hD : HodgeDecomposition X) (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ)
    (hH : CycleClassIsHodge X) {η : HQ X 2} (hA : AlgebraicTimesDivisor X μ η)
    (hL : HardLefschetz X μ η) (hC : CupFiltered X μ) (h11 : LefschetzOneOneHyp)
    (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g3_aux hB hD hT hM hH hA hL hC h11 hg

example (_hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X μ η) (hL : HardLefschetz X μ η)
    (hC : CupFiltered X μ) (h11 : LefschetzOneOneHyp) (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g3 hB hD hT hM hH hA hL hC h11 hg

/-- **Weil classes are Hodge classes, with finite Betti numbers supplied**: `weilClassOf_le_hdg`
without the binder `hF : FiniteBetti X`. For an abelian `X` with a Weil-type action `A` on
`H¹(X(ℂ); ℚ)`, under C2, C4, C7 and O5, every rational Weil class lies in `Hdg^k(X; ℚ)`,
`k = finrank ℂ (Vs ⊓ H^{1,0})`.
Source: Weil, "Abelian varieties and the Hodge ring" (1977), as for `weilClassOf_le_hdg`; finite
Betti numbers by Hatcher, *Algebraic Topology*, Appendix, Corollary A.8, through
`finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_weilClassOf_le_hdg (hB : BettiDeRhamIso X)
    (hD : HodgeDecomposition X) (hT : TorusCohomology μ) (hC : CupFiltered X μ) {d : ℚ}
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT).weight1
        d)
    (hW : letI := hT.finite; A.IsWeilType) :
    letI := hT.finite
    weilClassOf (finbetti_finiteBetti X) hB hD hT A hW ≤ Hdg^(Module.finrank ℂ
      ↥(A.Vs ⊓ (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT).weight1.H
        (1, 0)))(X; ℚ) :=
  harvestBetti_weilClassOf_le_hdg_aux hB hD hT hC A hW

/-- The original's conclusion, for any `hF`, is this one's. -/
example (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) (hC : CupFiltered X μ) {d : ℚ}
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf hF hB hD hT).weight1 d)
    (hW : letI := hT.finite; A.IsWeilType) :
    letI := hT.finite
    weilClassOf hF hB hD hT A hW ≤ Hdg^(Module.finrank ℂ
      ↥(A.Vs ⊓ (abelianVarietyCohomologyOf hF hB hD hT).weight1.H (1, 0)))(X; ℚ) :=
  harvestBetti_weilClassOf_le_hdg hB hD hT hC A hW

/-- **The Weil-class connector, with finite Betti numbers supplied**:
`hdg_le_span_of_weilClassesAlgebraic` without the binder `hF : FiniteBetti X`. Algebraic Weil
classes and generation of the Hodge ring by divisors and Weil classes give
`Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p` for every `p`. Source: Fulton, *Intersection Theory*,
2nd ed., Corollary 19.2 (through `CycleClassMultiplicative`) and Griffiths–Harris, *Principles of
Algebraic Geometry*, Ch. 1 §2 (through `LefschetzOneOneHyp`), as for
`hdg_le_span_of_weilClassesAlgebraic`; finite Betti numbers by Hatcher, *Algebraic Topology*,
Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_hdg_le_span_of_weilClassesAlgebraic
    (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X) (hT : TorusCohomology μ) {d : ℚ}
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT).weight1
        d)
    (hW : letI := hT.finite; A.IsWeilType)
    (hWA : WeilClassesAlgebraic (finbetti_finiteBetti X) hB hD hT A hW)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil (finbetti_finiteBetti X) hB hD hT A hW)
    (hM : CycleClassMultiplicative μ) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_weilClassesAlgebraic_aux hB hD hT A hW hWA hGen hM h11

example (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) {d : ℚ}
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf hF hB hD hT).weight1 d)
    (hW : letI := hT.finite; A.IsWeilType) (hWA : WeilClassesAlgebraic hF hB hD hT A hW)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil hF hB hD hT A hW)
    (hM : CycleClassMultiplicative μ) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_weilClassesAlgebraic hB hD hT A hW hWA hGen hM h11

/-- **`F1569StatementFor` plus generation gives HC on each member of `M`, with finite Betti numbers
supplied**: `hdg_le_span_of_f1569Statement` without the binder `hF : FiniteBetti X`, and with
`F1569StatementFor cup` read as the equivalent `F1569StatementForBetti cup`
(`harvestBetti_f1569StatementForBetti_iff`). Source: the reduction
`hdg_le_span_of_weilClassesAlgebraic` and van Geemen, LNM 1594 (through
`HodgeRingGeneratedByDivisorsAndWeil`), as for `hdg_le_span_of_f1569Statement`; finite Betti numbers
by Hatcher, *Algebraic Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_hdg_le_span_of_f1569Statement
    (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) (hF1569 : F1569StatementForBetti cup)
    (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X) (hT : TorusCohomology (cup X))
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT).weight1
        3)
    {η : HQ X 2} (hM : IsMemberOfM (finbetti_finiteBetti X) hB hD hT A η)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil (finbetti_finiteBetti X) hB hD hT A
      hM.isWeilType)
    (hC9 : CycleClassMultiplicative (cup X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_f1569Statement_aux cup hF1569 hB hD hT A hM hGen hC9 h11

example (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) (hF1569 : F1569StatementFor cup)
    (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology (cup X))
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf hF hB hD hT).weight1 3)
    {η : HQ X 2} (hM : IsMemberOfM hF hB hD hT A η)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil hF hB hD hT A hM.isWeilType)
    (hC9 : CycleClassMultiplicative (cup X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_f1569Statement cup
    ((harvestBetti_f1569StatementForBetti_iff cup).mpr hF1569) hB hD hT A hM hGen hC9 h11

/-- **The case `m = 1`, with finite Betti numbers supplied**:
`hdg_le_span_of_f1569Statement_of_hSU` without the binder `hF : FiniteBetti X`, and with
`F1569StatementFor cup` read as the equivalent `F1569StatementForBetti cup`
(`harvestBetti_f1569StatementForBetti_iff`).
Source: as for `hdg_le_span_of_f1569Statement_of_hSU`; finite Betti numbers by Hatcher, *Algebraic
Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_hdg_le_span_of_f1569Statement_of_hSU
    (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) (hF1569 : F1569StatementForBetti cup)
    (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X) (hT : TorusCohomology (cup X))
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT).weight1
        3)
    {η : HQ X 2} (hM : IsMemberOfM (finbetti_finiteBetti X) hB hD hT A η)
    (hC : CupFiltered X (cup X))
    (hSU : F1575MemberHodgeGroupIsSU (finbetti_finiteBetti X) hB hD hT A hM)
    (hC9 : CycleClassMultiplicative (cup X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_f1569Statement_of_hSU_aux cup hF1569 hB hD hT A hM hC hSU hC9 h11

example (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) (hF1569 : F1569StatementFor cup)
    (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology (cup X))
    (A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf hF hB hD hT).weight1 3)
    {η : HQ X 2} (hM : IsMemberOfM hF hB hD hT A η)
    (hC : CupFiltered X (cup X)) (hSU : F1575MemberHodgeGroupIsSU hF hB hD hT A hM)
    (hC9 : CycleClassMultiplicative (cup X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_f1569Statement_of_hSU cup
    ((harvestBetti_f1569StatementForBetti_iff cup).mpr hF1569) hB hD hT A hM hC hSU hC9 h11

/-- **The package is the exterior power of its weight-one part, with finite Betti numbers
supplied**: `isExteriorOfWeightOne_of_cupFiltered` without the binder `hF : FiniteBetti X`.
Under C2, C4, C7 and O5, the package `abelianVarietyCohomologyOf` satisfies
`IsExteriorOfWeightOne`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Lemma 1.3.1, with
Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §7.1, as for
`isExteriorOfWeightOne_of_cupFiltered`; finite Betti numbers by Hatcher, *Algebraic Topology*,
Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
@[hodge_milestone] theorem harvestBetti_isExteriorOfWeightOne_of_cupFiltered
    (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X) (hT : TorusCohomology μ)
    (hC : CupFiltered X μ) :
    letI := hT.finite
    AbelianVarietyCohomology.IsExteriorOfWeightOne
      (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT) :=
  harvestBetti_isExteriorOfWeightOne_of_cupFiltered_aux hB hD hT hC

example (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) (hC : CupFiltered X μ) :
    letI := hT.finite
    AbelianVarietyCohomology.IsExteriorOfWeightOne (abelianVarietyCohomologyOf hF hB hD hT) :=
  harvestBetti_isExteriorOfWeightOne_of_cupFiltered hB hD hT hC

/-- **The cycle-class predicate, with finite Betti numbers supplied**: `cycleClassPredicateOf`
without the binder `hF : FiniteBetti X`.
Source: as for `cycleClassPredicateOf` (C8, C9, `unitClass_mem_algebraicCycleClassSpan`); finite
Betti numbers by Hatcher, *Algebraic Topology*, Appendix, Corollary A.8, through
`finbetti_finiteBetti`. -/
theorem harvestBetti_cycleClassPredicateOf (hB : BettiDeRhamIso X)
    (hD : HodgeDecomposition X) (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ)
    (hH : CycleClassIsHodge X) {η : HQ X 2} (hη : η ∈ algebraicCycleClassSpan X 1) :
    letI := hT.finite
    HodgeBlocks.IsCycleClassPredicate (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT)
      (fun {m} => isAlgebraicOf μ (m := m)) ((hT.cupWedgeEquiv 2).symm η) :=
  harvestBetti_cycleClassPredicateOf_aux hB hD hT hM hH hη

example (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ) (hH : CycleClassIsHodge X) :
    letI := hT.finite
    HodgeBlocks.IsCycleClassPredicate (abelianVarietyCohomologyOf hF hB hD hT)
      (fun {m} => isAlgebraicOf μ (m := m)) ((hT.cupWedgeEquiv 2).symm 0) :=
  harvestBetti_cycleClassPredicateOf hB hD hT hM hH (Submodule.zero_mem _)

/-- **Blocks Lefschetz (1,1) for the package, with finite Betti numbers supplied**:
`lefschetzOneOne_abelianVarietyCohomologyOf` without the binder `hF : FiniteBetti X`.
Source: as for `lefschetzOneOne_abelianVarietyCohomologyOf` (Griffiths–Harris, *Principles of
Algebraic Geometry*, Ch. 1 §2, through `LefschetzOneOneHyp`); finite Betti numbers by Hatcher,
*Algebraic Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
theorem harvestBetti_lefschetzOneOne_abelianVarietyCohomologyOf (hB : BettiDeRhamIso X)
    (hD : HodgeDecomposition X) (hT : TorusCohomology μ) (h11 : LefschetzOneOneHyp) :
    letI := hT.finite
    HodgeBlocks.LefschetzOneOne (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT)
      (fun {m} => isAlgebraicOf μ (m := m)) :=
  harvestBetti_lefschetzOneOne_abelianVarietyCohomologyOf_aux hB hD hT h11

example (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) (h11 : LefschetzOneOneHyp) :
    letI := hT.finite
    HodgeBlocks.LefschetzOneOne (abelianVarietyCohomologyOf hF hB hD hT)
      (fun {m} => isAlgebraicOf μ (m := m)) :=
  harvestBetti_lefschetzOneOne_abelianVarietyCohomologyOf hB hD hT h11

/-- **Blocks `PolarizationTopPowerNonzero` for the package, with finite Betti numbers
supplied**: `polarizationTopPowerNonzero_abelianVarietyCohomologyOf` without the binder
`hF : FiniteBetti X`.
Source: as for `polarizationTopPowerNonzero_abelianVarietyCohomologyOf` (Hard Lefschetz at
`k = 0`, Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Theorem 6.25); finite Betti
numbers by Hatcher, *Algebraic Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
theorem harvestBetti_polarizationTopPowerNonzero_abelianVarietyCohomologyOf
    (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X) (hT : TorusCohomology μ) {η : HQ X 2}
    (hL : HardLefschetz X μ η) :
    letI := hT.finite
    HodgeBlocks.PolarizationTopPowerNonzero
      (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT)
      ((hT.cupWedgeEquiv 2).symm η) :=
  harvestBetti_polarizationTopPowerNonzero_abelianVarietyCohomologyOf_aux hB hD hT hL

example (hF : FiniteBetti X) (hB : BettiDeRhamIso X) (hD : HodgeDecomposition X)
    (hT : TorusCohomology μ) {η : HQ X 2} (hL : HardLefschetz X μ η) :
    letI := hT.finite
    HodgeBlocks.PolarizationTopPowerNonzero (abelianVarietyCohomologyOf hF hB hD hT)
      ((hT.cupWedgeEquiv 2).symm η) :=
  harvestBetti_polarizationTopPowerNonzero_abelianVarietyCohomologyOf hB hD hT hL

/-- **The case `m = 1` (generation), with finite Betti numbers supplied**:
`hodgeRingGeneratedByDivisorsAndWeil_of_hSU` without the binder `hF : FiniteBetti X`.
Source: as for `hodgeRingGeneratedByDivisorsAndWeil_of_hSU` (van Geemen, LNM 1594, Hodge group
`SU_H`, through `F1575MemberHodgeGroupIsSU`); finite Betti numbers by Hatcher, *Algebraic
Topology*, Appendix, Corollary A.8, through `finbetti_finiteBetti`. -/
theorem harvestBetti_hodgeRingGeneratedByDivisorsAndWeil_of_hSU
    {hB : BettiDeRhamIso X} {hD : HodgeDecomposition X} {hT : TorusCohomology μ}
    {A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf (finbetti_finiteBetti X) hB hD hT).weight1
        3}
    {η : HQ X 2} (hM : IsMemberOfM (finbetti_finiteBetti X) hB hD hT A η)
    (hC : CupFiltered X μ)
    (hSU : F1575MemberHodgeGroupIsSU (finbetti_finiteBetti X) hB hD hT A hM)
    (hW : letI := hT.finite; A.IsWeilType := hM.isWeilType) :
    HodgeRingGeneratedByDivisorsAndWeil (finbetti_finiteBetti X) hB hD hT A hW :=
  harvestBetti_hodgeRingGeneratedByDivisorsAndWeil_of_hSU_aux hM hC hSU hW

example {hF : FiniteBetti X} {hB : BettiDeRhamIso X} {hD : HodgeDecomposition X}
    {hT : TorusCohomology μ}
    {A : letI := hT.finite
      HodgeBlocks.WeilAction (abelianVarietyCohomologyOf hF hB hD hT).weight1 3}
    {η : HQ X 2} (hM : IsMemberOfM hF hB hD hT A η) (hC : CupFiltered X μ)
    (hSU : F1575MemberHodgeGroupIsSU hF hB hD hT A hM) :
    HodgeRingGeneratedByDivisorsAndWeil hF hB hD hT A hM.isWeilType :=
  harvestBetti_hodgeRingGeneratedByDivisorsAndWeil_of_hSU hM hC hSU

end Restatements

/-! ### Non-vacuity on the cubic `E`

`E` is an elliptic curve with the group object `cubicGrpObj`. Batch 60 gives
`BettiDeRhamIso E` (`spec_bettiDeRhamIso_abelian`), S13 gives `TorusCohomology (cupProductOf E)`
(`torusCohomology_cupProductOf`), and the first harvest gives
`CycleClassMultiplicative (cupProductOf E)` (`harvest_cycleClassMultiplicative_curve`). So the
restated milestones apply to a real `X`, and on `E` each asks only for its remaining hypotheses.
-/

/-- On `E`, the restated exterior-power milestone asks only for `HodgeDecomposition E` and
`CupFiltered E (cupProductOf E)`. -/
example (hD : HodgeDecomposition E) (hC : CupFiltered E (cupProductOf E)) :
    letI := (torusCohomology_cupProductOf E).finite
    AbelianVarietyCohomology.IsExteriorOfWeightOne
      (abelianVarietyCohomologyOf (finbetti_finiteBetti E) (spec_bettiDeRhamIso_abelian E) hD
        (torusCohomology_cupProductOf E)) :=
  harvestBetti_isExteriorOfWeightOne_of_cupFiltered _ hD _ hC

/-- On `E`, the restated `g = 1` milestone asks only for `HodgeDecomposition E`,
`CycleClassIsHodge E` and `LefschetzOneOneHyp`. Its conclusion is also
`harvest_hodgeConjectureInDimensionLE_one E E_dim.le`, unconditionally; the point here is that
the restated hypotheses are those of a real abelian curve, not that the conclusion is new. -/
example (hD : HodgeDecomposition E) (hH : CycleClassIsHodge E) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(E; ℚ) ≤ algebraicCycleClassSpan E p :=
  harvestBetti_hdg_le_span_abelian_g1 (spec_bettiDeRhamIso_abelian E) hD
    (torusCohomology_cupProductOf E) hH h11
    E_dim

end HodgeLean.Adapters
