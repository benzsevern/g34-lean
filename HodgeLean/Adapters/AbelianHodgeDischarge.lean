module

public import HodgeLean.Adapters.AbelianHodgeDischargeProofs

@[expose] public section

/-! # `HodgeDecomposition` and `CupFiltered` for abelian `X`, and the freed milestones

Each theorem is proved by the matching `_aux` theorem in `AbelianHodgeDischargeProofs.lean`.

Stage hl5 (`CupLeftFiltrationAbelian.lean`) derives `CupFiltered X (cupProductOf X)` and
`HodgeDecomposition X` for abelian `X` in two anonymous `example`s. The ledger records only named
declarations, so neither derivation is a ledger fact, and no milestone can cite it. This file names
the two derivations and restates, for abelian `X`, the milestones.

"Abelian" means `[GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]` over
`Spec ℂ`, the four instances of every abelian milestone.

**Claimed.** For every abelian `X`:
* `HodgeDecomposition X` (C4) and `CupFiltered X (cupProductOf X)` (O5), with no other hypothesis;
* with C1, C2 and C4 supplied by `finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian` and the
  first named theorem, and at `μ = cupProductOf X` also C7 and O5 supplied by
  `torusCohomology_cupProductOf` and the second named theorem:
  * `IsExteriorOfWeightOne` for the package at `cupProductOf X`, and `weilClassOf … ≤ Hdg^k` for
    every Weil-type action `A`, with no hypothesis at all;
  * the transfer, the `g = 1, 2` milestones, the Weil-class connector and the reduction to `F1569StatementFor` for
    every cup product `μ` (resp. family `cup`) with `TorusCohomology`, as implications from their
    remaining original hypotheses, with `F1569StatementFor cup` read as the equivalent
    `F1569StatementForAbelian cup` (the equivalence is stated here);
  * the `g = 3` milestone, the case `m = 1`, and the five `AbelianMilestones.lean`
    milestones, at `cupProductOf X`, as implications from their remaining original hypotheses.

Each `RealDefs` milestone and its `harvestBetti_` twin in `LedgerHarvestBetti.lean` differ only in
`hF : FiniteBetti X`. Once `hF` is supplied they state the same proposition, so each pair gets one
restatement here, with an `example` deriving it from the twin.

**Not claimed.** Nothing for non-abelian `X`, so the two dimension-at-most-3 `_of_cupFiltered`
milestones, which quantify over every smooth projective `X`, are not restated. `CupFiltered X μ` is
not claimed for any `μ` other than `cupProductOf X`. No hypothesis other than C1, C2, C4, C7 (at
`cupProductOf X`) and O5 (at `cupProductOf X`) is supplied: C8, C9, O3, O6, Lefschetz (1,1),
`F1569StatementFor`, generation and `hSU` stay explicit binders wherever the original binds them. No
new `@[hodge_hypothesis]` is added. The Hodge decomposition of an abelian variety is classical. -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Curves

namespace HodgeLean.Adapters

/-- **The Hodge decomposition (C4) for abelian `X`.** For every abelian `X` over `ℂ`, in each
degree the pieces `F^p ∩ conj F^q`, `p + q = n`, form an internal direct sum of `H^n_dR(X)`. This
is hl5's anonymous derivation: hlred's `spec_hodgeDecomposition_of_cupLeft_alone` with
`torusCohomology_cupProductOf` and `spec_cupLeft_cupProductOf`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, §1.3 and
Lemma 1.3.1; Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Ch. 6 §6.1; stages hlred
and hl5 (`spec_hodgeDecomposition_of_cupLeft_alone`, `spec_cupLeft_cupProductOf`). -/
theorem hodgeDecomposition_of_abelian (X : Over (Spec ↧ℂ))
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    HodgeDecomposition X :=
  hodgeDecomposition_of_abelian_aux X

/-- hl5's derivation has the same statement. -/
example (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : HodgeDecomposition X :=
  spec_hodgeDecomposition_of_cupLeft_alone X (torusCohomology_cupProductOf X)
    (spec_cupLeft_cupProductOf X)

/-- **`CupFiltered X (cupProductOf X)` (O5) for abelian `X`.** For every abelian `X` over `ℂ`,
the cup product `cupProductOf X` maps `F^p ⊗ F^q` into `F^(p+q)` under the Betti–de Rham map. This
is hl5's anonymous derivation: hlred's `spec_cupFiltered_of_cupLeft_alone` with
`torusCohomology_cupProductOf` and `spec_cupLeft_cupProductOf`.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §5.3 and Ch. 7 §7.1;
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Lemma 1.3.1; stages
hlred and hl5 (`spec_cupFiltered_of_cupLeft_alone`, `spec_cupLeft_cupProductOf`). -/
theorem cupFiltered_cupProductOf_of_abelian (X : Over (Spec ↧ℂ))
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    CupFiltered X (cupProductOf X) :=
  cupFiltered_cupProductOf_of_abelian_aux X

/-- hl5's derivation has the same statement. -/
example (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : CupFiltered X (cupProductOf X) :=
  spec_cupFiltered_of_cupLeft_alone X (torusCohomology_cupProductOf X)
    (spec_cupLeft_cupProductOf X)

/-- On the cubic `E`, both hold. -/
example : HodgeDecomposition E ∧ CupFiltered E (cupProductOf E) :=
  ⟨hodgeDecomposition_of_abelian E, cupFiltered_cupProductOf_of_abelian E⟩

/-- **Supplying C1, C2 and C4 does not change `F1569StatementFor`.** `F1569StatementForAbelian cup`,
the statement with its inner proofs of `FiniteBetti X`, `BettiDeRhamIso X` and
`HodgeDecomposition X` supplied, is equivalent to `F1569StatementFor cup`. Forward: given any `hF`,
`hB`, `hD`, apply the hypothesis, by proof irrelevance. Backward: instantiate them at the supplied
proofs. Source: C1, C2, C4 through `finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian` and
`hodgeDecomposition_of_abelian`. -/
theorem f1569StatementForAbelian_iff
    (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) :
    F1569StatementForAbelian cup ↔ F1569StatementFor cup :=
  f1569StatementForAbelian_iff_aux cup

/-- With harvest 2's equivalence, it is also equivalent to `F1569StatementForBetti cup`. -/
example (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) :
    F1569StatementForAbelian cup ↔ F1569StatementForBetti cup :=
  (f1569StatementForAbelian_iff cup).trans (harvestBetti_f1569StatementForBetti_iff cup).symm

section Restatements

variable (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {μ : CupProduct X}

/-! ### The two unconditional milestones -/

/-- **The abelian package is the exterior power of its weight-one part, unconditionally.** For
every abelian `X`, the package `abelianVarietyCohomologyOf` at `cupProductOf X`, with C1, C2, C4
and C7 supplied, satisfies `IsExteriorOfWeightOne`: `isExteriorOfWeightOne_of_cupFiltered` (and
its twin `harvestBetti_isExteriorOfWeightOne_of_cupFiltered`) with `hF`, `hB`, `hD`, `hT` and `hC`
supplied.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Lemma 1.3.1, with
Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §7.1, as for
`isExteriorOfWeightOne_of_cupFiltered`; the inputs through `finbetti_finiteBetti`,
`spec_bettiDeRhamIso_abelian`, `torusCohomology_cupProductOf` and the two named theorems above. -/
@[hodge_milestone] theorem abelian_isExteriorOfWeightOne :
    letI := (torusCohomology_cupProductOf X).finite
    AbelianVarietyCohomology.IsExteriorOfWeightOne
      (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
        (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)) :=
  abelian_isExteriorOfWeightOne_aux X

/-- The `harvestBetti_` twin gives the same statement. -/
example :
    letI := (torusCohomology_cupProductOf X).finite
    AbelianVarietyCohomology.IsExteriorOfWeightOne
      (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
        (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)) :=
  harvestBetti_isExteriorOfWeightOne_of_cupFiltered _ _ _ (cupFiltered_cupProductOf_of_abelian X)

/-- **Weil classes are Hodge classes, unconditionally.** For every abelian `X` and every Weil-type
action `A` on the weight-one part of the package at `cupProductOf X`, every rational Weil class
lies in `Hdg^k(X; ℚ)`, `k = finrank ℂ (Vs ⊓ H^{1,0})`: `weilClassOf_le_hdg` (and its twin
`harvestBetti_weilClassOf_le_hdg`) with `hF`, `hB`, `hD`, `hT` and `hC` supplied. `A` and `hW` are
data of the statement, not hypotheses on `X`.
Source: Weil, "Abelian varieties and the Hodge ring" (1977), as for `weilClassOf_le_hdg`; the
inputs through `finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian`,
`torusCohomology_cupProductOf` and the two named theorems above. -/
@[hodge_milestone] theorem abelian_weilClassOf_le_hdg {d : ℚ}
    (A : letI := (torusCohomology_cupProductOf X).finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1 d)
    (hW : letI := (torusCohomology_cupProductOf X).finite; A.IsWeilType) :
    letI := (torusCohomology_cupProductOf X).finite
    weilClassOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
        (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) A hW ≤
      Hdg^(Module.finrank ℂ ↥(A.Vs ⊓
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1.H
          (1, 0)))(X; ℚ) :=
  abelian_weilClassOf_le_hdg_aux X A hW

/-- The `harvestBetti_` twin gives the same statement. -/
example {d : ℚ}
    (A : letI := (torusCohomology_cupProductOf X).finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1 d)
    (hW : letI := (torusCohomology_cupProductOf X).finite; A.IsWeilType) :
    letI := (torusCohomology_cupProductOf X).finite
    weilClassOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
        (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) A hW ≤
      Hdg^(Module.finrank ℂ ↥(A.Vs ⊓
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1.H
          (1, 0)))(X; ℚ) :=
  harvestBetti_weilClassOf_le_hdg _ _ _ (cupFiltered_cupProductOf_of_abelian X) A hW

/-! ### Milestones freed for every cup product with `TorusCohomology` -/

/-- **The transfer for abelian `X`**: `hdg_le_span_of_hodgeConjectureFor` (and its twin
`harvestBetti_hdg_le_span_of_hodgeConjectureFor`) with `hF`, `hB` and `hD` supplied. For an
abelian `X` and a cup product `μ` with `TorusCohomology μ`, the Blocks statement
`HodgeConjectureFor` for the package and `isAlgebraicOf μ` gives
`Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p` for every `p`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Lemma 1.3.1, as
for `hdg_le_span_of_hodgeConjectureFor`; C1, C2, C4 through `finbetti_finiteBetti`,
`spec_bettiDeRhamIso_abelian` and `hodgeDecomposition_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_of_hodgeConjectureFor (hT : TorusCohomology μ)
    (h : letI := hT.finite
      HodgeBlocks.HodgeConjectureFor
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) hT)
        (fun {m} => isAlgebraicOf μ (m := m))) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_of_hodgeConjectureFor_aux X hT h

/-- The `harvestBetti_` twin gives the same statement. -/
example (hT : TorusCohomology μ)
    (h : letI := hT.finite
      HodgeBlocks.HodgeConjectureFor
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) hT)
        (fun {m} => isAlgebraicOf μ (m := m))) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_hodgeConjectureFor _ _ hT h

/-- **The abelian curve milestone for abelian `X`**: `hdg_le_span_abelian_g1` (and its twin
`harvestBetti_hdg_le_span_abelian_g1`) with `hF`, `hB` and `hD` supplied.
Source: `hdg_le_span_abelian_g1`, by the shared degree argument; C1, C2, C4 through
`finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian` and `hodgeDecomposition_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g1 (hT : TorusCohomology μ)
    (hH : CycleClassIsHodge X) (h11 : LefschetzOneOneHyp)
    (hg : dim X.left = 1) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g1_aux X hT hH h11 hg

/-- The `harvestBetti_` twin gives the same statement. -/
example (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ) (hH : CycleClassIsHodge X)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 1) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g1 (spec_bettiDeRhamIso_abelian X)
    (hodgeDecomposition_of_abelian X) hT hH h11 hg

/-- **The abelian surface milestone for abelian `X`**: `hdg_le_span_abelian_g2` (and its twin
`harvestBetti_hdg_le_span_abelian_g2`) with `hF`, `hB` and `hD` supplied.
Source: a restatement of the Blocks theorem `HodgeBlocks.hodgeConjecture_g2` through the transfer
`hdg_le_span_of_hodgeConjectureFor`, as for `hdg_le_span_abelian_g2`; C1, C2, C4 through
`finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian` and `hodgeDecomposition_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g2 (hT : TorusCohomology μ)
    (hM : CycleClassMultiplicative μ) (hH : CycleClassIsHodge X) {η : HQ X 2}
    (hA : AlgebraicTimesDivisor X μ η) (hL : HardLefschetz X μ η) (h11 : LefschetzOneOneHyp)
    (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g2_aux X hT hM hH hA hL h11 hg

/-- The `harvestBetti_` twin gives the same statement. -/
example (hT : TorusCohomology μ) (hM : CycleClassMultiplicative μ) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X μ η) (hL : HardLefschetz X μ η)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g2 (spec_bettiDeRhamIso_abelian X)
    (hodgeDecomposition_of_abelian X) hT hM hH hA hL h11 hg

/-- **The Weil-class connector for abelian `X`**: `hdg_le_span_of_weilClassesAlgebraic` (and its
twin `harvestBetti_hdg_le_span_of_weilClassesAlgebraic`) with `hF`, `hB` and `hD` supplied.
Algebraic Weil classes (`hWA`, not proved) and generation (`hGen`, not proved) give
`Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p` for every `p`.
Source: Fulton, *Intersection Theory*, 2nd ed., Corollary 19.2 (through
`CycleClassMultiplicative`) and Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 1 §2
(through `LefschetzOneOneHyp`), as for `hdg_le_span_of_weilClassesAlgebraic`; C1, C2, C4 through
`finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian` and `hodgeDecomposition_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_of_weilClassesAlgebraic (hT : TorusCohomology μ)
    {d : ℚ}
    (A : letI := hT.finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) hT).weight1 d)
    (hW : letI := hT.finite; A.IsWeilType)
    (hWA : WeilClassesAlgebraic (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) hT A hW)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil (finbetti_finiteBetti X)
      (spec_bettiDeRhamIso_abelian X) (hodgeDecomposition_of_abelian X) hT A hW)
    (hM : CycleClassMultiplicative μ) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_of_weilClassesAlgebraic_aux X hT A hW hWA hGen hM h11

/-- The `harvestBetti_` twin gives the same statement. -/
example (hT : TorusCohomology μ) {d : ℚ}
    (A : letI := hT.finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) hT).weight1 d)
    (hW : letI := hT.finite; A.IsWeilType)
    (hWA : WeilClassesAlgebraic (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) hT A hW)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil (finbetti_finiteBetti X)
      (spec_bettiDeRhamIso_abelian X) (hodgeDecomposition_of_abelian X) hT A hW)
    (hM : CycleClassMultiplicative μ) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_weilClassesAlgebraic _ _ hT A hW hWA hGen hM h11

/-- **`F1569StatementFor` plus generation gives HC on each abelian member of `M`**:
`hdg_le_span_of_f1569Statement` with `hF`, `hB` and `hD` supplied, for every cup-product family
`cup` with `TorusCohomology (cup X)`, and with `F1569StatementFor cup` read as the equivalent
`F1569StatementForAbelian cup` (`f1569StatementForAbelian_iff`). `hF1569` and `hGen` (generation,
not proved) stay explicit. Source: the reduction `hdg_le_span_of_weilClassesAlgebraic` and van
Geemen, LNM 1594 (through `HodgeRingGeneratedByDivisorsAndWeil`), as for
`hdg_le_span_of_f1569Statement`; C1, C2, C4 through `finbetti_finiteBetti`,
`spec_bettiDeRhamIso_abelian` and `hodgeDecomposition_of_abelian`. `hF1569` and `hGen` (generation)
stay explicit hypotheses and are not proved in this file. -/
@[hodge_milestone] theorem abelian_hdg_le_span_of_f1569Statement
    (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) (hF1569 : F1569StatementForAbelian cup)
    (hT : TorusCohomology (cup X))
    (A : letI := hT.finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) hT).weight1 3)
    {η : HQ X 2} (hM : IsMemberOfM (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) hT A η)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil (finbetti_finiteBetti X)
      (spec_bettiDeRhamIso_abelian X) (hodgeDecomposition_of_abelian X) hT A hM.isWeilType)
    (hC9 : CycleClassMultiplicative (cup X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_of_f1569Statement_aux X cup hF1569 hT A hM hGen hC9 h11

/-- The `harvestBetti_` twin gives the same statement, through
`harvestBetti_f1569StatementForBetti_iff`. -/
example (cup : ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom], CupProduct X) (hF1569 : F1569StatementForAbelian cup)
    (hT : TorusCohomology (cup X))
    (A : letI := hT.finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) hT).weight1 3)
    {η : HQ X 2} (hM : IsMemberOfM (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) hT A η)
    (hGen : HodgeRingGeneratedByDivisorsAndWeil (finbetti_finiteBetti X)
      (spec_bettiDeRhamIso_abelian X) (hodgeDecomposition_of_abelian X) hT A hM.isWeilType)
    (hC9 : CycleClassMultiplicative (cup X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_f1569Statement cup
    ((harvestBetti_f1569StatementForBetti_iff cup).mpr ((f1569StatementForAbelian_iff cup).mp hF1569)) _ _ hT A hM hGen hC9 h11

/-! ### Milestones freed at `μ = cupProductOf X` -/

/-- **The abelian threefold milestone for abelian `X`, at `cupProductOf X`**:
`hdg_le_span_abelian_g3` (and its twin `harvestBetti_hdg_le_span_abelian_g3`) at
`μ = cupProductOf X`, with `hF`, `hB`, `hD`, `hT` and `hC` supplied. O3 (`hL`) stays explicit; its
reductions to nondegeneracy and to `cupPow ≠ 0` are the restatements of the
`AbelianMilestones.lean` milestones below.
Source: a restatement of the Blocks theorem `HodgeBlocks.hodgeConjecture_g3` through the transfer
`hdg_le_span_of_hodgeConjectureFor`, as for `hdg_le_span_abelian_g3`; C1, C2, C4, C7, O5
through `finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian`, `hodgeDecomposition_of_abelian`,
`torusCohomology_cupProductOf` and `cupFiltered_cupProductOf_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g3
    (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X) {η : HQ X 2}
    (hA : AlgebraicTimesDivisor X (cupProductOf X) η) (hL : HardLefschetz X (cupProductOf X) η)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g3_aux X hM hH hA hL h11 hg

/-- The `harvestBetti_` twin gives the same statement. -/
example (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hL : HardLefschetz X (cupProductOf X) η) (h11 : LefschetzOneOneHyp)
    (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_abelian_g3 (spec_bettiDeRhamIso_abelian X)
    (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) hM hH hA hL
    (cupFiltered_cupProductOf_of_abelian X) h11 hg

/-- **The case `m = 1` for abelian `X`, at `cup = cupProductOf`**:
`hdg_le_span_of_f1569Statement_of_hSU` (and its twin
`harvestBetti_hdg_le_span_of_f1569Statement_of_hSU`) at the family `fun X => cupProductOf X`, with
`hF`, `hB`, `hD`, `hT` and `hC` supplied, and with `F1569StatementFor` read as the equivalent
`F1569StatementForAbelian` (`f1569StatementForAbelian_iff`). `hF1569` and `hSU` (the Hodge-group
input, not proved) stay explicit. Source: as for `hdg_le_span_of_f1569Statement_of_hSU`; C1, C2, C4,
C7, O5 through `finbetti_finiteBetti`, `spec_bettiDeRhamIso_abelian`,
`hodgeDecomposition_of_abelian`, `torusCohomology_cupProductOf` and
`cupFiltered_cupProductOf_of_abelian`. `hF1569` and `hSU` (the Hodge-group input) stay explicit
hypotheses and are not proved in this file. -/
@[hodge_milestone] theorem abelian_hdg_le_span_of_f1569Statement_of_hSU
    (hF1569 : F1569StatementForAbelian (fun X _ _ _ => cupProductOf X))
    (A : letI := (torusCohomology_cupProductOf X).finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1 3)
    {η : HQ X 2} (hM : IsMemberOfM (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) A η)
    (hSU : F1575MemberHodgeGroupIsSU (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) A hM)
    (hC9 : CycleClassMultiplicative (cupProductOf X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_of_f1569Statement_of_hSU_aux X hF1569 A hM hSU hC9 h11

/-- The `harvestBetti_` twin gives the same statement, through
`harvestBetti_f1569StatementForBetti_iff`. -/
example (hF1569 : F1569StatementForAbelian (fun X _ _ _ => cupProductOf X))
    (A : letI := (torusCohomology_cupProductOf X).finite
      HodgeBlocks.WeilAction
        (abelianVarietyCohomologyOf (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
          (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1 3)
    {η : HQ X 2} (hM : IsMemberOfM (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) A η)
    (hSU : F1575MemberHodgeGroupIsSU (finbetti_finiteBetti X) (spec_bettiDeRhamIso_abelian X)
      (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X) A hM)
    (hC9 : CycleClassMultiplicative (cupProductOf X)) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  harvestBetti_hdg_le_span_of_f1569Statement_of_hSU (fun X _ _ _ => cupProductOf X)
    ((harvestBetti_f1569StatementForBetti_iff _).mpr ((f1569StatementForAbelian_iff _).mp hF1569))
    _ _ _ A hM
    (cupFiltered_cupProductOf_of_abelian X) hSU hC9 h11

/-! ### The `AbelianMilestones.lean` milestones (already at `cupProductOf X`) -/

/-- **The abelian curve milestone at `cupProductOf X`, with C2 and C4 supplied**:
`hdg_le_span_abelian_g1_cupProductOf` with `hB` and `hD` supplied.
Source: `RealDefs.hdg_le_span_abelian_g1`, as for `hdg_le_span_abelian_g1_cupProductOf`;
C2, C4 through `spec_bettiDeRhamIso_abelian` and `hodgeDecomposition_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g1_cupProductOf
    (hH : CycleClassIsHodge X)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 1) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g1_cupProductOf_aux X hH h11 hg

/-- On the cubic `E`, it asks only for `CycleClassIsHodge E` and `LefschetzOneOneHyp`. -/
example (hH : CycleClassIsHodge E) (h11 : LefschetzOneOneHyp) :
    ∀ p : ℕ, Hdg^p(E; ℚ) ≤ algebraicCycleClassSpan E p :=
  abelian_hdg_le_span_g1_cupProductOf E hH
    h11 E_dim

/-- **The abelian surface milestone at `cupProductOf X`, O3 by nondegeneracy, with C2 and C4
supplied**: `hdg_le_span_abelian_g2_cupProductOf` with `hB` and `hD` supplied.
Source: `RealDefs.hdg_le_span_abelian_g2`, `hardLefschetz_abelian`, as for
`hdg_le_span_abelian_g2_cupProductOf`; C2, C4 through `spec_bettiDeRhamIso_abelian` and
`hodgeDecomposition_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g2_cupProductOf
    (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : Foundations.Symplectic.IsNondegenerate
      (((torusCohomology_cupProductOf X).cupWedgeEquiv 2).symm η))
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g2_cupProductOf_aux X hM hH hA hη h11 hg

/-- It is the surface restatement above at `μ = cupProductOf X`, with O3 from nondegeneracy. -/
example (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : Foundations.Symplectic.IsNondegenerate
      (((torusCohomology_cupProductOf X).cupWedgeEquiv 2).symm η))
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g2 X (torusCohomology_cupProductOf X) hM hH hA
    (hardLefschetz_abelian X hη) h11 hg

/-- **The abelian threefold milestone at `cupProductOf X`, O3 by nondegeneracy, with C2, C4 and O5
supplied**: `hdg_le_span_abelian_g3_cupProductOf` with `hB`, `hD` and `hC` supplied.
Source: `RealDefs.hdg_le_span_abelian_g3`, `hardLefschetz_abelian`, as for
`hdg_le_span_abelian_g3_cupProductOf`; C2, C4, O5 through `spec_bettiDeRhamIso_abelian`,
`hodgeDecomposition_of_abelian` and `cupFiltered_cupProductOf_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g3_cupProductOf
    (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : Foundations.Symplectic.IsNondegenerate
      (((torusCohomology_cupProductOf X).cupWedgeEquiv 2).symm η))
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g3_cupProductOf_aux X hM hH hA hη h11 hg

/-- It is the threefold restatement above, with O3 from nondegeneracy. -/
example (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : Foundations.Symplectic.IsNondegenerate
      (((torusCohomology_cupProductOf X).cupWedgeEquiv 2).symm η))
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g3 X hM hH hA (hardLefschetz_abelian X hη) h11 hg

/-- **The abelian surface milestone at `cupProductOf X`, O3 by `cupPow ≠ 0`, with C2 and C4
supplied**: `hdg_le_span_abelian_g2_of_cupPow` with `hB` and `hD` supplied.
Source: `RealDefs.hdg_le_span_abelian_g2`, `hardLefschetz_abelian_of_cupPow`, as for
`hdg_le_span_abelian_g2_of_cupPow`; C2, C4 through `spec_bettiDeRhamIso_abelian` and
`hodgeDecomposition_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g2_of_cupPow
    (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : cupPow X (cupProductOf X) η 2 ≠ 0)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g2_of_cupPow_aux X hM hH hA hη h11 hg

/-- It is the surface restatement above, with O3 from `cupPow ≠ 0`. -/
example (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : cupPow X (cupProductOf X) η 2 ≠ 0)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 2) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g2 X (torusCohomology_cupProductOf X) hM hH hA
    (hardLefschetz_abelian_of_cupPow X (by rw [hg]; exact hη)) h11 hg

/-- **The abelian threefold milestone at `cupProductOf X`, O3 by `cupPow ≠ 0`, with C2, C4 and O5
supplied**: `hdg_le_span_abelian_g3_of_cupPow` with `hB`, `hD` and `hC` supplied.
Source: `RealDefs.hdg_le_span_abelian_g3`, `hardLefschetz_abelian_of_cupPow`, as for
`hdg_le_span_abelian_g3_of_cupPow`; C2, C4, O5 through `spec_bettiDeRhamIso_abelian`,
`hodgeDecomposition_of_abelian` and `cupFiltered_cupProductOf_of_abelian`. -/
@[hodge_milestone] theorem abelian_hdg_le_span_g3_of_cupPow
    (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : cupPow X (cupProductOf X) η 3 ≠ 0)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g3_of_cupPow_aux X hM hH hA hη h11 hg

/-- It is the threefold restatement above, with O3 from `cupPow ≠ 0`. -/
example (hM : CycleClassMultiplicative (cupProductOf X)) (hH : CycleClassIsHodge X)
    {η : HQ X 2} (hA : AlgebraicTimesDivisor X (cupProductOf X) η)
    (hη : cupPow X (cupProductOf X) η 3 ≠ 0)
    (h11 : LefschetzOneOneHyp) (hg : dim X.left = 3) :
    ∀ p : ℕ, Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p :=
  abelian_hdg_le_span_g3 X hM hH hA
    (hardLefschetz_abelian_of_cupPow X (by rw [hg]; exact hη)) h11 hg

end Restatements

end HodgeLean.Adapters
