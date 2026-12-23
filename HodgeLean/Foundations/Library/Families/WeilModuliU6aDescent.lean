/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU6aDescentProofs

/-! # U6a (W3a.2): Weil structures glue along a Zariski cover of an affine base

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a fine moduli space of Weil-type polarized
abelian varieties with level structure); checked against source, not re-read here.

- `weilStructure_exists_forall_isPullback_of_forall_away`: let `X` be a polarised abelian scheme over `S`, `r i`
  elements generating the unit ideal, `Xl i` base changes of `X` to `S[1/r i]` carrying Weil structures `wl i`, such that
  any base changes of `wl i` and `wl j` to `S[1/(r i r j)]` are isomorphic. Then `X` carries a Weil structure whose base
  change to each `S[1/r i]` is `wl i`.

The consumer is U6b (`weilPair_exists_isFineModuli_of_finiteType`, gluing the representing schemes over a fine moduli
`M₀`), through the second U6a statement (`WeilModuliU6aTransition.lean`).

Scope. Claimed: existence of the glued Weil structure. Not claimed: its uniqueness (it holds, since a Weil structure is
determined by its action and the action is determined on an open cover, but U6b does not need it as a statement), and
nothing about the existence of the local structures `wl i`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U6a / W3a.2: Weil structures glue along a Zariski cover of an affine base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_forall_isPullback_of_forall_away_of_isMaximalOrder_of_isUnit_two.lean`;
statement checked against source), adapted from `QMStructure` to W1's `WeilStructure`, through FLT's
Thm. `QMStructure.exists_act_comp_eq_of_forall_away_of_isMaximalOrder` and
Thm. `QMStructure.act_laws_of_forall_comp_eq_of_forall_away` (adapted), with Rosati compatibility and symmetry descended
by FLT's Thm. `Polarisation.RosatiCompatible.of_forall_away_of_isInvertible` and Thm. `Polarisation.IsSymmetric.of_forall_away`
(ported). The QM node's maximal-order and `IsUnit 2` hypotheses feed its level point and canonical polarisation, which a
Weil structure does not carry. -/
theorem weilStructure_exists_forall_isPullback_of_forall_away {O : Type} [CommRing O] {star : O → O}
    {sig : ℕ} {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (X : PolarisedAbelianScheme g d n S) {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (Xl : ∀ i, PolarisedAbelianScheme g d n (Localization.Away (r i)))
    (hXl : ∀ i, PolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r i))) X (Xl i))
    (wl : ∀ i, WeilStructure O star sig (Xl i))
    (hagree : ∀ (i j : Fin k)
      (Y : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w : WeilStructure O star sig Y)
      (Y' : PolarisedAbelianScheme g d n (Localization.Away (r i * r j))) (w' : WeilStructure O star sig Y'),
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayRight (r i) (r j) :
          Localization.Away (r i) →+* Localization.Away (r i * r j)) (wl i) w →
      WeilStructure.IsPullback
        (IsLocalization.Away.awayToAwayLeft (r j) (r i) :
          Localization.Away (r j) →+* Localization.Away (r i * r j)) (wl j) w' →
      WeilStructure.Iso w w') :
    ∃ w : WeilStructure O star sig X, ∀ i, WeilStructure.IsPullback (algebraMap S (Localization.Away (r i))) w (wl i) :=
  HodgeLean.Foundations.Library.Families.WeilModuliU6aDescentProofs.weilStructure_exists_forall_isPullback_of_forall_away_aux
    hn hn' X r hr Xl hXl wl hagree

end HodgeLean.Foundations.Library.Families.WeilModuli

end
