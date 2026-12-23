/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_CerednikDrinfeld_QM_isFinite_endKerStr_act_and_finrank_eq_natAbs_sq.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU2DegreeProofs

/-! # U2 (W2-A2), degree step: the degree of `act y` is bounded independently of the Weil action

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a fine moduli space of Weil-type polarized
abelian varieties with level structure); checked against source, not re-read here.

- `weilAction_exists_endDegree_le`: for a commutative ring `O` with a finite `ℤ`-basis, an element `y : O` and a
  dimension `g`, there is `D` such that `deg(act y) ≤ D` for every Weil action of `O` on every `g`-dimensional abelian
  variety over every algebraically closed field.

The consumer is `weilStructure_exists_forall_geomFibreH0Finrank_le` (`WeilModuliU2H0.lean`), at
`y = 1 + star (β j) * β j`.

Scope. Claimed: a bound, uniform in the field, the abelian variety and the action. Not claimed: the value of the
degree (FLT's QM node computes it through the reduced norm; for a Weil action the bound is all the consumer needs),
and nothing about the existence of a Weil action.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U2 / W2a.3a (one step, input of `weilStructure_exists_forall_geomFibreH0Finrank_le`): for a ring `O` with a finite
`ℤ`-basis and a fixed `y : O`, the degree of `act y` on a `g`-dimensional abelian variety over an algebraically closed
field is bounded independently of the action (the root bound for the degree polynomial of
`RelativeGroupLaw.exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle`, with the monic
`ℤ`-polynomial of `y` from `hβ`).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.isFinite_endKerStr_act_and_finrank_eq_natAbs_sq`
(`Theorems/Thm_CerednikDrinfeld_QM_isFinite_endKerStr_act_and_finrank_eq_natAbs_sq.lean`; statement checked against
source), adapted from the reduced-norm degree count of a quaternion order to a bound for a ring with a finite
`ℤ`-basis, through FLT's Thm.
`RelativeGroupLaw.exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle`
(`Theorems/Thm_GoodReductionJacobian_RelativeGroupLaw_exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle.lean`
l.50, ported; statement checked against source). -/
theorem weilAction_exists_endDegree_le (O : Type) [CommRing O]
    {r : ℕ} (β : Fin r → O) (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j) (g : ℕ) (y : O) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
      (L : RelativeGroupLaw K f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle K f)
      [SmoothOfRelativeDimension g f] (W : WeilAction O f L),
      L.endDegree ⟨W.act y, W.act_over y⟩ ≤ D :=
  HodgeLean.Foundations.Library.Families.WeilModuliU2DegreeProofs.weilAction_exists_endDegree_le_aux O β hβ g y

end HodgeLean.Foundations.Library.Families.WeilModuli

end
