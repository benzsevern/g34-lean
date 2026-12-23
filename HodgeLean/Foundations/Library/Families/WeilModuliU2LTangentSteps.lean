/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_CerednikDrinfeld_QM_exists_injective_range_iff_isTangentVector.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_CerednikDrinfeld_QM_finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_CerednikDrinfeld_QM_finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Ported.FLT.Theorems.Thm_CerednikDrinfeld_QM_exists_injective_range_iff_isTangentVector
public import HodgeLean.Ported.FLT.Theorems.Thm_CerednikDrinfeld_QM_finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension

@[expose] public section

/-! # U2 remainder: the tangent steps (T1) and (T2) of the trace locus, built

`exists_injective_range_iff_isTangentVector` (T1) and
`finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension` (T2) are the texts of the former  steps
`WeilModuli.exists_injective_range_iff_isTangentVector` and
`WeilModuli.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension`: FLT's nodes with unchanged
statements, at universe `0` for (T2). Their bodies are the FLT nodes, ported with their solutions and the
three FLT nodes behind them (`AlgebraicGeometry.Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`,
`AlgHom.exists_cotangent_linearMap_of_fst_eq`, `AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2LTangentSteps

/-- (T1) built: the tangent space of a relative group law at a geometric point, a `k`-vector space `V` with an
injection onto the tangent vectors that turns addition into the group law and scalars into `tangentScale`. Source:
FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.exists_injective_range_iff_isTangentVector`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_injective_range_iff_isTangentVector.lean` l.12; statement checked against
source, unchanged; ported with its solution). -/
theorem exists_injective_range_iff_isTangentVector
    {B : Type} [CommRing B] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (k : Type) [Field k] (sk : B →+* k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (τ : V → SchemeHomOver (tangentBase k sk) f),
      Function.Injective τ ∧
      (∀ P, P ∈ Set.range τ ↔ IsTangentVector L k sk P) ∧
      (∀ v w, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w)) ∧
      (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) :=
  CerednikDrinfeld.QM.exists_injective_range_iff_isTangentVector L k sk

/-- (T2) built: the tangent space of a group law smooth of relative dimension `n` has dimension `n`. Source: FLT,
anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension`
(`Theorems/Thm_CerednikDrinfeld_QM_finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension.lean` l.11;
statement checked against source, with the universe `u` set to `0`; ported with its solution). -/
theorem finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (n : ℕ) [SmoothOfRelativeDimension n f]
    (k : Type) [Field k] (sk : S →+* k)
    (V : Type) [AddCommGroup V] [Module k V] (τ : V → SchemeHomOver (tangentBase k sk) f)
    (hinj : Function.Injective τ)
    (hrange : ∀ P : SchemeHomOver (tangentBase k sk) f, P ∈ Set.range τ ↔ IsTangentVector L k sk P)
    (hadd : ∀ v w : V, τ (v + w) = L.mul (tangentBase k sk) (τ v) (τ w))
    (hsmul : ∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) :
    Module.finrank k V = n :=
  CerednikDrinfeld.QM.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension L n k sk V τ hinj hrange
    hadd hsmul

end HodgeLean.Foundations.Library.Families.WeilModuliU2LTangentSteps

end
