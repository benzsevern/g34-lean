/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_formallyUnramified_of_represents.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs

/-! # U5 (W2c): Weil structures have base changes, and a scheme representing them is formally unramified

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a fine moduli space of Weil-type polarized
abelian varieties with level structure); checked against source, not re-read here.

- `WeilStructure.exists_isPullback`: a Weil structure `w` on `X` over `S` has a base change `w'` on every base change
  `X'` of `X` along a ring map `φ : S →+* S'` (`WeilStructure.IsPullback φ w w'`).
- `weilStructure_formallyUnramified_of_represents`: if `ζ : Z ⟶ Spec R` with the point map `ptZ` represents Weil
  structures on base changes of `X` (`WeilStructure.Represents`) and the level `n ≥ 3` is invertible on `R`, then `ζ`
  is formally unramified.

The consumers are U4 (`weilStructure_universallyClosed_of_represents`, through the DVR extension), U6a (gluing along a
Zariski cover) and the W2 body.

Scope. Claimed: existence of the base change, and formal unramifiedness of a representing scheme. Not claimed:
uniqueness of the base change (it holds up to the uniqueness of base-change morphisms at level `n ≥ 3` and rigidity,
which the second body uses, but the consumers do not need it as a statement), and nothing about the existence of a
Weil structure or of a representing scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U5 / W2c.1: Weil structures have base changes.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_isPullback`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_isPullback.lean` l.13; statement checked
against source), adapted from `QMStructure` to W1's `WeilStructure`, with the Rosati and symmetry conditions pulled back
by FLT's Thm. `Polarisation.RosatiCompatible.pullback_of_isPullback` and Thm. `Polarisation.IsSymmetric.pullback_of_isPullback`
(ported). -/
theorem WeilStructure.exists_isPullback {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {X : PolarisedAbelianScheme g d n S} {X' : PolarisedAbelianScheme g d n S'}
    (hX : PolarisedAbelianScheme.IsPullback φ X X') (w : WeilStructure O star sig X) :
    ∃ w' : WeilStructure O star sig X', WeilStructure.IsPullback φ w w' :=
  HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs.weilStructure_exists_isPullback_aux φ hX w

/-- U5 / W2c: a representing scheme is formally unramified (rigidity of endomorphisms).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm. `AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.formallyUnramified_of_represents`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_formallyUnramified_of_represents.lean` l.28;
statement checked against source), adapted from `QMStructure` to W1's `WeilStructure`, with the three representability
clauses bundled as `WeilStructure.Represents` and without the quaternion data (`q`, `q'`, `hB`, `Λ`, `μ`, `β`), which a
Weil structure does not need since its action determines it. -/
theorem weilStructure_formallyUnramified_of_represents (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (hn : 3 ≤ n) (R : Type) [CommRing R] (hn' : IsUnit ((n : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of R))
    (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ)
    (hrep : WeilStructure.Represents O star sig X ζ ptZ) : FormallyUnramified ζ :=
  HodgeLean.Foundations.Library.Families.WeilModuliU5Proofs.weilStructure_formallyUnramified_of_represents_aux
    O star sig hn R hn' X Z ζ ptZ hrep

end HodgeLean.Foundations.Library.Families.WeilModuli

end
