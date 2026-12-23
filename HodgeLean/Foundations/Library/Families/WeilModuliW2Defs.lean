/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Definitions/Def_CerednikDrinfeld_QMLatticeAction.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_finite_represents_of_isUnit_two_of_finiteType.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs

/-! # W2-D: actions of `O` on group schemes, their representing schemes, and representing schemes of Weil structures

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a smooth connected quasi-projective variety
with a universal abelian scheme `𝒜 → ℳ` carrying a `K`-action); checked against source.

 Only the `Source:` lines were added to the docstrings:
- `IsGroupPullback φ L L' g`: `g : A' ⟶ A` is a base change of the group scheme `(f, L)` over `Spec S` along
  `Spec φ` (a pullback square) that carries the group law `L'` to `L`. A local copy of FLT's
  `CerednikDrinfeld.QM.IsGroupPullback`, which is not ported;
- `WeilAction O f L`: an action of the commutative ring `O` on `(f, L)` by endomorphisms over the base that respect
  the group law, with `act 1 = 𝟙`, `act (x * y) = act y ≫ act x` and additivity on points: the action part of W1's
  `WeilStructure` (FLT's `LatticeAction` with `O` in place of a lattice in a quaternion algebra).
- `RepresentsWeilActions O L E πE cl`: `E` over `Spec R` with the classifying map `cl` represents `O`-actions on group
  pullbacks of `(f, L)`: `cl` is natural in further group pullbacks (`cl_comp`), onto (`cl_surjective`) and injective
  (`cl_injective`). FLT's `RepresentsLatticeActions` with `WeilAction`.
- `WeilStructure.Represents O star sig X ζ ptZ`: `ζ : Z ⟶ Spec R` with the point map `ptZ` represents W1's Weil
  structures on base changes of `X`: `ptZ` is natural in base change of Weil structures (`nat`), onto (`surj`) and
  injective (`inj`). These are the three representability clauses of FLT's
  `QMStructure.exists_finite_represents_of_isUnit_two_of_finiteType`, bundled as one structure so that the W2/W3
  units pass them as one hypothesis.

Scope: definitions only. Nothing here asserts that an action, a representing scheme or a Weil structure exists; those
are stated in `weilStructure_exists_finite_represents`. The checks are in `WeilModuliW2Checks`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- W2-D: local copy of FLT's `CerednikDrinfeld.QM.IsGroupPullback` (`Definitions/Def_CerednikDrinfeld_QMLatticeAction`,
unported); the port leg PW brings the original.
Source: anthropics/fermats-last-theorem at 6e837e75 (2026), definition `CerednikDrinfeld.QM.IsGroupPullback`,
`Definitions/Def_CerednikDrinfeld_QMLatticeAction.lean` l.55-63 (the universe `u` set to `0`, otherwise unchanged;
checked against source).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 (the universal abelian
scheme `𝒜 → ℳ`, whose base changes are the group pullbacks here; checked against source). -/
def IsGroupPullback {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of S')} (L' : RelativeGroupLaw S' f') (g : A' ⟶ A) : Prop :=
  ∃ hg : CategoryTheory.IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)),
    ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1

/-- W2-D: an action of the commutative ring `O` on a commutative group scheme by endomorphisms over the base
(FLT's `LatticeAction` with `O` in place of a quaternion order).
Source: anthropics/fermats-last-theorem at 6e837e75 (2026), definition `CerednikDrinfeld.QM.LatticeAction`,
`Definitions/Def_CerednikDrinfeld_QMLatticeAction.lean` l.16-32 (the lattice `↥Λ` replaced by the commutative ring
`O`, so `act_one` and `act_mul` lose their membership hypotheses; the universe `u` set to `0`; checked against
source).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 (the universal abelian
scheme `𝒜 → ℳ` carries a `K`-action; checked against source). -/
structure WeilAction (O : Type) [CommRing O] {S : Type} [CommRing S] {A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) : Type where
  act : O → (A ⟶ A)
  act_over : ∀ x : O, act x ≫ f = f
  act_hom : ∀ (x : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t f),
    pushPt (act x) (act_over x) (L.mul t P Q) =
      L.mul t (pushPt (act x) (act_over x) P) (pushPt (act x) (act_over x) Q)
  act_one : act 1 = 𝟙 A
  act_mul : ∀ x y : O, act (x * y) = act y ≫ act x
  act_add : ∀ (x y : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (P : SchemeHomOver t f),
    pushPt (act (x + y)) (act_over (x + y)) P =
      L.mul t (pushPt (act x) (act_over x) P) (pushPt (act y) (act_over y) P)

/-- W2-D: `E` represents `O`-actions on group pullbacks of `(f, L)` (FLT's `RepresentsLatticeActions`).
Source: anthropics/fermats-last-theorem at 6e837e75 (2026), definition
`CerednikDrinfeld.QM.RepresentsLatticeActions`, `Definitions/Def_CerednikDrinfeld_QMLatticeAction.lean` l.65-86
(`LatticeAction Λ` replaced by `WeilAction O`, `↥Λ` by `O`, the universe `u` set to `0`; checked against source).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 (checked against
source). -/
structure RepresentsWeilActions (O : Type) [CommRing O] {R : Type} [CommRing R]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
      (L' : RelativeGroupLaw R' f') (g : A' ⟶ A), IsGroupPullback φ L L' g →
      WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE) : Prop where
  cl_comp : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
      (L' : RelativeGroupLaw R' f') (g : A' ⟶ A) (hg : IsGroupPullback φ L L' g) (X' : WeilAction O f' L')
      (R'' : Type) [CommRing R''] (ψ : R' →+* R'') {A'' : Scheme.{0}} {f'' : A'' ⟶ Spec (CommRingCat.of R'')}
      (L'' : RelativeGroupLaw R'' f'') (g'' : A'' ⟶ A) (hg'' : IsGroupPullback (ψ.comp φ) L L'' g'')
      (X'' : WeilAction O f'' L'') (h : A'' ⟶ A'),
      IsGroupPullback ψ L' L'' h → h ≫ g = g'' → (∀ x : O, X''.act x ≫ h = h ≫ X'.act x) →
      (cl R'' (ψ.comp φ) L'' g'' hg'' X'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (cl R' φ L' g hg X').1
  cl_surjective : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}}
      {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g : A' ⟶ A)
      (hg : IsGroupPullback φ L L' g) (s : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE),
      ∃ X' : WeilAction O f' L', cl R' φ L' g hg X' = s
  cl_injective : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}}
      {f' : A' ⟶ Spec (CommRingCat.of R')} (L' : RelativeGroupLaw R' f') (g : A' ⟶ A)
      (hg : IsGroupPullback φ L L' g) (X₁ X₂ : WeilAction O f' L'),
      cl R' φ L' g hg X₁ = cl R' φ L' g hg X₂ → X₁ = X₂

/-- W2-D: `ζ : Z ⟶ Spec R` with `ptZ` represents Weil structures on base changes of `X` (the three clauses of FLT's QM
representability templates, bundled). Source: anthropics/fermats-last-theorem at 6e837e75 (2026), theorem
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_finite_represents_of_isUnit_two_of_finiteType`,
`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_finite_represents_of_isUnit_two_of_finiteType.lean`
l.38 and l.52-68 (its last three conclusion clauses, with `QMStructure Λ star β` replaced by `WeilStructure O star sig`,
`PolarisedAbelianScheme 2 d m` by `PolarisedAbelianScheme g d n`, as fields `nat`, `surj`, `inj`; checked against
source). Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (ℳ with its universal abelian scheme
with `K`-action; checked against source). -/
structure WeilStructure.Represents (O : Type) [CommRing O] (star : O → O) (sig : ℕ) {g d n : ℕ}
    {R : Type} [CommRing R] (X : PolarisedAbelianScheme g d n R) {Z : Scheme.{0}}
    (ζ : Z ⟶ Spec (CommRingCat.of R))
    (ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ) : Prop where
  nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (φ : R →+* T) (φ' : R →+* T') (ψ : T →+* T'),
    ψ.comp φ = φ' →
    ∀ (X' : PolarisedAbelianScheme g d n T) (X'' : PolarisedAbelianScheme g d n T')
      (hX' : PolarisedAbelianScheme.IsPullback φ X X') (hX'' : PolarisedAbelianScheme.IsPullback φ' X X'')
      (w' : WeilStructure O star sig X') (w'' : WeilStructure O star sig X''),
      WeilStructure.IsPullback ψ w' w'' →
        (ptZ T' φ' X'' hX'' w'').1 = Spec.map (CommRingCat.ofHom ψ) ≫ (ptZ T φ X' hX' w').1
  surj : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T)
    (hX' : PolarisedAbelianScheme.IsPullback φ X X') (z : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
    ∃ w' : WeilStructure O star sig X', ptZ T φ X' hX' w' = z
  inj : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T)
    (hX' : PolarisedAbelianScheme.IsPullback φ X X') (w' w'' : WeilStructure O star sig X'),
    ptZ T φ X' hX' w' = ptZ T φ X' hX' w'' → w' = w''

end HodgeLean.Foundations.Library.Families.WeilModuli

end
