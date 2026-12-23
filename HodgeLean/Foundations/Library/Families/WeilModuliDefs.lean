/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Definitions/Def_CerednikDrinfeld_QMModuli.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli

/-! # W1: Weil structures on FLT polarised abelian schemes, Weil pairs and their fine moduli

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (the paper's ℳ = Γ(ℓ)\ℋₙ, a smooth connected quasi-projective
variety parametrizing polarized abelian `2n`-folds of Weil type for `K` with Hermitian form of signature `(n, n)`
and discriminant 𝔡, with a universal abelian scheme `𝒜 → ℳ` carrying a `K`-action) and def:weiltype l.139-141
(both embeddings of `K` occur with multiplicity `n` on `T₀A`; `E(ι(a)x, y) = E(x, ι(ā)y)`); checked against source.

- `WeilStructure O star sig X`: an action `act : O → End(X.A)` of a commutative ring `O` with an involution `star`
  on an FLT polarised abelian scheme `X` over `S`, by endomorphisms over the base that respect the group law, with
  `act 1 = 𝟙`, `act (x * y) = act y ≫ act x` and additivity on points; at every geometric point the trace of `act x`
  on the tangent space is `sig * m` whenever `x + star x = m` (signature `(sig, sig)`: at `x = 1`, `m = 2` the
  tangent dimension is `2 * sig`); Rosati compatibility of `act` with the polarization through `star` (FLT's
  `Polarisation.RosatiCompatible`); and symmetry of the polarization (`[-1]^* L ≅ L` locally on the base).
- `WeilStructure.IsPullback φ w w'`: `w'` is the base change of `w` along `φ : S →+* S'`.
- `WeilStructure.Iso w w'`: an isomorphism of the underlying schemes over one base, matching the group laws, the
  level points, the polarizations locally on the base and the two actions.
- `WeilPair O star sig g d n Q S`: an object of FLT's `PolarisedAbelianScheme.Satisfying g d n Q S` with a Weil
  structure.
- `WeilPair.IsFineModuli O star sig g d n Q MK πK ptK`: `MK` with `ptK` represents Weil pairs up to
  `WeilStructure.Iso` on affine schemes over `Spec B`, in the shape of FLT's
  `PolarisedAbelianScheme.Satisfying.IsFineModuli`.

Why the field `symmetric`: FLT's `PolarisedAbelianScheme.Iso` keeps the line bundle up to isomorphism
locally on the base, not its class, and Rosati compatibility reads only the Mumford bundle, which is translation
invariant. So the translates `t_x^* L` of a Weil pair are again Weil pairs, and without `symmetric` the fibres of the
forget map to FLT's theta-type moduli are positive dimensional (total dimension `n² + 2n`). With `symmetric` only the
translates with `2x` in the kernel of the polarization remain, a finite set. FLT rigidifies its QM moduli the same
way (`PolarisedAbelianScheme.RootedSymmetricOfType`).

Scope: definitions only. FLT's theta-type moduli `M` (`PolarisedAbelianScheme.Satisfying.IsFineModuli`) is not the
paper's ℳ: ℳ is a chosen connected component of a Weil-type moduli `MK` finite over `M` (units W2, W3,
M2). Nothing here asserts that any `WeilStructure` exists.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- **W1: a Weil structure of signature `(sig, sig)`** on an FLT polarised abelian scheme `X` over `S`, for a
commutative ring `O` (at the paper's data, `𝒪_K` for the imaginary quadratic field `K`) with involution `star`
(complex conjugation of `K`). `act` is an action by endomorphisms over the base that respect the group law
(`act_hom`, `act_add`, `act_one`, `act_mul`); `act_trace` is the multiplicity condition of def:weiltype (both
embeddings of `K` with multiplicity `sig` on the tangent space, read through the trace of `act x` on the tangent
space at each geometric point, at elements with `x + star x ∈ ℤ`); `rosati` is `E(ι(a)x, y) = E(x, ι(ā)y)` in FLT's
form; `symmetric` asks `[-1]^* L ≅ L` locally on the base. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), def:weiltype
l.139-141 and subsec:moduli l.148-150 (checked against source); van Geemen, *An introduction to the Hodge
conjecture for abelian varieties* (1994), Lemma 5.2 (signature `(n, n)` of `H`; checked against source). Source:
`CerednikDrinfeld.QM.FakeEllipticCurve` (FLT port of anthropics/fermats-last-theorem at 6e837e75), the fields `act`
to `act_trace`, and `Polarisation.RosatiCompatible`, `Polarisation.IsSymmetric`. -/
structure WeilStructure (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} {S : Type} [CommRing S] (X : PolarisedAbelianScheme g d n S) : Type 1 where
  act : O → (X.A ⟶ X.A)
  act_over : ∀ x : O, act x ≫ X.f = X.f
  act_hom : ∀ (x : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t X.f),
    pushPt (act x) (act_over x) (X.L.mul t P Q) =
      X.L.mul t (pushPt (act x) (act_over x) P) (pushPt (act x) (act_over x) Q)
  act_one : act 1 = 𝟙 X.A
  act_mul : ∀ x y : O, act (x * y) = act y ≫ act x
  act_add : ∀ (x y : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (P : SchemeHomOver t X.f),
    pushPt (act (x + y)) (act_over (x + y)) P =
      X.L.mul t (pushPt (act x) (act_over x) P) (pushPt (act y) (act_over y) P)
  act_trace : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k)
    (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (τ : V → SchemeHomOver (tangentBase k sk) X.f), Function.Injective τ →
    (∀ P : SchemeHomOver (tangentBase k sk) X.f, P ∈ Set.range τ ↔ IsTangentVector X.L k sk P) →
    (∀ v w : V, τ (v + w) = X.L.mul (tangentBase k sk) (τ v) (τ w)) →
    (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
    ∀ (x : O) (Φ : V →ₗ[k] V), (∀ v : V, τ (Φ v) = pushPt (act x) (act_over x) (τ v)) →
    ∀ m : ℤ, x + star x = (m : O) → LinearMap.trace k V Φ = ((sig * m : ℤ) : k)
  rosati : Polarisation.RosatiCompatible X.f X.L X.pol act act_over star
  symmetric : Polarisation.IsSymmetric X.f X.L X.pol

/-- **W1: base change of Weil structures.** `w'` on `X'` over `S'` is the base change of `w` on `X` over `S` along
`φ : S →+* S'`: a base-change morphism `c : X'.A ⟶ X.A` of the polarised abelian schemes over
`Spec φ` (`SatisfyingUniversalFamily.IsLocalPullbackHom`) that intertwines the two actions.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), subsec:moduli l.148-150 (the universal family
`𝒜 → ℳ` with `K`-action; checked against source).
Source: `PolarisedAbelianScheme.IsPullback` (FLT port of anthropics/fermats-last-theorem at 6e837e75). -/
def WeilStructure.IsPullback {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {X : PolarisedAbelianScheme g d n S} {X' : PolarisedAbelianScheme g d n S'}
    (w : WeilStructure O star sig X) (w' : WeilStructure O star sig X') : Prop :=
  ∃ c : X'.A ⟶ X.A,
    SatisfyingUniversalFamily.IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) X X' c ∧
      ∀ x : O, w'.act x ≫ c = c ≫ w.act x

/-- **W1: isomorphism of Weil pairs over one base.** An isomorphism `e : X.A ≅ X'.A` such that `e.hom` exhibits `X`
as the base change of `X'` along the identity of `Spec S` (`SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) X' X
e.hom`: group laws, level points and polarizations locally on the base) and which intertwines the two actions.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), subsec:moduli l.148-150 (points of ℳ are
isomorphism classes of polarized Weil-type abelian varieties with level structure; checked against source).
Source: `PolarisedAbelianScheme.Iso` (FLT port of anthropics/fermats-last-theorem at 6e837e75). -/
def WeilStructure.Iso {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {S : Type} [CommRing S] {X X' : PolarisedAbelianScheme g d n S}
    (w : WeilStructure O star sig X) (w' : WeilStructure O star sig X') : Prop :=
  ∃ e : X.A ≅ X'.A,
    SatisfyingUniversalFamily.IsLocalPullbackHom (𝟙 _) X' X e.hom ∧
      ∀ x : O, w.act x ≫ e.hom = e.hom ≫ w'.act x

/-- **W1: Weil pairs.** An object of FLT's `PolarisedAbelianScheme.Satisfying g d n Q S` (for the paper, `Q` is
FLT's theta-type condition) with a Weil structure of signature `(sig, sig)` on its underlying polarised abelian
scheme.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), def:weiltype l.139-141 and subsec:moduli
l.148-150 (checked against source).
Source: `PolarisedAbelianScheme.Satisfying` (FLT port of anthropics/fermats-last-theorem at 6e837e75). -/
abbrev WeilPair (O : Type) [CommRing O] (star : O → O) (sig g d n : ℕ)
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (S : Type) [CommRing S] : Type 1 :=
  Σ X : PolarisedAbelianScheme.Satisfying g d n Q S, WeilStructure O star sig X.val

/-- **W1: fine moduli of Weil pairs.** `MK` over `Spec B` with the point map `ptK` represents Weil pairs on affine
schemes over `Spec B` up to `WeilStructure.Iso`: `ptK` is constant on isomorphism classes (`pt_iso`), compatible with
base change (`pt_pullback`), onto (`pt_surjective`) and injective on isomorphism classes (`pt_injective`). The shape
is FLT's `PolarisedAbelianScheme.Satisfying.IsFineModuli` with Weil pairs in place of objects.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), subsec:moduli l.148-150 (ℳ with its universal
abelian scheme; checked against source); Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis
revision (2021), Thm. 1.4.1.11 and Cor. 1.4.1.12 (PEL moduli problems are representable by an algebraic space for
level `n ≥ 3`; checked against source).
Source: `PolarisedAbelianScheme.Satisfying.IsFineModuli` (FLT port of anthropics/fermats-last-theorem at 6e837e75). -/
structure WeilPair.IsFineModuli (O : Type) [CommRing O] (star : O → O) (sig g d n : ℕ)
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    {B : Type} [CommRing B] (MK : Scheme.{0}) (πK : MK ⟶ Spec (CommRingCat.of B))
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      WeilPair O star sig g d n Q S → SchemeHomOver s πK) : Prop where
  pt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (u u' : WeilPair O star sig g d n Q S), WeilStructure.Iso u.2 u'.2 → ptK S s u = ptK S s u'
  pt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
    (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
    Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
    ∀ (u : WeilPair O star sig g d n Q S) (u' : WeilPair O star sig g d n Q S'),
      WeilStructure.IsPullback φ u.2 u'.2 →
        (ptK S' s' u').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptK S s u).1
  pt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (x : SchemeHomOver s πK), ∃ u : WeilPair O star sig g d n Q S, ptK S s u = x
  pt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (u u' : WeilPair O star sig g d n Q S), ptK S s u = ptK S s u' → WeilStructure.Iso u.2 u'.2

end HodgeLean.Foundations.Library.Families.WeilModuli

end
