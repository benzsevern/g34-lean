module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesStepsProofs

/-!
# Steps C1–C5 of the marked-class map for split square-zero extensions

Fourteen one-step statements for the assembly of `split_markedSmoothLift_classes_aux`
(`AbelianDeformMarkedClassesProofs.lean`).

* C1 (split reference): the split lift and its projection, the base change between split
  references, and a lift atlas on any ordered affine cover for a split extension.
* C2 (realization and change cycles): every marked lift is realized by a cocycle on every
  atlas, and two cocycles differ by a degree-one derivation cycle.
* C3 (classes and marked isomorphism, direct atlas route): realization is invariant under
  marked isomorphism; one realizing cocycle gives a marked isomorphism; on one atlas equal
  change classes characterize realization of the same lift; the class does not depend on
  the atlas.
* C4 (coefficient comparison): `H¹` of derivations tensored with a finite `I` is `H¹` of
  ideal-valued derivations, with the representative property `[D] ⊗ a ↦ [D · a]`.
* C5 (coefficient base change): atlases and realizations pull back along
  `SquareZero.specMap k φ`, and change classes correspond under `id ⊗ φ`.

Implication from the existing lift-atlas, transition and Čech-derivation definitions to
these steps. Not claimed: the assembly of `split_markedSmoothLift_classes_aux` itself
(unit C6), uniqueness of the change cycle of a pair of transitions, and any statement about
non-split extensions beyond C2 and C3.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

/-- C1a. The split lift `X ×_k Spec (k ⊕ I)` of a smooth `k`-scheme: a marked smooth lift over
`π[k, I]` with a projection `p` to `X` that makes the square over `toBase k I` a pullback and
retracts the mark. Consumer: assembly step C6 of `split_markedSmoothLift_classes_aux` (the reference
`x₀`, `p` of conjunct (d)). Source: Stacks Project (2026), Lemma 92.21.1 (Tag 08UZ; the trivial
deformation is the base point of the torsor), as cited and checked; base change of smooth morphisms
from Mathlib v4.36.0. -/
theorem exists_split_markedSmoothLift
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    ∃ (x₀ : MarkedSmoothLift f π[k, I]) (p : x₀.Y ⟶ X),
      IsPullback p x₀.g f (SquareZero.toBase k I) ∧ x₀.reduction ≫ p = 𝟙 X :=
  exists_split_markedSmoothLift_aux f I

/-- C1b. Split references over `I` and over `J` are related by a morphism over
`SquareZero.specMap k φ` whose square is a pullback and which respects the marks.
Consumer: C6, conjunct (c), where C5b carries the reference cocycle along it.
Source: pasting of pullback squares (Mathlib v4.36.0, `IsPullback.of_right`) with
`SquareZero.specMap_toBase` and `SquareZero.basePoint_specMap`. -/
theorem exists_baseChange_of_split_markedSmoothLift
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    (x₀ : MarkedSmoothLift f π[k, I]) (p : x₀.Y ⟶ X)
    (hp : IsPullback p x₀.g f (SquareZero.toBase k I)) (hpr : x₀.reduction ≫ p = 𝟙 X)
    (y₀ : MarkedSmoothLift f π[k, J]) (q : y₀.Y ⟶ X)
    (hq : IsPullback q y₀.g f (SquareZero.toBase k J)) (hqr : y₀.reduction ≫ q = 𝟙 X) :
    ∃ c : y₀.Y ⟶ x₀.Y,
      IsPullback c y₀.g x₀.g (SquareZero.specMap k φ) ∧ y₀.reduction ≫ c = x₀.reduction :=
  exists_baseChange_of_split_markedSmoothLift_aux φ x₀ p hp hpr y₀ q hq hqr

/-- C1c. For a split extension every ordered affine cover of a smooth `k`-scheme carries a
lift atlas (the split charts `U_i ×_k Spec (k ⊕ I)`, with ideal sections on affine
subopens). Consumer: C6 (the atlas `A` of conjunct (d) on the given cover `K`).
Source: Stacks Project (2026), Lemma 37.2.3 (Tag 06AD) and Lemma 10.39.5 (Tag 00HD), as
checked at `AbelianDeformAtlas.lean`. -/
theorem nonempty_liftAtlas_split
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (K : X.OrderedAffineCover) :
    Nonempty (LiftAtlas π[k, I] f K) :=
  nonempty_liftAtlas_split_aux f I K

/-- C2a. Every marked smooth lift is realized by a descent cocycle on every lift atlas of
the same square-zero extension: each chart embeds onto the open of the lift over its affine
open. Consumer: C6 (the reference cocycle of `x₀` and the cocycle of each `x` in
conjunct (d)). Source: Stacks Project (2026), Lemma 37.11.7 (Tag 02H6) and Lemma 37.2.3
(Tag 06AD), as checked in the repository docstrings. -/
theorem exists_isCocycle_realizes
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (L : MarkedSmoothLift f π) :
    ∃ e : A.Transitions, e.IsCocycle ∧ e.Realizes L :=
  exists_isCocycle_realizes_aux hπ hI A L

/-- C2b. Two descent cocycles on one atlas differ by a degree-one cycle of ideal-valued
derivations: on each affine open of each overlap the difference of the two overlap maps is
a derivation into the ideal. Consumer: C6 (the cycle `z` of conjunct (d)) and the
base-change step of conjunct (c). Source: Stacks Project (2026), Lemma 92.21.1 (Tag 08UZ),
as cited. -/
theorem exists_changesBy_of_isCocycle
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e e' : A.Transitions} (he : e.IsCocycle) (he' : e'.IsCocycle) :
    ∃ z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1,
      e.ChangesBy e' z :=
  exists_changesBy_of_isCocycle_aux hπ hI he he'

/-- C3a. Realization is invariant under isomorphism over the base that respects the marks:
compose the chart embeddings with the isomorphism. Consumer: C6, conjunct (b), from an
isomorphism to equal classes. Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150,
checked against source). -/
theorem realizes_of_markedIso
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e : A.Transitions} {x y : MarkedSmoothLift f π}
    (hx : e.Realizes x) (ψ : x.Y ≅ y.Y) (hψg : ψ.hom ≫ y.g = x.g)
    (hψr : x.reduction ≫ ψ.hom = y.reduction) :
    e.Realizes y :=
  realizes_of_markedIso_aux hx ψ hψg hψr

/-- C3b. Two lifts realized by the same transitions are isomorphic over the base,
compatibly with the marks: glue the chart embeddings. Consumer: C6, conjunct (b), from equal
classes to an isomorphism. Source: Stacks Project (2026), Lemma 92.21.1 (Tag 08UZ), as cited. -/
theorem exists_markedIso_of_realizes
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e : A.Transitions} {x y : MarkedSmoothLift f π}
    (hx : e.Realizes x) (hy : e.Realizes y) :
    ∃ ψ : x.Y ≅ y.Y, ψ.hom ≫ y.g = x.g ∧ x.reduction ≫ ψ.hom = y.reduction :=
  exists_markedIso_of_realizes_aux hπ hI hx hy

/-- C3c. On one atlas, let `e₁` realize `L` and let `z₁`, `z₂` be change cycles from a common `e` to
`e₁` and to `e₂`. The two classes agree exactly when `e₂` also realizes `L`. A degree-zero
correction changes the chart embeddings by chart automorphisms `b ↦ b + c(b̄)`, and two realizations
of one lift differ chartwise by such automorphisms. Consumer: C6, conjuncts (a), (b) and
`ξ I x₀ = 0`. Source: Stacks Project (2026), Lemma 92.21.1 (Tag 08UZ), as cited. -/
theorem homologyπ_eq_iff_realizes
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} {e e₁ e₂ : A.Transitions} {L : MarkedSmoothLift f π}
    (hL : e₁.Realizes L) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∀ z₁ z₂ : C.cycles 1, e.ChangesBy e₁ z₁ → e.ChangesBy e₂ z₂ →
      ((C.homologyπ 1).hom z₁ = (C.homologyπ 1).hom z₂ ↔ e₂.Realizes L) :=
  homologyπ_eq_iff_realizes_aux hπ hI hL

/-- C3d. The change class between two lifts does not depend on the atlas: if `e₀`, `e` on `A` and
`e₀'`, `e'` on `A'` realize `L₀` and `L`, their change cycles have the same class. Consumer: C6,
conjunct (c) (the atlas chosen for `J` against the base change of the atlas chosen for `I`). Source:
Stacks Project (2026), Lemma 92.21.1 (Tag 08UZ), as cited. -/
theorem homologyπ_eq_of_realizes_two_atlases
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A A' : LiftAtlas π f K} {e₀ e : A.Transitions} {e₀' e' : A'.Transitions}
    {L₀ L : MarkedSmoothLift f π}
    (h₀ : e₀.Realizes L₀) (h : e.Realizes L) (h₀' : e₀'.Realizes L₀) (h' : e'.Realizes L) :
    let C := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
    ∀ z z' : C.cycles 1, e₀.ChangesBy e z → e₀'.ChangesBy e' z' →
      (C.homologyπ 1).hom z = (C.homologyπ 1).hom z' :=
  homologyπ_eq_of_realizes_two_atlases_aux hπ hI h₀ h h₀' h'

/-- C4a. For finite `I`, compatible `k`-derivations tensored with `I` are the compatible
ideal-valued derivations over `k ⊕ I`, by `D ⊗ a ↦ D · a` on every affine subopen. Consumer: the
body of `exists_isIdealTensorComparison` (C4b). Source: G34 v1.5 §2.1 `subsec:moduli` (TeX
l.149–150, checked against source); the template is `idealCech_homology_equiv_closedFibre_tensor`.
-/
theorem derivationsOn_tensorEquiv
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I] [Module kᵐᵒᵖ I]
    [IsCentralScalar k I] (U : X.Opens) :
    ∃ Θ : derivationsOn f k U ⊗[k] I ≃+
        derivationsOn (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I]) U,
      ∀ (D : derivationsOn f k U) (a : I) (W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W})
        (x : Γ(X, W.val)),
        (Θ (D ⊗ₜ[k] a)).val W x = idealTensorCoeff f I a W.val (D.val W x) :=
  derivationsOn_tensorEquiv_aux f I U

/-- C4b. For finite `I` there is an additive equivalence from `H¹` of the derivation Čech complex
tensored with `I` to `H¹` of the ideal-valued derivation complex with the representative property
`[D] ⊗ a ↦ [D · a]`. Consumer: C6 (the `compare` of conjunct (d)) and C5c. Source: G34 v1.5 §2.1
`subsec:moduli` (TeX l.149–150, checked against source); homology commutes with tensoring over a
field (Mathlib v4.36.0, `Module.Flat`). -/
theorem exists_isIdealTensorComparison
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (K : X.OrderedAffineCover)
    (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I] [Module kᵐᵒᵖ I]
    [IsCentralScalar k I] :
    ∃ compare : (derivationCech f k K).homology 1 ⊗[k] I ≃+
        (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
          K).homology 1,
      IsIdealTensorComparison f K I compare :=
  exists_isIdealTensorComparison_aux f K I

/-- C5a. Every lift atlas over `π[k, I]` has a base change along `SquareZero.specMap k φ`:
the pulled-back charts, marks and lifted opens form a lift atlas over `π[k, J]` on the same
cover. Consumer: C6, conjunct (c). Source: Stacks Project (2026), Lemma 37.2.3 (Tag 06AD),
as checked at `AbelianDeformAtlas.lean`; base change of smooth and affine morphisms from
Mathlib v4.36.0. -/
theorem exists_atlasBaseChange
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] (φ : I →ₗ[k] J)
    (A : LiftAtlas π[k, I] f K) :
    ∃ A' : LiftAtlas π[k, J] f K, Nonempty (AtlasBaseChange φ A A') :=
  exists_atlasBaseChange_aux φ A

/-- C5b. Base change of a realization: if `e` realizes `x` and `y` is the pullback of `x`
along `SquareZero.specMap k φ` respecting the marks, then a descent cocycle on the
base-changed atlas realizes `y` and is related to `e` by the chart section maps.
Consumer: C6, conjunct (c), applied to the reference lift and to `x`. Source: G34 v1.5
§2.1 `subsec:moduli` (TeX l.149–150, checked against source). -/
theorem exists_realizes_baseChange
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] {φ : I →ₗ[k] J}
    {A : LiftAtlas π[k, I] f K} {A' : LiftAtlas π[k, J] f K} (B : AtlasBaseChange φ A A')
    {e : A.Transitions} {x : MarkedSmoothLift f π[k, I]} (hx : e.Realizes x)
    (y : MarkedSmoothLift f π[k, J]) (c : y.Y ⟶ x.Y)
    (hc : IsPullback c y.g x.g (SquareZero.specMap k φ)) (hcr : y.reduction ≫ c = x.reduction) :
    ∃ e' : A'.Transitions, e'.IsCocycle ∧ e'.Realizes y ∧ B.Relates e e' :=
  exists_realizes_baseChange_aux B hx y c hc hcr

/-- C5c. Coefficient naturality of change classes: for transitions on a base-changed atlas related
to transitions on the original atlas, the change classes correspond under `id ⊗ φ` through any two
ideal tensor comparisons. Consumer: C6, conjunct (c). Source: G34 v1.5 §2.1 `subsec:moduli` (TeX
l.149–150, checked against source). -/
theorem homologyπ_baseChange
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J] {φ : I →ₗ[k] J}
    {A : LiftAtlas π[k, I] f K} {A' : LiftAtlas π[k, J] f K} (B : AtlasBaseChange φ A A')
    {compareI : (derivationCech f k K).homology 1 ⊗[k] I ≃+
      (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
        K).homology 1}
    {compareJ : (derivationCech f k K).homology 1 ⊗[k] J ≃+
      (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J])
        K).homology 1}
    (hcI : IsIdealTensorComparison f K I compareI) (hcJ : IsIdealTensorComparison f K J compareJ)
    {e₀ e : A.Transitions} {e₀' e' : A'.Transitions}
    (h₀ : B.Relates e₀ e₀') (h : B.Relates e e') :
    let CI := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I]) K
    let CJ := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, J])) (RingHom.ker π[k, J]) K
    ∀ (z : CI.cycles 1) (z' : CJ.cycles 1), e₀.ChangesBy e z → e₀'.ChangesBy e' z' →
      compareJ.symm ((CJ.homologyπ 1).hom z') =
        TensorProduct.map LinearMap.id φ (compareI.symm ((CI.homologyπ 1).hom z)) :=
  homologyπ_baseChange_aux B hcI hcJ h₀ h

#print axioms exists_split_markedSmoothLift
#print axioms exists_baseChange_of_split_markedSmoothLift
#print axioms nonempty_liftAtlas_split
#print axioms exists_isCocycle_realizes
#print axioms exists_changesBy_of_isCocycle
#print axioms realizes_of_markedIso
#print axioms exists_markedIso_of_realizes
#print axioms homologyπ_eq_iff_realizes
#print axioms homologyπ_eq_of_realizes_two_atlases
#print axioms derivationsOn_tensorEquiv
#print axioms exists_isIdealTensorComparison
#print axioms exists_atlasBaseChange
#print axioms exists_realizes_baseChange
#print axioms homologyπ_baseChange

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
